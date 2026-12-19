# compiler: the Eval side of the App case (sxp.rc.*), prefix sxpe.
# =============================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/canon/spec.bend as C
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrI
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_g5s.bend as TG
import ./sem_bail_sig.bend as BSG
import ./sem_expr_main2.bend as SX2
import ../need_big.bend as N
import ../Machine/routines/spec.bend as R

# Types
# -----

# a walk that does not reach a leaf: it needs more arguments, or no walk exists
def sxpe.NL(m: Maybe<Maybe<Bk.Term>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{r}:
      match r:
        case None{}:
          True{}
        case Some{_}:
          False{}

def sxpe.isref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

# the live arguments are values
def sxpe.VL(+ds: List<&2, Bk.Def>, vs: List<&2, El.Arg>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{El.Arg{q, v}, r}:
      (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})) && sxpe.VL(ds, r)

# the walk of k's case tree on 1 .. n-1 arguments reaches no leaf
def sxpe.CI(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: Nat) -> Type:
  @+xs:List<&2, El.Arg> ->
  {Nat.is_lt(0n, List.length(&2, El.Arg, xs)) && Nat.is_lt(List.length(&2, El.Arg, xs), n) == True{} : Bool} ->
  {sxpe.NL(El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, xs)) == True{} : Bool}

# Functions
# ---------

# --- walks that reach no leaf ---

def sxpe.nl.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, +h: {sxpe.NL(r) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk.if(b, r)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def sxpe.nl.pick(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>,
  +hr: {sxpe.NL(r) == True{} : Bool}, +hs: {sxpe.NL(s) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk.pick(b, r, s)) == True{} : Bool}:
  match b:
    case True{}:
      hr
    case False{}:
      hs

def sxpe.nl.app(c: Bool, -r: Maybe<Maybe<Bk.Term>>, +u: Bk.Term, +ec: {c == True{} : Bool},
  +h: {sxpe.NL(r) == True{} : Bool}) -> {sxpe.NL(El.Eval.walk.app(c, r, u)) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      K.bool.ff({sxpe.NL(El.Eval.walk.app(False{}, r, u)) == True{} : Bool}, ec)

# a leaf of a good signature takes every param: no room for a missing one
def sxpe.wk.leaf(n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +K0: Nat, -G: Type,
  +hg: {TG.tg5.good(Cg.Cg.sig.leaf(n, np, qp), ar, qm) == True{} : Bool},
  +hm: {Nat.add(K0, 1n+np) == ar : Nat}) -> G:
  match n:
    case 0n:
      TG.tg5.pk(Nat.is_eq(0n, 0n) && Nat.is_ge(np, 1n) && Nat.is_ge(4n, np), Cg.Cg.SigRes.ok{np, qp}, Cg.Cg.SigRes.bad{},
        r => TG.tg5.good(r, ar, qm), G, hg,
        +ec => +hx =>
          +hnp = TG.tg5.nat_eq_ok(np, ar, K.bool.and_l(Nat.is_eq(np, ar), U32.is_eq(qp, qm), hx))
          BSG.bsg.add_ne(K0, np, G,
            Equal.trans(Nat, 1n+Nat.add(K0, np), Nat.add(K0, 1n+np), np,
              Equal.sym(Nat, Nat.add(K0, 1n+np), 1n+Nat.add(K0, np), TG.tg5.add_succ(K0, np)),
              Equal.trans(Nat, Nat.add(K0, 1n+np), ar, np, hm, Equal.sym(Nat, np, ar, hnp)))),
        +ec => +hy => K.bool.ff(G, hy))
    case 1n+_:
      K.bool.ff(G, hg)

# Prj on one argument: only a pair walks on
def sxpe.prjx(+h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, x: Bk.Term, +rest: List<&2, El.Arg>,
  ih: @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    {sxpe.NL(El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}})) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, rest})) == True{} : Bool}:
  match x:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+r, +a, +bb}:
      sxpe.nl.if(El.Quan.live(q), El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}}), ih(r, a, bb))
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# Mat on one argument: only a label walks on
def sxpe.matx(+kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, x: Bk.Term, +rest: List<&2, El.Arg>,
  ih: @+j:List<&2, Word(8n)> -> {sxpe.NL(El.Eval.walk(Bk.Term.Mat{kk, h0, m0}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Mat{kk, h0, m0}, e, Con{El.Arg{q, x}, rest})) == True{} : Bool}:
  match x:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+j}:
      ih(j)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def sxpe.wk.lam00(+p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == 0n : Nat}) -> {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      BSG.bsg.s_z(List.length(&2, El.Arg, rest), {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, Con{a, rest})) == True{} : Bool}, hl)

def sxpe.wk.prj00(+h: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == 0n : Nat}) -> {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      BSG.bsg.s_z(List.length(&2, El.Arg, rest), {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, Con{a, rest})) == True{} : Bool}, hl)

def sxpe.wk.lam0(+p: Bk.Quan, +b: Bk.Term, +np: Nat, +m: Nat, +d: Nat, +ar: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == m : Nat}, +hm: {Nat.add(Nat.add(m, d), 1n+np) == ar : Nat},
  ih: @+x:Bk.Term -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(Nat.add(mp, d), 2n+np) == ar : Nat} ->
    {sxpe.NL(El.Eval.walk(b, Con{x, e}, rest)) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}:
  match m:
    case 0n:
      sxpe.wk.lam00(p, b, e, xs, hl)
    case 1n+mp:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), mp, hl)
          +hm1 : {Nat.add(Nat.add(mp, d), 2n+np) == ar : Nat} =
            Equal.trans(Nat, Nat.add(Nat.add(mp, d), 2n+np), 1n+Nat.add(Nat.add(mp, d), 1n+np), ar,
              TG.tg5.add_succ(Nat.add(mp, d), 1n+np), hm)
          sxpe.nl.if(El.Quan.binds(p, q, x), El.Eval.walk(b, Con{x, e}, rest), ih(x, rest, mp, hl1, hm1))

def sxpe.wk.lams(+p: Bk.Quan, +b: Bk.Term, +sm: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  ih: @+x:Bk.Term -> @+rest:List<&2, El.Arg> -> @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} ->
    {sxpe.NL(El.Eval.walk(b, Con{x, e}, rest)) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      sxpe.nl.if(El.Quan.binds(p, q, x), El.Eval.walk(b, Con{x, e}, rest), ih(x, rest, hl1))

def sxpe.wk.prj0(+h: Bk.Term, +np: Nat, +m: Nat, +d: Nat, +ar: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == m : Nat}, +hm: {Nat.add(Nat.add(m, d), 1n+np) == ar : Nat},
  ih: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+mp:Nat ->
    @+hl1:{List.length(&2, El.Arg, rest) == mp : Nat} -> @+hm1:{Nat.add(Nat.add(mp, d), 2n+np) == ar : Nat} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    {sxpe.NL(El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}})) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, xs)) == True{} : Bool}:
  match m:
    case 0n:
      sxpe.wk.prj00(h, e, xs, hl)
    case 1n+mp:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), mp, hl)
          +hm1 : {Nat.add(Nat.add(mp, d), 2n+np) == ar : Nat} =
            Equal.trans(Nat, Nat.add(Nat.add(mp, d), 2n+np), 1n+Nat.add(Nat.add(mp, d), 1n+np), ar,
              TG.tg5.add_succ(Nat.add(mp, d), 1n+np), hm)
          sxpe.prjx(h, e, q, x, rest, +r => +a => +bb => ih(q, rest, mp, hl1, hm1, r, a, bb))

def sxpe.wk.prjs(+h: Bk.Term, +sm: Nat, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  ih: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} ->
    @+r:Bk.Quan -> @+a:Bk.Term -> @+bb:Bk.Term ->
    {sxpe.NL(El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}})) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      sxpe.prjx(h, e, q, x, rest, +r => +a => +bb => ih(q, rest, hl1, r, a, bb))

def sxpe.wk.mats(+kk: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term, +sm: Nat,
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>,
  +hl: {List.length(&2, El.Arg, xs) == 1n+sm : Nat},
  ih1: @+rest:List<&2, El.Arg> -> @+hl1:{List.length(&2, El.Arg, rest) == sm : Nat} ->
    {sxpe.NL(El.Eval.walk(h0, e, rest)) == True{} : Bool},
  ih2: @+q:Bk.Quan -> @+rest:List<&2, El.Arg> -> @+hl0:{1n+List.length(&2, El.Arg, rest) == 1n+sm : Nat} ->
    @+j:List<&2, Word(8n)> -> {sxpe.NL(El.Eval.walk(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})) == True{} : Bool}) ->
  {sxpe.NL(El.Eval.walk(Bk.Term.Mat{kk, h0, m0}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      +hl1 = BSG.bsg.sinj(List.length(&2, El.Arg, rest), sm, hl)
      sxpe.matx(kk, h0, m0, e, q, x, rest, +j =>
        sxpe.nl.if(El.Quan.live(q),
          El.Eval.walk.pick(Sd.Name.is_eq(j, kk), El.Eval.walk(h0, e, rest), El.Eval.walk(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})),
          sxpe.nl.pick(Sd.Name.is_eq(j, kk), El.Eval.walk(h0, e, rest), El.Eval.walk(m0, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}),
            ih1(rest, hl1), ih2(q, rest, hl, j))))

def sxpe.wk.efq(+e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) -> {sxpe.NL(El.Eval.walk(Bk.Term.Efq{}, e, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

# THEOREM: on a good signature with a param still missing, the walk reaches no leaf
def sxpe.wk(t: Bk.Term, +n: Nat, +np: Nat, +qp: U32, +ar: Nat, +qm: U32, +m: Nat, +d: Nat,
  +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>,
  +hg: {TG.tg5.good(Cg.Cg.sig.go(t, n, np, qp), ar, qm) == True{} : Bool},
  +hl: {List.length(&2, El.Arg, xs) == Nat.add(n, m) : Nat},
  +hm: {Nat.add(Nat.add(m, d), 1n+np) == ar : Nat}) ->
  {sxpe.NL(El.Eval.walk(t, e, xs)) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+p, +b}:
      match n:
        case 0n:
          +qp1 = U32.or(qp, Bool.pick(U32, El.Quan.live(p), U32.shln(1, np), 0))
          +R = Cg.Cg.sig.go(b, 0n, 1n+np, qp1)
          TG.tg5.pk(Bool.not(El.Quan.live(p)) && Cg.Cg.free_in(b, 0n), Cg.Cg.SigRes.bad{}, Cg.Cg.sig.nany(R),
            r => TG.tg5.good(r, ar, qm), {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}, hg,
            +ec => +hx0 => K.bool.ff({sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}, hx0),
            +ec => +hy => BSG.bsg.nany_ok(R, ar, qm, {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}, hy,
              +hr => sxpe.wk.lam0(p, b, np, m, d, ar, e, xs, hl, hm,
                +x => +rest => +mp => +hl1 => +hm1 =>
                  sxpe.wk(b, 0n, 1n+np, qp1, ar, qm, mp, d, Con{x, e}, rest, TG.tg5.ok_good(R, ar, qm, hr), hl1, hm1))))
        case 1n+sm:
          TG.tg5.pk(El.Quan.live(p), Cg.Cg.sig.go(b, sm, np, qp), Cg.Cg.SigRes.bad{},
            r => TG.tg5.good(r, ar, qm), {sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}, hg,
            +ec => +hgb => sxpe.wk.lams(p, b, Nat.add(sm, m), e, xs, hl,
              +x => +rest => +hl1 => sxpe.wk(b, sm, np, qp, ar, qm, m, d, Con{x, e}, rest, hgb, hl1, hm)),
            +ec => +hy => K.bool.ff({sxpe.NL(El.Eval.walk(Bk.Term.Lam{p, b}, e, xs)) == True{} : Bool}, hy))
    case Bk.Term.Prj{+h}:
      match n:
        case 0n:
          +qp2 = U32.or(qp, U32.shln(1, np))
          +R = Cg.Cg.sig.go(h, 2n, 1n+np, qp2)
          BSG.bsg.nany_ok(R, ar, qm, {sxpe.NL(El.Eval.walk(Bk.Term.Prj{h}, e, xs)) == True{} : Bool}, hg,
            +hr => sxpe.wk.prj0(h, np, m, d, ar, e, xs, hl, hm,
              +q => +rest => +mp => +hl1 => +hm1 => +r => +a => +bb =>
                sxpe.wk(h, 2n, 1n+np, qp2, ar, qm, mp, d, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}},
                  TG.tg5.ok_good(R, ar, qm, hr),
                  Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, El.Arg, rest), mp, hl1), hm1)))
        case 1n+sm:
          sxpe.wk.prjs(h, Nat.add(sm, m), e, xs, hl,
            +q => +rest => +hl1 => +r => +a => +bb =>
              sxpe.wk(h, 2n+sm, np, qp, ar, qm, m, d, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, bb}, rest}}, hg,
                Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, El.Arg, rest), Nat.add(sm, m), hl1), hm))
    case Bk.Term.Mat{+kk, +h0, +m0}:
      match n:
        case 0n:
          K.bool.ff({sxpe.NL(El.Eval.walk(Bk.Term.Mat{kk, h0, m0}, e, xs)) == True{} : Bool}, hg)
        case 1n+sm:
          +R1 = Cg.Cg.sig.go(h0, sm, np, qp)
          +R2 = Cg.Cg.sig.go(m0, 1n+sm, np, qp)
          +g1 = BSG.bsg.jg_l(R1, R2, ar, qm, hg)
          +g2 = BSG.bsg.jg_r(R1, R2, ar, qm, hg)
          sxpe.wk.mats(kk, h0, m0, Nat.add(sm, m), e, xs, hl,
            +rest => +hl1 => sxpe.wk(h0, sm, np, qp, ar, qm, m, d, e, rest, g1, hl1, hm),
            +q => +rest => +hl0 => +j => sxpe.wk(m0, 1n+sm, np, qp, ar, qm, m, d, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, g2, hl0, hm))
    case Bk.Term.Efq{}:
      sxpe.wk.efq(e, xs)
    case Bk.Term.App{+aq, +f, +x}:
      match x:
        case Bk.Term.Var{+vi}:
          TG.tg5.pk(Cg.Cg.app_takes(f),
            Bool.pick(Cg.Cg.SigRes, El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{}),
            Cg.Cg.sig.leaf(n, np, qp),
            r => TG.tg5.good(r, ar, qm), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs)) == True{} : Bool}, hg,
            +ec => +hx1 => TG.tg5.pk(El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{},
              r => TG.tg5.good(r, ar, qm), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs)) == True{} : Bool}, hx1,
              +ec2 => +hgf =>
                +et : {El.Term.takes(El.Term.head(f)) == True{} : Bool} =
                  Equal.trans(Bool, El.Term.takes(El.Term.head(f)), Cg.Cg.app_takes(f), True{},
                    Equal.sym(Bool, Cg.Cg.app_takes(f), El.Term.takes(El.Term.head(f)), BSG.bsg.at_eq(f)), ec)
                sxpe.nl.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}),
                  El.Term.spine(xs, El.Term.subst(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, 0n)), et,
                  sxpe.wk(f, 1n+n, np, qp, ar, qm, m, d, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, xs}, hgf,
                    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, xs), Nat.add(n, m), hl), hm)),
              +ec2 => +hy2 => K.bool.ff({sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs)) == True{} : Bool}, hy2)),
            +ec => +hy => sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, e, xs)) == True{} : Bool}, hy, hm))
        case Bk.Term.Ref{+y0}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Ref{y0}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Ann{+y0, +y1}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Ann{y0, y1}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Let{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Let{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Typ{+y0}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Typ{y0}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Min{+y0, +y1}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Min{y0, y1}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.All{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.All{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Lam{+y0, +y1}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Lam{y0, y1}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.App{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.App{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Sig{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Sig{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Tup{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Tup{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Prj{+y0}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Prj{y0}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Enu{+y0}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Enu{y0}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Lab{+y0}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Lab{y0}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Mat{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Mat{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Efq{}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Efq{}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Eql{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Eql{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Rfl{}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Rfl{}}, e, xs)) == True{} : Bool}, hg, hm)
        case Bk.Term.Rwt{+y0, +y1, +y2}:
          sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.App{aq, f, Bk.Term.Rwt{y0, y1, y2}}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Var{+z0}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Var{z0}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Ref{+z0}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Ref{z0}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Ann{+z0, +z1}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Ann{z0, z1}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Let{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Let{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Typ{+z0}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Typ{z0}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Min{+z0, +z1}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Min{z0, z1}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.All{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.All{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Sig{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Tup{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Enu{+z0}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Enu{z0}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Lab{+z0}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Lab{z0}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Eql{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Rfl{}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Rfl{}, e, xs)) == True{} : Bool}, hg, hm)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      sxpe.wk.leaf(n, np, qp, ar, qm, Nat.add(m, d), {sxpe.NL(El.Eval.walk(Bk.Term.Rwt{z0, z1, z2}, e, xs)) == True{} : Bool}, hg, hm)

# a body with sig.go ok{ar, qm}, on fewer than ar arguments, reaches no leaf
def sxpe.walk_pfx(+v: Bk.Term, +ar: Nat, +qm: U32, +xs: List<&2, El.Arg>, +d: Nat,
  +hs: {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  +hl: {Nat.add(Nat.add(List.length(&2, El.Arg, xs), d), 1n) == ar : Nat}) ->
  {sxpe.NL(El.Eval.walk(v, Nil{}, xs)) == True{} : Bool}:
  +hg : {TG.tg5.good(Cg.Cg.sig.go(v, 0n, 0n, 0), ar, qm) == True{} : Bool} =
    (%Equal.sym(Cg.Cg.SigRes, Cg.Cg.sig.go(v, 0n, 0n, 0), Cg.Cg.SigRes.ok{ar, qm}, hs) : {TG.tg5.good(_, ar, qm) == True{} : Bool};
      K.bool.and_i(Nat.is_eq(ar, ar), U32.is_eq(qm, qm), TG.tg5.nat_refl(ar), TG.tg5.u32_refl(qm)))
  sxpe.wk(v, 0n, 0n, 0, ar, qm, List.length(&2, El.Arg, xs), d, Nil{}, xs, hg, {==}, hl)

# a < b gives the gap d of b = a + d + 1
def sxpe.lt_k(+a: Nat, +b: Nat, -G: Type, +h: {Nat.is_lt(a, b) == True{} : Bool},
  k: @+d:Nat -> @+e:{Nat.add(Nat.add(a, d), 1n) == b : Nat} -> G) -> G:
  match a b:
    case 0n 0n:
      K.bool.ff(G, h)
    case 0n 1n+bp:
      k(bp, Equal.trans(Nat, Nat.add(bp, 1n), 1n+Nat.add(bp, 0n), 1n+bp, TG.tg5.add_succ(bp, 0n),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(bp, 0n), bp, BSG.bsg.add0(bp))))
    case 1n+ap 0n:
      K.bool.ff(G, h)
    case 1n+ap 1n+bp:
      sxpe.lt_k(ap, bp, G, h, +d => +e => k(d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(ap, d), 1n), bp, e)))

def sxpe.lt_add(j: Nat, +lr: Nat) -> {Nat.is_lt(1n+j, Nat.add(j, 2n+lr)) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      sxpe.lt_add(p, lr)

# the call info of a def whose body has sig.go ok{ar, qm}
def sxpe.ci.sig(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +ar: Nat, +qm: U32,
  +hb: PrI.e.DefBody(ds, k, b),
  +hs: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes}) -> sxpe.CI(ds, k, ar):
  +xs => +h =>
    +L = List.length(&2, El.Arg, xs)
    sxpe.lt_k(L, ar, {sxpe.NL(El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, xs)) == True{} : Bool},
      K.bool.and_r(Nat.is_lt(0n, L), Nat.is_lt(L, ar), h),
      +d => +e =>
        (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, xs), El.Eval.walk(b, Nil{}, xs), PrI.e.callWalk_head(ds, k, b, xs, hb)) :
          {sxpe.NL(_) == True{} : Bool};
          sxpe.walk_pfx(b, ar, qm, xs, d, hs, e)))

# --- the strict prefixes of a call do not step ---

def sxpe.alen(t: Bk.Term, +a: El.Arg, +ys: List<&2, El.Arg>) ->
  {List.length(&2, El.Arg, El.Term.args(t, Con{a, ys})) == 1n+List.length(&2, El.Arg, El.Term.args(t, ys)) : Nat}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +A : El.Arg = El.Arg{q, x}
      +L1 = List.length(&2, El.Arg, El.Term.args(f, Con{A, Con{a, ys}}))
      +L2 = List.length(&2, El.Arg, El.Term.args(f, Con{a, ys}))
      +L3 = List.length(&2, El.Arg, El.Term.args(f, Con{A, ys}))
      +L4 = List.length(&2, El.Arg, El.Term.args(f, ys))
      Equal.trans(Nat, L1, 1n+L2, 1n+L3, sxpe.alen(f, A, Con{a, ys}),
        Equal.cong(Nat, Nat, z => 1n+z, L2, L3,
          Equal.trans(Nat, L2, 1n+L4, L3, sxpe.alen(f, a, ys), Equal.sym(Nat, L3, 1n+L4, sxpe.alen(f, A, ys)))))
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# the redex of a spine on a Ref is its call
def sxpe.redex_call(+ds: List<&2, Bk.Def>, +q: Bk.Quan, H: Bk.Term, +v: Bk.Term, +k: List<&2, Word(8n)>,
  +hh: {El.Term.head(H) == Bk.Term.Ref{k} : Bk.Term}) ->
  {El.Eval.redex(ds, q, H, v) == El.Eval.call(ds, Bk.Term.App{q, H, v}) : Maybe<Bk.Term>}:
  match H:
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Var{+z0}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Var{z0}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Var{z0}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Var{z0}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Ann{+z0, +z1}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Ann{z0, z1}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Ann{z0, z1}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Let{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Let{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Typ{+z0}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Typ{z0}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Typ{z0}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Min{+z0, +z1}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Min{z0, z1}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Min{z0, z1}, Bk.Term.Ref{k}, hh))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.All{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.All{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Lam{+z0, +z1}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Lam{z0, z1}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Lam{z0, z1}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Sig{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Sig{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Tup{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Tup{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Prj{+z0}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Prj{z0}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Prj{z0}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Enu{+z0}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Enu{z0}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Enu{z0}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Lab{+z0}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Lab{z0}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Lab{z0}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Mat{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Efq{}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Efq{}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Eql{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Eql{z0, z1, z2}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Rfl{}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Rfl{}, Bk.Term.Ref{k}, hh))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Rwt{z0, z1, z2}, v) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, v}) : Maybe<Bk.Term>},
        Equal.cong(Bk.Term, Bool, sxpe.isref, Bk.Term.Rwt{z0, z1, z2}, Bk.Term.Ref{k}, hh))

def sxpe.callif_none(ok: Bool, w: Maybe<Maybe<Bk.Term>>, +h: {sxpe.NL(w) == True{} : Bool}) ->
  {El.Eval.call.if(ok, w) == None{} : Maybe<Bk.Term>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      match w:
        case None{}:
          {==}
        case Some{r}:
          match r:
            case None{}:
              {==}
            case Some{+u}:
              K.bool.ff({El.Eval.call.if(True{}, Some{Some{u}}) == None{} : Maybe<Bk.Term>}, h)

def sxpe.argok(+ds: List<&2, Bk.Def>, q: Bk.Quan, +v: Bk.Term,
  +hv: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> PrI.e.ArgOk(ds, q, v):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      (AP.am.ev.stops(ds, v, hv), hv)
    case Bk.Quan.Q2{}:
      (AP.am.ev.stops(ds, v, hv), hv)

# a strict prefix of a call, on a value (when live), does not step
def sxpe.nf(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: Nat, +b: Bk.Term, +qm: U32, +hb: PrI.e.DefBody(ds, k, b),
  +hsg: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{n, qm} : Cg.Cg.SigRes},
  +q: Bk.Quan, +H: Bk.Term, +v: Bk.Term,
  +hh: {El.Term.head(H) == Bk.Term.Ref{k} : Bk.Term},
  +hlt: {Nat.is_lt(List.length(&2, El.Arg, El.Term.args(H, [El.Arg{q, v}])), n) == True{} : Bool},
  +hns: {El.Eval.step(ds, H) == None{} : Maybe<Bk.Term>},
  +hv: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, H, v}) == None{} : Maybe<Bk.Term>}:
  +xs = El.Term.args(H, [El.Arg{q, v}])
  +L = List.length(&2, El.Arg, xs)
  +L0 = List.length(&2, El.Arg, El.Term.args(H, Nil{}))
  +h0 : {Nat.is_lt(0n, L) == True{} : Bool} =
    (%Equal.sym(Nat, L, 1n+L0, sxpe.alen(H, El.Arg{q, v}, Nil{})) : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
  +hw = sxpe.ci.sig(ds, k, b, n, qm, hb, hsg)(xs, K.bool.and_i(Nat.is_lt(0n, L), Nat.is_lt(L, n), h0, hlt))
  +hw2 : {sxpe.NL(El.Eval.callWalk.head(ds, El.Term.head(H), xs)) == True{} : Bool} =
    (%Equal.sym(Bk.Term, El.Term.head(H), Bk.Term.Ref{k}, hh) : {sxpe.NL(El.Eval.callWalk.head(ds, _, xs)) == True{} : Bool}; hw)
  +hcall : {El.Eval.call(ds, Bk.Term.App{q, H, v}) == None{} : Maybe<Bk.Term>} =
    sxpe.callif_none(El.Eval.vals(ds, Bk.Term.App{q, H, v}, True{}), El.Eval.callWalk(ds, Bk.Term.App{q, H, v}), hw2)
  +hr = sxpe.redex_call(ds, q, H, v, k, hh)
  K.bool.case(El.Eval.vals(ds, H, False{}), {El.Eval.step(ds, Bk.Term.App{q, H, v}) == None{} : Maybe<Bk.Term>},
    +ht => Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, H, v}), El.Eval.redex(ds, q, H, v), None{},
      PrI.e.step.app_redex(ds, q, H, v, (hns, ht), sxpe.argok(ds, q, v, hv)),
      Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, H, v), El.Eval.call(ds, Bk.Term.App{q, H, v}), None{}, hr, hcall)),
    +hf =>
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, H), None{}, hns) :
        {El.Eval.step.app(q, H, v, _, El.Eval.vals(ds, H, False{}), El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Eval.redex(ds, q, H, v)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, H, False{}), False{}, hf) :
          {El.Eval.step.app(q, H, v, None{}, _, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Eval.redex(ds, q, H, v)) == None{} : Maybe<Bk.Term>};
          {==})))

def sxpe.nf_is(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}) ->
  {SS.Eval.is_nf(ds, t) == True{} : Bool}:
  (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, h) : {SS.Eval.is_nf.of(_) == True{} : Bool}; {==})

# the prefix walk of PrefixNoStep, from a head with j arguments
def sxpe.pfx.go(vargs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: Nat, +b: Bk.Term, +qm: U32, +hb: PrI.e.DefBody(ds, k, b),
  +hsg: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{n, qm} : Cg.Cg.SigRes},
  +head_t: Bk.Term, +j: Nat,
  +hh: {El.Term.head(head_t) == Bk.Term.Ref{k} : Bk.Term},
  +hj: {List.length(&2, El.Arg, El.Term.args(head_t, Nil{})) == j : Nat},
  +hn: {Nat.add(j, List.length(&2, El.Arg, vargs)) == n : Nat},
  +hns: {El.Eval.step(ds, head_t) == None{} : Maybe<Bk.Term>},
  +hv: {sxpe.VL(ds, vargs) == True{} : Bool}) ->
  {SE.PrefixNoStep(ds, vargs, head_t) == True{} : Bool}:
  match vargs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{El.Arg{+q, +v}, Con{+a2, +r}}:
      +h1 : Bk.Term = Bk.Term.App{q, head_t, v}
      +X = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})
      +hvq = K.bool.and_l(X, sxpe.VL(ds, Con{a2, r}), hv)
      +hvr = K.bool.and_r(X, sxpe.VL(ds, Con{a2, r}), hv)
      +LA = List.length(&2, El.Arg, El.Term.args(head_t, [El.Arg{q, v}]))
      +hlen : {LA == 1n+j : Nat} =
        Equal.trans(Nat, LA, 1n+List.length(&2, El.Arg, El.Term.args(head_t, Nil{})), 1n+j,
          sxpe.alen(head_t, El.Arg{q, v}, Nil{}),
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, El.Term.args(head_t, Nil{})), j, hj))
      +hlt : {Nat.is_lt(LA, n) == True{} : Bool} =
        (%Equal.sym(Nat, LA, 1n+j, hlen) : {Nat.is_lt(_, n) == True{} : Bool};
          (%hn : {Nat.is_lt(1n+j, _) == True{} : Bool}; sxpe.lt_add(j, List.length(&2, El.Arg, r))))
      +hnf1 = sxpe.nf(ds, k, n, b, qm, hb, hsg, q, head_t, v, hh, hlt, hns, hvq)
      +hn1 : {Nat.add(1n+j, List.length(&2, El.Arg, Con{a2, r})) == n : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, 1n+List.length(&2, El.Arg, r)), Nat.add(j, 2n+List.length(&2, El.Arg, r)), n,
          Equal.sym(Nat, Nat.add(j, 2n+List.length(&2, El.Arg, r)), 1n+Nat.add(j, 1n+List.length(&2, El.Arg, r)),
            TG.tg5.add_succ(j, 1n+List.length(&2, El.Arg, r))), hn)
      K.bool.and_i(SS.Eval.is_nf(ds, h1), SE.PrefixNoStep(ds, Con{a2, r}, h1), sxpe.nf_is(ds, h1, hnf1),
        sxpe.pfx.go(Con{a2, r}, ds, k, n, b, qm, hb, hsg, h1, 1n+j, hh, hlen, hn1, hnf1, hvr))

def sxpe.vl.cn(+ds: List<&2, Bk.Def>, a: Cg.Cg.Arg, +r: List<&2, Cg.Cg.Arg>,
  +h: {SS.ValArgsOk(ds, Con{a, r}, Nil{}) == True{} : Bool}) -> {sxpe.VL(ds, Nil{}) == True{} : Bool}:
  match a:
    case Cg.Cg.Arg{+q, +t}:
      K.bool.ff({sxpe.VL(ds, Nil{}) == True{} : Bool}, h)

# ValArgsOk: the live arguments are values
def sxpe.vl.of(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool}) -> {sxpe.VL(ds, vargs) == True{} : Bool}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+a, +r}:
      K.bool.ff({sxpe.VL(ds, Con{a, r}) == True{} : Bool}, h)
    case Con{+a, +r} Nil{}:
      sxpe.vl.cn(ds, a, r, h)
    case Con{Cg.Cg.Arg{+q1, +t}, +r1} Con{El.Arg{+q2, +v}, +r2}:
      +E = C.Quan.is_eq(q1, q2)
      +Y = Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})
      +h12 = K.bool.and_l(E && Y, SS.ValArgsOk(ds, r1, r2), h)
      +hr = K.bool.and_r(E && Y, SS.ValArgsOk(ds, r1, r2), h)
      +eq = SE.se.quan_is_eq_ok(q1, q2, K.bool.and_l(E, Y, h12))
      +hy : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
        (%eq : {Bool.not(El.Quan.live(_)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}; K.bool.and_r(E, Y, h12))
      K.bool.and_i(Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}), sxpe.VL(ds, r2), hy, sxpe.vl.of(ds, r1, r2, hr))

def sxpe.vlen(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool}) ->
  {List.length(&2, El.Arg, vargs) == List.length(&2, Cg.Cg.Arg, args) : Nat}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+a, +r}:
      K.bool.ff({List.length(&2, El.Arg, Con{a, r}) == 0n : Nat}, h)
    case Con{Cg.Cg.Arg{+q, +t}, +r} Nil{}:
      K.bool.ff({0n == List.length(&2, Cg.Cg.Arg, Con{Cg.Cg.Arg{q, t}, r}) : Nat}, h)
    case Con{Cg.Cg.Arg{+q1, +t}, +r1} Con{El.Arg{+q2, +v}, +r2}:
      +E = C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{}))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, r2), List.length(&2, Cg.Cg.Arg, r1),
        sxpe.vlen(ds, r1, r2, K.bool.and_r(E, SS.ValArgsOk(ds, r1, r2), h)))

# THEOREM: a head with call info: no strict prefix of the call steps
def sxpe.pfx(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +b: Bk.Term, +qm: U32, +hb: PrI.e.DefBody(ds, k, b),
  +hsg: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), qm} : Cg.Cg.SigRes},
  +hns: {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>},
  +vargs: List<&2, El.Arg>,
  +hv: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool}) ->
  {SE.PrefixNoStep(ds, vargs, Bk.Term.Ref{k}) == True{} : Bool}:
  sxpe.pfx.go(vargs, ds, k, List.length(&2, Cg.Cg.Arg, args), b, qm, hb, hsg, Bk.Term.Ref{k}, 0n, {==}, {==},
    sxpe.vlen(ds, args, vargs, hv), hns, sxpe.vl.of(ds, args, vargs, hv))

# --- the call's TermBound bounds each live argument ---

def sxpe.tb.spine(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, El.Term.spine(xs, h), bd)) -> SS.TermBound(ds, h, bd):
  match xs:
    case Nil{}:
      tb
    case Con{El.Arg{+q, +x}, +rest}:
      se_tb = sxpe.tb.spine(rest, ds, Bk.Term.App{q, h, x}, bd, tb)
      SE.se.tb.app_f(ds, q, h, x, bd, se_tb)

def sxpe.tb.argv(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +hl: {El.Quan.live(q) == True{} : Bool}, +H: Bk.Term, +x: Bk.Term,
  +n: Nat, +s: Nat, +cap: Nat,
  th: SS.TermBound(ds, H, SS.Bound.fin{n, s, cap}),
  tb3: SS.TermBound(ds, Bk.Term.App{q, H, x}, SS.Bound.fin{n, s, cap}),
  tb4: SS.TermBound(ds, Bk.Term.App{q, H, x}, SS.Bound.fin{n, s, cap})) -> SS.TermBound(ds, x, SS.Bound.fin{n, s, cap}):
  (+k2, p1) = th
  (+uh, hp_raw) = p1
  +hp : {Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, H, uh, s) && El.Eval.vals(ds, uh, False{}) == True{} : Bool} = hp_raw
  +P = Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, H, uh, s)
  +hpk = K.bool.and_r(Nat.is_le(k2, n), SS.Eval.peak(ds, k2, H, uh, s), K.bool.and_l(P, El.Eval.vals(ds, uh, False{}), hp))
  +hvu = K.bool.and_r(P, El.Eval.vals(ds, uh, False{}), hp)
  +hst = SE.se.steps.app_f(k2, ds, q, H, uh, x, SE.se.eval_peak.steps(k2, ds, H, uh, s, hpk))
  +A0 : Bk.Term = Bk.Term.App{q, H, x}
  +A1 : Bk.Term = Bk.Term.App{q, uh, x}
  h0 = SE.se.steps0.of_steps(ds, A0, A1, SS.Bound.fin{n, s, cap}, (k2, hst), tb3)
  SE.se.tb.app_x(ds, q, uh, x, SS.Bound.fin{n, s, cap}, hvu, hl,
    SE.se.termbound.step0(ds, A0, A1, SS.Bound.fin{n, s, cap}, tb4, h0))

def sxpe.tb.arg(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +hl: {El.Quan.live(q) == True{} : Bool}, +H: Bk.Term, +x: Bk.Term,
  bd: SS.Bound, tb: SS.TermBound(ds, Bk.Term.App{q, H, x}, bd)) -> SS.TermBound(ds, x, bd):
  match bd tb:
    case SS.Bound.any{} _:
      Unit{}
    case SS.Bound.fin{+n, +s, +cap} tb1:
      SE.se.termbound.with_dup(ds, Bk.Term.App{q, H, x}, SS.Bound.fin{n, s, cap}, tb1, SS.TermBound(ds, x, SS.Bound.fin{n, s, cap}), ta => tb2 =>
        SE.se.termbound.with_dup(ds, Bk.Term.App{q, H, x}, SS.Bound.fin{n, s, cap}, tb2, SS.TermBound(ds, x, SS.Bound.fin{n, s, cap}), tb3 => tb4 =>
          sxpe.tb.argv(ds, q, hl, H, x, n, s, cap, SE.se.tb.app_f(ds, q, H, x, SS.Bound.fin{n, s, cap}, ta), tb3, tb4)))

def sxpe.tb.go(args: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +H: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, El.Term.spine(SS.ArgsToEl(args, ets), H), bd)) -> SX.sx.ArgsTB(ds, ets, args, bd):
  match args:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}:
      sxpe.tb.go(rest, ds, ets, Bk.Term.App{Bk.Quan.Q0{}, H, El.Term.subst(t, ets, 0n)}, bd, tb)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}:
      +x = El.Term.subst(t, ets, 0n)
      +H1 : Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, H, x}
      SE.se.termbound.with_dup(ds, El.Term.spine(SS.ArgsToEl(rest, ets), H1), bd, tb,
        SX.sx.ArgsTB(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t}, rest}, bd), ta => tb2 =>
          (sxpe.tb.arg(ds, Bk.Quan.Q1{}, {==}, H, x, bd, sxpe.tb.spine(SS.ArgsToEl(rest, ets), ds, H1, bd, ta)),
            sxpe.tb.go(rest, ds, ets, H1, bd, tb2)))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}:
      +x = El.Term.subst(t, ets, 0n)
      +H1 : Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, H, x}
      SE.se.termbound.with_dup(ds, El.Term.spine(SS.ArgsToEl(rest, ets), H1), bd, tb,
        SX.sx.ArgsTB(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t}, rest}, bd), ta => tb2 =>
          (sxpe.tb.arg(ds, Bk.Quan.Q2{}, {==}, H, x, bd, sxpe.tb.spine(SS.ArgsToEl(rest, ets), ds, H1, bd, ta)),
            sxpe.tb.go(rest, ds, ets, H1, bd, tb2)))

# --- a stuck argument makes the call stuck ---

def sxpe.lift.st(+xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +H0: Bk.Term, +H: Bk.Term, +m0: Nat,
  +hm0: {El.Eval.steps(m0, ds, H0) == Some{H} : Maybe<Bk.Term>},
  hst: SS.Eval.stuck(ds, H)) -> SS.Eval.stuck(ds, El.Term.spine(xs, H0)):
  SE.se.eval_stuck.of_steps0(ds, El.Term.spine(xs, H0), El.Term.spine(xs, H),
    (m0, SE.se.steps.spine_head(m0, xs, ds, H0, H, hm0)), SE.se.stuck.spine_head(xs, ds, H, hst))

def sxpe.lift.here(+xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +hl: {El.Quan.live(q) == True{} : Bool},
  +H0: Bk.Term, +H: Bk.Term, +x: Bk.Term, +m0: Nat,
  +hm0: {El.Eval.steps(m0, ds, H0) == Some{H} : Maybe<Bk.Term>},
  +hvH: {El.Eval.vals(ds, H, False{}) == True{} : Bool},
  hst: SS.Eval.stuck(ds, x)) -> SS.Eval.stuck(ds, El.Term.spine(xs, Bk.Term.App{q, H0, x})):
  sxpe.lift.st(xs, ds, Bk.Term.App{q, H0, x}, Bk.Term.App{q, H, x}, m0,
    SE.se.steps.app_f(m0, ds, q, H0, H, x, hm0), SE.se.stuck.app_x(ds, q, H, x, hvH, hl, hst))

# the spine on a Ref head with call info, from a prefix H (H0 steps to H in m0 steps)
def sxpe.lift.go(args: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +n: Nat,
  +b: Bk.Term, +qm: U32, +hb: PrI.e.DefBody(ds, k, b),
  +hsg: {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{n, qm} : Cg.Cg.SigRes},
  +bd: SS.Bound, +H0: Bk.Term, +H: Bk.Term, +j: Nat, +m0: Nat,
  +hm0: {El.Eval.steps(m0, ds, H0) == Some{H} : Maybe<Bk.Term>},
  hok: SE.HeadOk(ds, H),
  +hh: {El.Term.head(H) == Bk.Term.Ref{k} : Bk.Term},
  +hj: {List.length(&2, El.Arg, El.Term.args(H, Nil{})) == j : Nat},
  +hn: {Nat.add(j, List.length(&2, Cg.Cg.Arg, args)) == n : Nat},
  ast: SX.sx.ArgsStuck(ds, ets, args, bd)) -> SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(args, ets), H0)):
  match args hok ast:
    case Nil{} _ h:
      Empty.absurd(SS.Eval.stuck(ds, H0), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Nil{}} _ h:
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, H0, El.Term.subst(t, ets, 0n)}), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Con{+a2, +r}} Inr{hst} h:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, Con{a2, r}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Con{+a2, +r}} Inl{+hv} h:
      +x = El.Term.subst(t, ets, 0n)
      +H1 : Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, H, x}
      +LA = List.length(&2, El.Arg, El.Term.args(H, [El.Arg{Bk.Quan.Q0{}, x}]))
      +hlen : {LA == 1n+j : Nat} =
        Equal.trans(Nat, LA, 1n+List.length(&2, El.Arg, El.Term.args(H, Nil{})), 1n+j,
          sxpe.alen(H, El.Arg{Bk.Quan.Q0{}, x}, Nil{}),
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, El.Term.args(H, Nil{})), j, hj))
      +hlt : {Nat.is_lt(LA, n) == True{} : Bool} =
        (%Equal.sym(Nat, LA, 1n+j, hlen) : {Nat.is_lt(_, n) == True{} : Bool};
          (%hn : {Nat.is_lt(1n+j, _) == True{} : Bool}; sxpe.lt_add(j, List.length(&2, Cg.Cg.Arg, r))))
      +hnf1 = sxpe.nf(ds, k, n, b, qm, hb, hsg, Bk.Quan.Q0{}, H, x, hh, hlt, AP.am.ev.stops(ds, H, hv), {==})
      +hn1 : {Nat.add(1n+j, List.length(&2, Cg.Cg.Arg, Con{a2, r})) == n : Nat} =
        Equal.trans(Nat, 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)), Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), n,
          Equal.sym(Nat, Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)),
            TG.tg5.add_succ(j, 1n+List.length(&2, Cg.Cg.Arg, r))), hn)
      sxpe.lift.go(Con{a2, r}, ds, ets, k, n, b, qm, hb, hsg, bd, Bk.Term.App{Bk.Quan.Q0{}, H0, x}, H1, 1n+j, m0,
        SE.se.steps.app_f(m0, ds, Bk.Quan.Q0{}, H0, H, x, hm0), SE.se.spine.head_ok_next(ds, H1, sxpe.nf_is(ds, H1, hnf1)), hh, hlen, hn1, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inr{hst} Inl{st}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t}, Nil{}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inr{hst} Inr{p}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t}, Nil{}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inl{+hv} Inl{st}:
      sxpe.lift.here(SS.ArgsToEl(Nil{}, ets), ds, Bk.Quan.Q1{}, {==}, H0, H, El.Term.subst(t, ets, 0n), m0, hm0, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inl{+hv} Inr{p}:
      (+v, p1) = p
      (hvv_raw, p2) = p1
      (st0b, ast2) = p2
      +hvv : {El.Eval.vals(ds, v, False{}) == True{} : Bool} = hvv_raw
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, H0, El.Term.subst(t, ets, 0n)}), ast2)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a2, +r}} Inr{hst} Inl{st}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t}, Con{a2, r}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a2, +r}} Inr{hst} Inr{p}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t}, Con{a2, r}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a2, +r}} Inl{+hv} Inl{st}:
      sxpe.lift.here(SS.ArgsToEl(Con{a2, r}, ets), ds, Bk.Quan.Q1{}, {==}, H0, H, El.Term.subst(t, ets, 0n), m0, hm0, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a2, +r}} Inl{+hv} Inr{p}:
      (+v, p1) = p
      (hvv_raw, p2) = p1
      (st0b, ast2) = p2
      +hvv : {El.Eval.vals(ds, v, False{}) == True{} : Bool} = hvv_raw
      SE.se.steps0.with_steps(ds, El.Term.subst(t, ets, 0n), v, bd, st0b, SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a2, r}, ets), Bk.Term.App{Bk.Quan.Q1{}, H0, El.Term.subst(t, ets, 0n)})),
        +kt => +hkt =>
          +hm1 = SE.se.eval_steps.add(m0, kt, ds, Bk.Term.App{Bk.Quan.Q1{}, H0, El.Term.subst(t, ets, 0n)},
            Bk.Term.App{Bk.Quan.Q1{}, H, El.Term.subst(t, ets, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, H, v},
            SE.se.steps.app_f(m0, ds, Bk.Quan.Q1{}, H0, H, El.Term.subst(t, ets, 0n), hm0),
            SE.se.steps.app_x(kt, ds, Bk.Quan.Q1{}, H, El.Term.subst(t, ets, 0n), v, hv, {==}, hkt))
          +x = El.Term.subst(t, ets, 0n)
          +H1 : Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, H, v}
          +LA = List.length(&2, El.Arg, El.Term.args(H, [El.Arg{Bk.Quan.Q1{}, v}]))
          +hlen : {LA == 1n+j : Nat} =
            Equal.trans(Nat, LA, 1n+List.length(&2, El.Arg, El.Term.args(H, Nil{})), 1n+j,
              sxpe.alen(H, El.Arg{Bk.Quan.Q1{}, v}, Nil{}),
              Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, El.Term.args(H, Nil{})), j, hj))
          +hlt : {Nat.is_lt(LA, n) == True{} : Bool} =
            (%Equal.sym(Nat, LA, 1n+j, hlen) : {Nat.is_lt(_, n) == True{} : Bool};
              (%hn : {Nat.is_lt(1n+j, _) == True{} : Bool}; sxpe.lt_add(j, List.length(&2, Cg.Cg.Arg, r))))
          +hnf1 = sxpe.nf(ds, k, n, b, qm, hb, hsg, Bk.Quan.Q1{}, H, v, hh, hlt, AP.am.ev.stops(ds, H, hv), hvv)
          +hn1 : {Nat.add(1n+j, List.length(&2, Cg.Cg.Arg, Con{a2, r})) == n : Nat} =
            Equal.trans(Nat, 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)), Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), n,
              Equal.sym(Nat, Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)),
                TG.tg5.add_succ(j, 1n+List.length(&2, Cg.Cg.Arg, r))), hn)
          sxpe.lift.go(Con{a2, r}, ds, ets, k, n, b, qm, hb, hsg, bd, Bk.Term.App{Bk.Quan.Q1{}, H0, x}, H1, 1n+j, Nat.add(m0, kt),
            hm1, SE.se.spine.head_ok_next(ds, H1, sxpe.nf_is(ds, H1, hnf1)), hh, hlen, hn1, ast2))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inr{hst} Inl{st}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t}, Nil{}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inr{hst} Inr{p}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t}, Nil{}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inl{+hv} Inl{st}:
      sxpe.lift.here(SS.ArgsToEl(Nil{}, ets), ds, Bk.Quan.Q2{}, {==}, H0, H, El.Term.subst(t, ets, 0n), m0, hm0, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inl{+hv} Inr{p}:
      (+v, p1) = p
      (hvv_raw, p2) = p1
      (st0b, ast2) = p2
      +hvv : {El.Eval.vals(ds, v, False{}) == True{} : Bool} = hvv_raw
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, H0, El.Term.subst(t, ets, 0n)}), ast2)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a2, +r}} Inr{hst} Inl{st}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t}, Con{a2, r}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a2, +r}} Inr{hst} Inr{p}:
      sxpe.lift.st(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t}, Con{a2, r}}, ets), ds, H0, H, m0, hm0, hst)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a2, +r}} Inl{+hv} Inl{st}:
      sxpe.lift.here(SS.ArgsToEl(Con{a2, r}, ets), ds, Bk.Quan.Q2{}, {==}, H0, H, El.Term.subst(t, ets, 0n), m0, hm0, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a2, +r}} Inl{+hv} Inr{p}:
      (+v, p1) = p
      (hvv_raw, p2) = p1
      (st0b, ast2) = p2
      +hvv : {El.Eval.vals(ds, v, False{}) == True{} : Bool} = hvv_raw
      SE.se.steps0.with_steps(ds, El.Term.subst(t, ets, 0n), v, bd, st0b, SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a2, r}, ets), Bk.Term.App{Bk.Quan.Q2{}, H0, El.Term.subst(t, ets, 0n)})),
        +kt => +hkt =>
          +hm1 = SE.se.eval_steps.add(m0, kt, ds, Bk.Term.App{Bk.Quan.Q2{}, H0, El.Term.subst(t, ets, 0n)},
            Bk.Term.App{Bk.Quan.Q2{}, H, El.Term.subst(t, ets, 0n)}, Bk.Term.App{Bk.Quan.Q2{}, H, v},
            SE.se.steps.app_f(m0, ds, Bk.Quan.Q2{}, H0, H, El.Term.subst(t, ets, 0n), hm0),
            SE.se.steps.app_x(kt, ds, Bk.Quan.Q2{}, H, El.Term.subst(t, ets, 0n), v, hv, {==}, hkt))
          +x = El.Term.subst(t, ets, 0n)
          +H1 : Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, H, v}
          +LA = List.length(&2, El.Arg, El.Term.args(H, [El.Arg{Bk.Quan.Q2{}, v}]))
          +hlen : {LA == 1n+j : Nat} =
            Equal.trans(Nat, LA, 1n+List.length(&2, El.Arg, El.Term.args(H, Nil{})), 1n+j,
              sxpe.alen(H, El.Arg{Bk.Quan.Q2{}, v}, Nil{}),
              Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, El.Arg, El.Term.args(H, Nil{})), j, hj))
          +hlt : {Nat.is_lt(LA, n) == True{} : Bool} =
            (%Equal.sym(Nat, LA, 1n+j, hlen) : {Nat.is_lt(_, n) == True{} : Bool};
              (%hn : {Nat.is_lt(1n+j, _) == True{} : Bool}; sxpe.lt_add(j, List.length(&2, Cg.Cg.Arg, r))))
          +hnf1 = sxpe.nf(ds, k, n, b, qm, hb, hsg, Bk.Quan.Q2{}, H, v, hh, hlt, AP.am.ev.stops(ds, H, hv), hvv)
          +hn1 : {Nat.add(1n+j, List.length(&2, Cg.Cg.Arg, Con{a2, r})) == n : Nat} =
            Equal.trans(Nat, 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)), Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), n,
              Equal.sym(Nat, Nat.add(j, 2n+List.length(&2, Cg.Cg.Arg, r)), 1n+Nat.add(j, 1n+List.length(&2, Cg.Cg.Arg, r)),
                TG.tg5.add_succ(j, 1n+List.length(&2, Cg.Cg.Arg, r))), hn)
          sxpe.lift.go(Con{a2, r}, ds, ets, k, n, b, qm, hb, hsg, bd, Bk.Term.App{Bk.Quan.Q2{}, H0, x}, H1, 1n+j, Nat.add(m0, kt),
            hm1, SE.se.spine.head_ok_next(ds, H1, sxpe.nf_is(ds, H1, hnf1)), hh, hlen, hn1, ast2))

# one argument: the call itself is the only App, so no prefix matters
def sxpe.lift.one(args: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, +bd: SS.Bound,
  +hv: {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool},
  +h1: {List.length(&2, Cg.Cg.Arg, args) == 1n : Nat},
  ast: SX.sx.ArgsStuck(ds, ets, args, bd)) -> SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{k})):
  match args ast:
    case Nil{} h:
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.Ref{k}), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Con{+a2, +r}} _:
      BSG.bsg.s_z(List.length(&2, Cg.Cg.Arg, r), SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a2, r}, ets), Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)})),
        BSG.bsg.sinj(1n+List.length(&2, Cg.Cg.Arg, r), 0n, h1))
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Nil{}} h:
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)}), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a2, +r}} _:
      BSG.bsg.s_z(List.length(&2, Cg.Cg.Arg, r), SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a2, r}, ets), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)})),
        BSG.bsg.sinj(1n+List.length(&2, Cg.Cg.Arg, r), 0n, h1))
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inl{st}:
      sxpe.lift.here(Nil{}, ds, Bk.Quan.Q1{}, {==}, Bk.Term.Ref{k}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n), 0n, {==}, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Inr{p}:
      (+v, p1) = p
      (_, p2) = p1
      (_, ast2) = p2
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)}), ast2)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a2, +r}} _:
      BSG.bsg.s_z(List.length(&2, Cg.Cg.Arg, r), SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a2, r}, ets), Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)})),
        BSG.bsg.sinj(1n+List.length(&2, Cg.Cg.Arg, r), 0n, h1))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inl{st}:
      sxpe.lift.here(Nil{}, ds, Bk.Quan.Q2{}, {==}, Bk.Term.Ref{k}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n), 0n, {==}, hv, st)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Inr{p}:
      (+v, p1) = p
      (_, p2) = p1
      (_, ast2) = p2
      Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{k}, El.Term.subst(t, ets, 0n)}), ast2)

def sxpe.pfx.one(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, vargs: List<&2, El.Arg>,
  +h1: {List.length(&2, El.Arg, vargs) == 1n : Nat}) ->
  {SE.PrefixNoStep(ds, vargs, Bk.Term.Ref{k}) == True{} : Bool}:
  match vargs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +v}, Nil{}}:
      {==}
    case Con{+a, Con{+a2, +r}}:
      BSG.bsg.s_z(List.length(&2, El.Arg, r), {SE.PrefixNoStep(ds, Con{a, Con{a2, r}}, Bk.Term.Ref{k}) == True{} : Bool},
        BSG.bsg.sinj(1n+List.length(&2, El.Arg, r), 0n, h1))

# --- the primitives: each body takes a term, and a binary one has signature ok{2, qm} ---

def sxpe.pk(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +k0: List<&2, Word(8n)>, +b: Bk.Term, -G: Type,
  +e: {k == k0 : List<&2, Word(8n)>}, hd: Pr.HasDef(ds, k0, b), kf: @+hb:PrI.e.DefBody(ds, k, b) -> G) -> G:
  PrI.e.has_def_elim(ds, k0, b, G, hd, +hdb =>
    kf((%Equal.sym(List<&2, Word(8n)>, k, k0, e) : PrI.e.DefBody(ds, _, b); hdb)))

def sxpe.prim.vhi(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type, ok: Pr.PrimOk.hi(ds, k, n),
  kf: @+b:Bk.Term -> @+hb:PrI.e.DefBody(ds, k, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> G) -> G:
  match n:
    case 0n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), hb, {==}))
    case 1n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      sxpe.pk(ds, k, Pr.K.une(), Pr.B.une(), G, e, r4, +hb => kf(Pr.B.une(), hb, {==}))
    case 2n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), hb, {==}))
    case 3n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), hb, {==}))
    case 4n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), hb, {==}))
    case 5n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), hb, {==}))
    case 6n:
      (_, r1) = ok
      (_, r2) = r1
      PrI.e.has_def_elim(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), G, r2, +hb => kf(Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), hb, {==}))
    case 7n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nadd(), Pr.B.nadd(), G, e, r1, +hb => kf(Pr.B.nadd(), hb, {==}))
    case 8n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nsub(), Pr.B.nsub(), G, e, r1, +hb => kf(Pr.B.nsub(), hb, {==}))
    case 9n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), hb, {==}))
    case 10n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), hb, {==}))
    case 11n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), hb, {==}))
    case 12n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nmax(), Pr.B.nmax(), G, e, r1, +hb => kf(Pr.B.nmax(), hb, {==}))
    case 13n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.wtnat(), Pr.B.wtnat(), G, e, r2, +hb => kf(Pr.B.wtnat(), hb, {==}))
    case 14n:
      (+kbeq, r0) = ok
      (_, r1) = r0
      (_, r2) = r1
      PrI.e.has_def_elim(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), G, r2, +hb => kf(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), hb, {==}))
    case 15n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.band(), Pr.B.band(), G, e, r1, +hb => kf(Pr.B.band(), hb, {==}))
    case 16n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.bor(), Pr.B.bor(), G, e, r1, +hb => kf(Pr.B.bor(), hb, {==}))
    case 17n+_:
      Empty.absurd(G, ok)

def sxpe.prim.v(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type, ok: Pr.PrimOk.nat(ds, k, n),
  kf: @+b:Bk.Term -> @+hb:PrI.e.DefBody(ds, k, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, ok)
    case 1n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), G, e, r2, +hb => kf(Mc.Pt.u32_un(Pr.K.winc()), hb, {==}))
    case 2n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wshl()), hb, {==}))
    case 3n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wshr()), hb, {==}))
    case 4n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot()), G, e, r3, +hb => kf(Mc.Pt.u32_un(Pr.K.wnot()), hb, {==}))
    case 5n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      sxpe.pk(ds, k, Pr.K.uzero(), Pr.B.uzero(), G, e, r5, +hb => kf(Pr.B.uzero(), hb, {==}))
    case 6n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      sxpe.pk(ds, k, Pr.K.ufnat(), Pr.B.ufnat(), G, e, r4, +hb => kf(Pr.B.ufnat(), hb, {==}))
    case 7n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.utnat(), Pr.B.utnat(), G, e, r3, +hb => kf(Pr.B.utnat(), hb, {==}))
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
      sxpe.pk(ds, k, Pr.K.ndbl(), Pr.B.ndbl(), G, e, r1, +hb => kf(Pr.B.ndbl(), hb, {==}))
    case 11n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.bnot(), Pr.B.bnot(), G, e, r1, +hb => kf(Pr.B.bnot(), hb, {==}))
    case 12n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wadd()), hb, {==}))
    case 13n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wsub()), hb, {==}))
    case 14n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wand()), hb, {==}))
    case 15n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wor()), hb, {==}))
    case 16n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      sxpe.pk(ds, k, Pr.K.umax(), Pr.B.umax(), G, e, r5, +hb => kf(Pr.B.umax(), hb, {==}))
    case 17n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), G, e, r2, +hb => kf(Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), hb, {==}))
    case 18n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), G, e, r2, +hb => kf(Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), hb, {==}))
    case 19n:
      (+e, r1) = ok
      (_, hd) = r1
      sxpe.pk(ds, k, Pr.K.ucmp(), Pr.B.ucmp(), G, e, hd, +hb => kf(Pr.B.ucmp(), hb, {==}))
    case 20n+r:
      sxpe.prim.vhi(r, ds, k, G, ok, kf)

def sxpe.prim.shi(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type, ok: Pr.PrimOk.hi(ds, k, n),
  kf: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(ds, k, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{2n, bq} : Cg.Cg.SigRes} -> G) -> G:
  match n:
    case 0n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), 3, hb, {==}, {==}))
    case 1n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      sxpe.pk(ds, k, Pr.K.une(), Pr.B.une(), G, e, r4, +hb => kf(Pr.B.une(), 3, hb, {==}, {==}))
    case 2n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), 3, hb, {==}, {==}))
    case 3n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), 3, hb, {==}, {==}))
    case 4n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), 3, hb, {==}, {==}))
    case 5n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), 3, hb, {==}, {==}))
    case 6n:
      (_, r1) = ok
      (_, r2) = r1
      PrI.e.has_def_elim(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), G, r2, +hb => kf(Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), 3, hb, {==}, {==}))
    case 7n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nadd(), Pr.B.nadd(), G, e, r1, +hb => kf(Pr.B.nadd(), 3, hb, {==}, {==}))
    case 8n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nsub(), Pr.B.nsub(), G, e, r1, +hb => kf(Pr.B.nsub(), 3, hb, {==}, {==}))
    case 9n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), 3, hb, {==}, {==}))
    case 10n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), 3, hb, {==}, {==}))
    case 11n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), G, e, r3, +hb => kf(Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), 3, hb, {==}, {==}))
    case 12n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.nmax(), Pr.B.nmax(), G, e, r1, +hb => kf(Pr.B.nmax(), 3, hb, {==}, {==}))
    case 13n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.wtnat(), Pr.B.wtnat(), G, e, r2, +hb => kf(Pr.B.wtnat(), 3, hb, {==}, {==}))
    case 14n:
      (+kbeq, r0) = ok
      (_, r1) = r0
      (_, r2) = r1
      PrI.e.has_def_elim(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), G, r2, +hb => kf(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), 3, hb, {==}, {==}))
    case 15n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.band(), Pr.B.band(), G, e, r1, +hb => kf(Pr.B.band(), 3, hb, {==}, {==}))
    case 16n:
      (+e, r1) = ok
      sxpe.pk(ds, k, Pr.K.bor(), Pr.B.bor(), G, e, r1, +hb => kf(Pr.B.bor(), 3, hb, {==}, {==}))
    case 17n+_:
      Empty.absurd(G, ok)

def sxpe.prim.s(n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type, ok: Pr.PrimOk.nat(ds, k, n), hl: N.Le(12n, n),
  kf: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(ds, k, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{2n, bq} : Cg.Cg.SigRes} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, ok)
    case 1n:
      Empty.absurd(G, hl)
    case 2n:
      Empty.absurd(G, hl)
    case 3n:
      Empty.absurd(G, hl)
    case 4n:
      Empty.absurd(G, hl)
    case 5n:
      Empty.absurd(G, hl)
    case 6n:
      Empty.absurd(G, hl)
    case 7n:
      Empty.absurd(G, hl)
    case 8n:
      Empty.absurd(G, hl)
    case 9n:
      Empty.absurd(G, hl)
    case 10n:
      Empty.absurd(G, hl)
    case 11n:
      Empty.absurd(G, hl)
    case 12n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wadd()), 3, hb, {==}, {==}))
    case 13n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wsub()), 3, hb, {==}, {==}))
    case 14n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wand()), 3, hb, {==}, {==}))
    case 15n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      sxpe.pk(ds, k, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor()), G, e, r3, +hb => kf(Mc.Pt.u32_bin(Pr.K.wor()), 3, hb, {==}, {==}))
    case 16n:
      (+e, r1) = ok
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      sxpe.pk(ds, k, Pr.K.umax(), Pr.B.umax(), G, e, r5, +hb => kf(Pr.B.umax(), 3, hb, {==}, {==}))
    case 17n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), G, e, r2, +hb => kf(Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), 3, hb, {==}, {==}))
    case 18n:
      (+e, r1) = ok
      (_, r2) = r1
      sxpe.pk(ds, k, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), G, e, r2, +hb => kf(Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), 3, hb, {==}, {==}))
    case 19n:
      (+e, r1) = ok
      (_, hd) = r1
      sxpe.pk(ds, k, Pr.K.ucmp(), Pr.B.ucmp(), G, e, hd, +hb => kf(Pr.B.ucmp(), 3, hb, {==}, {==}))
    case 20n+r:
      sxpe.prim.shi(r, ds, k, G, ok, kf)


# --- what ref_call knows of its head ---

def sxpe.msome(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def sxpe.none_some(-A: Data, -G: Type, +v: A, +e: {None{} == Some{v} : Maybe<&2, A>}) -> G:
  K.bool.ff(G, Equal.cong(Maybe<&2, A>, Bool, m => sxpe.msome(A, m), None{}, Some{v}, e))

def sxpe.mif(-A: Data, ok: Bool, -t: Unit -> Maybe<&2, A>, +v: A,
  +h: {Mc.Img.maybe_if(A, ok, t, _ => None{}) == Some{v} : Maybe<&2, A>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      sxpe.none_some(A, {False{} == True{} : Bool}, v, h)

def sxpe.ge12.go(c: Cmp, +a: U32, rel: N.Rel(c, U32.to_nat(a), U32.to_nat(12)), +h: {Cmp.is_ge(c) == True{} : Bool}) ->
  N.Le(12n, U32.to_nat(a)):
  match c:
    case LT{}:
      K.bool.ff(N.Le(12n, U32.to_nat(a)), h)
    case EQ{}:
      N.le_rw_r(12n, U32.to_nat(12), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), U32.to_nat(12), rel), N.le_refl(12n))
    case GT{}:
      N.le_trans(12n, 13n, U32.to_nat(a), Unit{}, rel)

def sxpe.ge12(+a: U32, +h: {U32.is_ge(a, 12) == True{} : Bool}) -> N.Le(12n, U32.to_nat(a)):
  sxpe.ge12.go(U32.cmp(a, 12), a, N.U32.rel(a, 12), h)

def sxpe.ne0(+a: U32, hl: N.Le(12n, U32.to_nat(a))) -> {U32.is_ne(a, 0) == True{} : Bool}:
  K.bool.case(U32.is_eq(a, 0), {U32.is_ne(a, 0) == True{} : Bool},
    +ht => Empty.absurd({U32.is_ne(a, 0) == True{} : Bool},
      (%TG.tg5.u32_eq_ok(a, 0, ht) : N.Le(12n, U32.to_nat(_)); hl)),
    +hf =>
      +hf2 : {Cmp.is_eq(U32.cmp(a, 0)) == False{} : Bool} = hf
      (%Equal.sym(Bool, Cmp.is_eq(U32.cmp(a, 0)), False{}, hf2) : {Bool.not(_) == True{} : Bool}; {==}))

# a def body that takes a term makes its Ref a value
def sxpe.ref_val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +hb: PrI.e.DefBody(ds, k, b),
  +ht: {Cg.Cg.takes_term(b) == True{} : Bool}) -> {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}:
  PrI.e.val_elim(ds, Bk.Term.Ref{k}, {El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool},
    PrI.e.val.ref_waits(ds, k, b, hb, SX2.sx2.walk_tt(b, ht)), +hs => +hv => hv)

def sxpe.ref_ns(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +hb: PrI.e.DefBody(ds, k, b),
  +ht: {Cg.Cg.takes_term(b) == True{} : Bool}) -> {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>}:
  PrI.e.val_elim(ds, Bk.Term.Ref{k}, {El.Eval.step(ds, Bk.Term.Ref{k}) == None{} : Maybe<Bk.Term>},
    PrI.e.val.ref_waits(ds, k, b, hb, SX2.sx2.walk_tt(b, ht)), +hs => +hv => hs)

def sxpe.info.fbv(+x: Hp.Cx, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, -G: Type,
  w: &v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), hk, v) & {Cg.Cg.takes_term(v) == True{} : Bool},
  +h1: {List.length(&2, Cg.Cg.Arg, args) == 1n : Nat}, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  (v, w1) = w
  (hdef, +htk) = w1
  PrI.e.has_def_elim(Hp.Cx.ds(x), hk, v, G, hdef, +hdb => kone(v, hdb, htk, h1))

def sxpe.info.fb(tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +rs: List<&2, Nat>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out, +k: Nat, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  cs: SS.ConstsOk(x, meta, m0, consts),
  +hmo: {Cg.Cg.ref_call.fallback(tail, k, owned, Mc.Img.trie.find(rc, hk), Mc.Img.trie.find(consts, hk), args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  -G: Type, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  match tail:
    case False{}:
      sxpe.none_some(Cg.Cg.Out, G, o, hmo)
    case True{}:
      +hc = sxpe.mif(Cg.Cg.Out, Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Mc.Img.trie.find(consts, hk), 1),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(rc, hk))), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(k, owned, dst)]),
          Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}, o, hmo)
      +X3 = Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n)
      +hcat = TG.tg5.u32_eq_ok(Mc.Img.trie.find(consts, hk), 1, K.bool.and_r(X3, U32.is_eq(Mc.Img.trie.find(consts, hk), 1), hc))
      +hn1 = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), 1n,
        K.bool.and_r(Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), K.bool.and_l(X3, U32.is_eq(Mc.Img.trie.find(consts, hk), 1), hc)))
      sxpe.info.fbv(x, hk, args, G,
        (%hcat : SS.ConstsOk.of(U32.is_ge(_, 2), U32.is_eq(_, 1), x, meta, m0, hk, _); cs(hk)), hn1, kone)

# what CgTrieOk.at gives for a compiled callee
def sxpe.DirW(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>, +cinfo: U32) -> Type:
  &fn:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, Cg.Cg.info.id(cinfo)))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    SS.FuncOk(x, meta, extra, fn, hk, Cg.Cg.info.arity(cinfo), Cg.Cg.info.qmask(cinfo)) &
    (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), hk, v) &
      ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(cinfo), Cg.Cg.info.qmask(cinfo)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(cinfo), 4n) == True{} : Bool}))

def sxpe.info.dir(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +cinfo: U32, -G: Type,
  w: sxpe.DirW(x, meta, extra, hk, cinfo),
  +hna: {List.length(&2, Cg.Cg.Arg, args) == Cg.Cg.info.arity(cinfo) : Nat}, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G) -> G:
  (fn, w1) = w
  (_, w2) = w1
  (_, w3) = w2
  (v, w4) = w3
  (hdef, w5) = w4
  (hsig_raw, w6) = w5
  (htk_raw, _) = w6
  +hsig : {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(cinfo), Cg.Cg.info.qmask(cinfo)} : Cg.Cg.SigRes} = hsig_raw
  +htk : {Cg.Cg.takes_term(v) == True{} : Bool} = htk_raw
  PrI.e.has_def_elim(Hp.Cx.ds(x), hk, v, G, hdef, +hdb =>
    ksig(v, Cg.Cg.info.qmask(cinfo), hdb, htk,
      (%Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(cinfo), hna) : {Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{_, Cg.Cg.info.qmask(cinfo)} : Cg.Cg.SigRes}; hsig)))

def sxpe.info.other(cd: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out, +sk: List<&2, Word(8n)>, +sat: U32, +c2: U32, +ar: Nat, +qm: U32, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +ecd: {U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail == cd : Bool},
  +hmo: {Cg.Cg.ref_call.other(cd, tail, Cg.Cg.Ctx{sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, owned, Mc.Img.trie.find(rc, hk), Mc.Img.trie.find(consts, hk), args, rs, dst, nr2, Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.pure(Mc.Img.trie.find(cg, hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(cg, hk))) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  cs: SS.ConstsOk(x, meta, m0, consts), cgt: SS.CgTrieOk(x, meta, extra, cg),
  -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  match cd:
    case True{}:
      +h5 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0), tail, ecd)
      +h4 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10), U32.is_ne(Mc.Img.trie.find(rc, hk), 0), h5)
      +h3 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))), U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10), h4)
      +h2 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))), h3)
      +hcid = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))), h2)
      +hna = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk)), K.bool.and_r(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))), h2))
      sxpe.info.dir(x, meta, extra, hk, args, Mc.Img.trie.find(cg, hk), G, cgt(hk, hcid), hna, ksig)
    case False{}:
      sxpe.info.fb(tail, x, meta, extra, m0, owned, hk, args, rs, dst, nr2, o, ar, rc, consts, cs, hmo, G, kone)

def sxpe.info.p1(+x: Hp.Cx, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +cmeta: Mc.Img.Trie,
  pm: SS.PrimsMetaOk(Hp.Cx.ds(x), cmeta), +e1: {U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == True{} : Bool}, -G: Type, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  +X3 = U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n)
  +h3 = K.bool.and_l(X3, U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), e1)
  +h2 = K.bool.and_l(U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), h3)
  +hne = K.bool.and_l(U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0), U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11), h2)
  +hn1 = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), 1n, K.bool.and_r(U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), h3))
  sxpe.prim.v(U32.to_nat(U32.and(Mc.Img.trie.find(cmeta, hk), 255)), Hp.Cx.ds(x), hk, G, pm(hk, hne), +b => +hb => +ht => kone(b, hb, ht, hn1))

def sxpe.info.p2(+x: Hp.Cx, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +cmeta: Mc.Img.Trie,
  pm: SS.PrimsMetaOk(Hp.Cx.ds(x), cmeta), +e2: {U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3) == True{} : Bool}, -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G) -> G:
  +h2 = K.bool.and_l(U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), e2)
  +hge = K.bool.and_l(U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), h2)
  +hn2 = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), 2n, K.bool.and_r(U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n), h2))
  sxpe.prim.s(U32.to_nat(U32.and(Mc.Img.trie.find(cmeta, hk), 255)), Hp.Cx.ds(x), hk, G, pm(hk, sxpe.ne0(U32.and(Mc.Img.trie.find(cmeta, hk), 255), sxpe.ge12(U32.and(Mc.Img.trie.find(cmeta, hk), 255), hge))), sxpe.ge12(U32.and(Mc.Img.trie.find(cmeta, hk), 255), hge),
    +b => +bq => +hb => +ht => +hs =>
      ksig(b, bq, hb, ht, (%Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), 2n, hn2) : {Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{_, bq} : Cg.Cg.SigRes}; hs)))

def sxpe.info.prim(p1: Bool, p2: Bool, rs: List<&2, Nat>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out, +sk: List<&2, Word(8n)>, +sat: U32, +c2: U32, +ar: Nat, +qm: U32, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +e1: {U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == p1 : Bool}, +e2: {U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3) == p2 : Bool},
  +hmo: {Cg.Cg.ref_call.prim(p1, p2, rs, tail, Cg.Cg.Ctx{sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, owned, hk, U32.and(Mc.Img.trie.find(cmeta, hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  pm: SS.PrimsMetaOk(Hp.Cx.ds(x), cmeta), cs: SS.ConstsOk(x, meta, m0, consts), cgt: SS.CgTrieOk(x, meta, extra, cg),
  -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  match p1 p2 rs:
    case True{} True{} Con{+r0, +rr}:
      sxpe.info.p1(x, hk, args, cmeta, pm, e1, G, kone)
    case True{} False{} Con{+r0, +rr}:
      sxpe.info.p1(x, hk, args, cmeta, pm, e1, G, kone)
    case True{} True{} Nil{}:
      sxpe.info.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail, x, meta, extra, m0, tail, owned, hk, args, Nil{}, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, hmo, cs, cgt, G, ksig, kone)
    case True{} False{} Nil{}:
      sxpe.info.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail, x, meta, extra, m0, tail, owned, hk, args, Nil{}, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, hmo, cs, cgt, G, ksig, kone)
    case False{} True{} Con{+r0, Con{+r1, +rr}}:
      sxpe.info.p2(x, hk, args, cmeta, pm, e2, G, ksig)
    case False{} True{} Con{+r0, Nil{}}:
      sxpe.info.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail, x, meta, extra, m0, tail, owned, hk, args, Con{r0, Nil{}}, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, hmo, cs, cgt, G, ksig, kone)
    case False{} True{} Nil{}:
      sxpe.info.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail, x, meta, extra, m0, tail, owned, hk, args, Nil{}, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, hmo, cs, cgt, G, ksig, kone)
    case False{} False{} +rs2:
      sxpe.info.other(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(cg, hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) && U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail, x, meta, extra, m0, tail, owned, hk, args, rs2, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, hmo, cs, cgt, G, ksig, kone)

def sxpe.info.self(is_self: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out, +sk: List<&2, Word(8n)>, +sat: U32, +c2: U32, +ar: Nat, +qm: U32, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +sbody: Bk.Term, hdef: Pr.HasDef(Hp.Cx.ds(x), sk, sbody),
  +hb1: {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) && Cg.Cg.takes_term(sbody) && U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk)) && SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m0, sat, sbody) == True{} : Bool},
  +hsig: {Cg.Cg.sig.go(sbody, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes},
  pm: SS.PrimsMetaOk(Hp.Cx.ds(x), cmeta), cs: SS.ConstsOk(x, meta, m0, consts), cgt: SS.CgTrieOk(x, meta, extra, cg),
  +eis: {tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), qm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0) == is_self : Bool},
  +hmo: {Cg.Cg.ref_call.self(is_self, tail, Cg.Cg.Ctx{sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, cbody}, owned, hk, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  match is_self:
    case True{}:
      +h4 = K.bool.and_l(tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), qm), U32.is_ne(Mc.Img.trie.find(rc, sk), 0), eis)
      +h3 = K.bool.and_l(tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), qm), h4)
      +h2 = K.bool.and_l(tail && Sd.Name.is_eq(hk, sk), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar), h3)
      +hke = PrI.p.name_eq_ok(hk, sk, K.bool.and_r(tail, Sd.Name.is_eq(hk, sk), h2))
      +hna = TG.tg5.nat_eq_ok(List.length(&2, Cg.Cg.Arg, args), ar, K.bool.and_r(tail && Sd.Name.is_eq(hk, sk), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar), h3))
      +T5 = Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) && Cg.Cg.takes_term(sbody) && U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk))
      +T4 = Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) && Cg.Cg.takes_term(sbody)
      +ht = K.bool.and_r(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16), Cg.Cg.takes_term(sbody),
        K.bool.and_l(T4, U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk)),
          K.bool.and_l(T5, SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m0, sat, sbody), hb1)))
      PrI.e.has_def_elim(Hp.Cx.ds(x), sk, sbody, G, hdef, +hdb =>
        ksig(sbody, qm, (%Equal.sym(List<&2, Word(8n)>, hk, sk, hke) : PrI.e.DefBody(Hp.Cx.ds(x), _, sbody); hdb), ht,
          (%Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), ar, hna) : {Cg.Cg.sig.go(sbody, 0n, 0n, 0) == Cg.Cg.SigRes.ok{_, qm} : Cg.Cg.SigRes}; hsig)))
    case False{}:
      sxpe.info.prim(U32.is_ne(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), U32.is_ge(U32.and(Mc.Img.trie.find(cmeta, hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), rs, x, meta, extra, m0, tail, owned, hk, args, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, {==}, {==}, hmo, pm, cs, cgt, G, ksig, kone)

def sxpe.info.ctx(ctx: Cg.Cg.Ctx, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  cok: SS.CtxOk(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +c2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg, +cbody}:
      (sbody, p1) = cok
      (hdef, p2) = p1
      (+hb1, p3) = p2
      (+hsig, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (_, p7) = p6
      (cs, p8) = p7
      (pm, cgt) = p8
      sxpe.info.self(tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), ar) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), qm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0), x, meta, extra, m0, tail, owned, hk, args, rs, dst, nr2, o, sk, sat, c2, ar, qm, ids, refs, rc, cmeta, consts, cg, sbody, hdef, hb1, hsig, pm, cs, cgt, {==}, hmo, G, ksig, kone)

# THEOREM: a compiled call's head has a def that takes a term, with a signature of the call's arity or one argument
def sxpe.info(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  -G: Type, ksig: @+b:Bk.Term -> @+bq:U32 -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+hs:{Cg.Cg.sig.go(b, 0n, 0n, 0) == Cg.Cg.SigRes.ok{List.length(&2, Cg.Cg.Arg, args), bq} : Cg.Cg.SigRes} -> G, kone: @+b:Bk.Term -> @+hb:PrI.e.DefBody(Hp.Cx.ds(x), hk, b) -> @+ht:{Cg.Cg.takes_term(b) == True{} : Bool} -> @+h1:{List.length(&2, Cg.Cg.Arg, args) == 1n : Nat} -> G) -> G:
  (_, r1) = op
  (_, r2) = r1
  (_, cok) = r2
  sxpe.info.ctx(ctx, x, meta, extra, m0, tail, owned, hk, args, rs, dst, nr2, o, cok, hmo, G, ksig, kone)

# --- the four eval-side facts of sxp.rc.* (same statements) ---

# the head of a compiled call is a value
def sxpe.rc.val(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>}
) -> {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Ref{hk}, False{}) == True{} : Bool}:
  sxpe.info(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo, {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Ref{hk}, False{}) == True{} : Bool},
    +b => +bq => +hb => +ht => +hsg => sxpe.ref_val(Hp.Cx.ds(x), hk, b, hb, ht),
    +b => +hb => +ht => +h1 => sxpe.ref_val(Hp.Cx.ds(x), hk, b, hb, ht))

# no strict prefix of a compiled call steps
def sxpe.rc.pfx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +vargs: List<&2, El.Arg>,
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool}
) -> {SE.PrefixNoStep(Hp.Cx.ds(x), vargs, Bk.Term.Ref{hk}) == True{} : Bool}:
  sxpe.info(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo, {SE.PrefixNoStep(Hp.Cx.ds(x), vargs, Bk.Term.Ref{hk}) == True{} : Bool},
    +b => +bq => +hb => +ht => +hsg =>
      sxpe.pfx(Hp.Cx.ds(x), hk, args, b, bq, hb, hsg, sxpe.ref_ns(Hp.Cx.ds(x), hk, b, hb, ht), vargs, hv),
    +b => +hb => +ht => +h1 =>
      sxpe.pfx.one(Hp.Cx.ds(x), hk, vargs,
        Equal.trans(Nat, List.length(&2, El.Arg, vargs), List.length(&2, Cg.Cg.Arg, args), 1n, sxpe.vlen(Hp.Cx.ds(x), args, vargs, hv), h1)))

# a stuck argument makes the call stuck
def sxpe.rc.lift(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +ets: List<&2, Bk.Term>, +bd: SS.Bound,
  hs: SX.sx.ArgsStuck(Hp.Cx.ds(x), ets, args, bd)
) -> SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk})):
  sxpe.info(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo,
    SX.sx.ArgsStuck(Hp.Cx.ds(x), ets, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk})),
    +b => +bq => +hb => +ht => +hsg => ast =>
      sxpe.lift.go(args, Hp.Cx.ds(x), ets, hk, List.length(&2, Cg.Cg.Arg, args), b, bq, hb, hsg, bd, Bk.Term.Ref{hk}, Bk.Term.Ref{hk}, 0n, 0n, {==},
        Inl{sxpe.ref_val(Hp.Cx.ds(x), hk, b, hb, ht)}, {==}, {==}, {==}, ast),
    +b => +hb => +ht => +h1 => ast =>
      sxpe.lift.one(args, Hp.Cx.ds(x), ets, hk, bd, sxpe.ref_val(Hp.Cx.ds(x), hk, b, hb, ht), h1, ast))(hs)

# the call's TermBound bounds each live argument
def sxpe.rc.tb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +ets: List<&2, Bk.Term>, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk}), bd)
) -> SX.sx.ArgsTB(Hp.Cx.ds(x), ets, args, bd):
  sxpe.tb.go(args, Hp.Cx.ds(x), ets, Bk.Term.Ref{hk}, bd, tb)
