# Naive: Eval's moves at a node of a case tree
# ============================================
#
# In a def's tree (tree) a move is a move of the walk, and Eval takes the whole
# walk as one step; elsewhere it is a step of Eval.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Codegen/sem_subst.bend as Ssb
import ./kit.bend as K
import ./walk.bend as W
import ./eval.bend as E
import ./ctx.bend as Cx
import ./ghost2.bend as G2

# Eval gets from t to a term that has no step and is no value
def Stk(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Bk.Term, u => K.P2({El.Eval.run(j, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, E.No(ds, u))>>

# one move: from the term t and the walk r to the term u and the walk s
def ES(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -r: W.WR, -u: Bk.Term, -s: W.WR) -> Data:
  match tree:
    case True{}:
      {r == s : W.WR}
    case False{}:
      {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}

# no move
def EN(tree: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -r: W.WR) -> Data:
  match tree:
    case True{}:
      {r == W.WR.none{} : W.WR}
    case False{}:
      Stk(ds, t)

# the argument x of the quantity q has no step to take
def Vx(tree: Bool, -ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term) -> Data:
  match tree:
    case True{}:
      {True{} == True{} : Bool}
    case False{}:
      {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})) == True{} : Bool}

def ap.step(q: Bk.Quan, +ds: List<&2, Bk.Def>, -f: Bk.Term, +x: Bk.Term, -sf: Maybe<Bk.Term>, -vf: Bool, -r: Maybe<Bk.Term>,
  ef: {sf == None{} : Maybe<Bk.Term>}, hf: {vf == True{} : Bool}, +hx: {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})) == True{} : Bool}) ->
  {El.Eval.step.app(q, f, x, sf, vf, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(Bk.Quan.Q0{}, f, x, _, vf, False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(Bk.Quan.Q0{}, f, x, None{}, _, False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, _, vf, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, _, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, E.vl.none(ds, x, hx)) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hx) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, None{}, _, r) == r : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, _, vf, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, _, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, E.vl.none(ds, x, hx)) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hx) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, None{}, _, r) == r : Maybe<Bk.Term>}
      {==}

# App q f x has no step, and is no value
def no.of(+xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +t: Bk.Term, e: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, v: {El.Eval.vals(ds, t, False{}) == False{} : Bool}) -> Stk(ds, El.Term.spine(xs, t)):
  +n = {(e, v) : E.No(ds, t)}
  (0n, El.Term.spine(xs, t), {==}, Cx.args.no(xs, ds, t, n))

def and.t(b: Bool, h: {Bool.and(b, True{}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# Lam
# ---

def lam.ok(tree: Bool, +ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>,
  hb: {El.Quan.binds(p, q, x) == True{} : Bool}, hv: Vx(tree, ds, q, x)) ->
  ES(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Lam{p, b}, e, 0n)), W.WP(Bk.Term.Lam{p, b}, e, Con{El.Arg{q, x}, ys}),
    El.Term.spine(ys, El.Term.subst(b, Con{x, e}, 0n)), W.WP(b, Con{x, e}, ys)):
  match tree:
    case True{}:
      %Equal.sym(Bool, El.Quan.binds(p, q, x), True{}, hb) : {W.WP.if(_, W.WP(b, Con{x, e}, ys)) == W.WP(b, Con{x, e}, ys) : W.WR}
      {==}
    case False{}:
      +b1 = El.Term.subst(b, e, 1n)
      +f = {Bk.Term.Lam{p, b1} : Bk.Term}
      %Ssb.ssb.inst_subst(b, x, e) : {El.Eval.step(ds, El.Term.spine(ys, Bk.Term.App{q, f, x})) == Some{El.Term.spine(ys, _)} : Maybe<Bk.Term>}
      Cx.args.step(ys, ds, Bk.Term.App{q, f, x}, El.Term.inst(b1, x),
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), Some{El.Term.inst(b1, x)},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv),
          (%Equal.sym(Bool, El.Quan.binds(p, q, x), True{}, hb) : {El.Eval.redex.if(_, El.Term.inst(b1, x)) == Some{El.Term.inst(b1, x)} : Maybe<Bk.Term>}; {==})))

def lam.no(tree: Bool, +ds: List<&2, Bk.Def>, +p: Bk.Quan, +b: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>,
  hb: {El.Quan.binds(p, q, x) == False{} : Bool}, hv: Vx(tree, ds, q, x)) ->
  EN(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Lam{p, b}, e, 0n)), W.WP(Bk.Term.Lam{p, b}, e, Con{El.Arg{q, x}, ys})):
  match tree:
    case True{}:
      %Equal.sym(Bool, El.Quan.binds(p, q, x), False{}, hb) : {W.WP.if(_, W.WP(b, Con{x, e}, ys)) == W.WR.none{} : W.WR}
      {==}
    case False{}:
      +b1 = El.Term.subst(b, e, 1n)
      +f = {Bk.Term.Lam{p, b1} : Bk.Term}
      no.of(ys, ds, Bk.Term.App{q, f, x},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv),
          (%Equal.sym(Bool, El.Quan.binds(p, q, x), False{}, hb) : {El.Eval.redex.if(_, El.Term.inst(b1, x)) == None{} : Maybe<Bk.Term>}; {==})), {==})

# Prj
# ---

def prj.ok(tree: Bool, +ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ys: List<&2, El.Arg>,
  hq: {El.Quan.live(q) == True{} : Bool}, hv: Vx(tree, ds, q, Bk.Term.Tup{r, a, b})) ->
  ES(tree, ds, El.Term.spine(Con{El.Arg{q, Bk.Term.Tup{r, a, b}}, ys}, El.Term.subst(Bk.Term.Prj{h}, e, 0n)), W.WP(Bk.Term.Prj{h}, e, Con{El.Arg{q, Bk.Term.Tup{r, a, b}}, ys}),
    El.Term.spine(Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, ys}}, El.Term.subst(h, e, 0n)), W.WP(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, ys}})):
  match tree:
    case True{}:
      +w = W.WP(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, ys}})
      %Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {W.WP.if(_, w) == w : W.WR}
      {==}
    case False{}:
      +h1 = El.Term.subst(h, e, 0n)
      +f = {Bk.Term.Prj{h1} : Bk.Term}
      +x = {Bk.Term.Tup{r, a, b} : Bk.Term}
      +u = {Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h1, a}, b} : Bk.Term}
      Cx.args.step(ys, ds, Bk.Term.App{q, f, x}, u,
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), Some{u},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv),
          (%Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {El.Eval.redex.if(_, u) == Some{u} : Maybe<Bk.Term>}; {==})))

def prj.wn(x: Bk.Term, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>, g: {Bool.and(El.Quan.live(q), G2.isT(x)) == False{} : Bool}) ->
  {W.WP(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, ys}) == W.WR.none{} : W.WR}:
  match x:
    case Bk.Term.Tup{+r, +a, +b}:
      +w = W.WP(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, ys}})
      %Equal.sym(Bool, El.Quan.live(q), False{}, and.t(El.Quan.live(q), g)) : {W.WP.if(_, w) == W.WR.none{} : W.WR}
      {==}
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

def prj.rn(x: Bk.Term, -ds: List<&2, Bk.Def>, +h: Bk.Term, +q: Bk.Quan, g: {Bool.and(El.Quan.live(q), G2.isT(x)) == False{} : Bool}) ->
  {El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == None{} : Maybe<Bk.Term>}:
  match x:
    case Bk.Term.Tup{+r, +a, +b}:
      %Equal.sym(Bool, El.Quan.live(q), False{}, and.t(El.Quan.live(q), g)) : {El.Eval.redex.if(_, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}) == None{} : Maybe<Bk.Term>}
      {==}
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

def prj.no(tree: Bool, +ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>,
  g: {Bool.and(El.Quan.live(q), G2.isT(x)) == False{} : Bool}, hv: Vx(tree, ds, q, x)) ->
  EN(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Prj{h}, e, 0n)), W.WP(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, ys})):
  match tree:
    case True{}:
      prj.wn(x, h, e, q, ys, g)
    case False{}:
      +h1 = El.Term.subst(h, e, 0n)
      +f = {Bk.Term.Prj{h1} : Bk.Term}
      no.of(ys, ds, Bk.Term.App{q, f, x},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv), prj.rn(x, ds, h1, q, g)), {==})

# Mat
# ---

def mat.hit(tree: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +ys: List<&2, El.Arg>,
  hq: {El.Quan.live(q) == True{} : Bool}, hk: {Sd.Name.is_eq(j, k) == True{} : Bool}, hv: Vx(tree, ds, q, Bk.Term.Lab{j})) ->
  ES(tree, ds, El.Term.spine(Con{El.Arg{q, Bk.Term.Lab{j}}, ys}, El.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), W.WP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys}),
    El.Term.spine(ys, El.Term.subst(h, e, 0n)), W.WP(h, e, ys)):
  match tree:
    case True{}:
      +w = W.WP(h, e, ys)
      +v = W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys})
      %Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {W.WP.if(_, W.WP.pick(Sd.Name.is_eq(j, k), w, v)) == w : W.WR}
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, hk) : {W.WP.pick(_, w, v) == w : W.WR}
      {==}
    case False{}:
      +h1 = El.Term.subst(h, e, 0n)
      +m1 = El.Term.subst(m, e, 0n)
      +f = {Bk.Term.Mat{k, h1, m1} : Bk.Term}
      +x = {Bk.Term.Lab{j} : Bk.Term}
      Cx.args.step(ys, ds, Bk.Term.App{q, f, x}, h1,
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), Some{h1},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv),
          (%Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {El.Eval.redex.if(_, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h1, Bk.Term.App{q, m1, x})) == Some{h1} : Maybe<Bk.Term>};
            (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, hk) : {Some{El.Eval.redex.pick(_, h1, Bk.Term.App{q, m1, x})} == Some{h1} : Maybe<Bk.Term>}; {==}
              : {El.Eval.redex.if(True{}, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h1, Bk.Term.App{q, m1, x})) == Some{h1} : Maybe<Bk.Term>}))))

def mat.miss(tree: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +ys: List<&2, El.Arg>,
  hq: {El.Quan.live(q) == True{} : Bool}, hk: {Sd.Name.is_eq(j, k) == False{} : Bool}, hv: Vx(tree, ds, q, Bk.Term.Lab{j})) ->
  ES(tree, ds, El.Term.spine(Con{El.Arg{q, Bk.Term.Lab{j}}, ys}, El.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), W.WP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys}),
    El.Term.spine(Con{El.Arg{q, Bk.Term.Lab{j}}, ys}, El.Term.subst(m, e, 0n)), W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys})):
  match tree:
    case True{}:
      +w = W.WP(h, e, ys)
      +v = W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys})
      %Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {W.WP.if(_, W.WP.pick(Sd.Name.is_eq(j, k), w, v)) == v : W.WR}
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hk) : {W.WP.pick(_, w, v) == v : W.WR}
      {==}
    case False{}:
      +h1 = El.Term.subst(h, e, 0n)
      +m1 = El.Term.subst(m, e, 0n)
      +f = {Bk.Term.Mat{k, h1, m1} : Bk.Term}
      +x = {Bk.Term.Lab{j} : Bk.Term}
      +u = {Bk.Term.App{q, m1, x} : Bk.Term}
      Cx.args.step(ys, ds, Bk.Term.App{q, f, x}, u,
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), Some{u},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv),
          (%Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {El.Eval.redex.if(_, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h1, u)) == Some{u} : Maybe<Bk.Term>};
            (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hk) : {Some{El.Eval.redex.pick(_, h1, u)} == Some{u} : Maybe<Bk.Term>}; {==}
              : {El.Eval.redex.if(True{}, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h1, u)) == Some{u} : Maybe<Bk.Term>}))))

def mat.wn(x: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +ys: List<&2, El.Arg>, g: {Bool.and(El.Quan.live(q), G2.isL(x)) == False{} : Bool}) ->
  {W.WP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, x}, ys}) == W.WR.none{} : W.WR}:
  match x:
    case Bk.Term.Lab{+j}:
      +w = W.WP.pick(Sd.Name.is_eq(j, k), W.WP(h, e, ys), W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, ys}))
      %Equal.sym(Bool, El.Quan.live(q), False{}, and.t(El.Quan.live(q), g)) : {W.WP.if(_, w) == W.WR.none{} : W.WR}
      {==}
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

def mat.rn(x: Bk.Term, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, g: {Bool.and(El.Quan.live(q), G2.isL(x)) == False{} : Bool}) ->
  {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == None{} : Maybe<Bk.Term>}:
  match x:
    case Bk.Term.Lab{+j}:
      %Equal.sym(Bool, El.Quan.live(q), False{}, and.t(El.Quan.live(q), g)) : {El.Eval.redex.if(_, El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})) == None{} : Maybe<Bk.Term>}
      {==}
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

def mat.no(tree: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>,
  g: {Bool.and(El.Quan.live(q), G2.isL(x)) == False{} : Bool}, hv: Vx(tree, ds, q, x)) ->
  EN(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), W.WP(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, x}, ys})):
  match tree:
    case True{}:
      mat.wn(x, k, h, m, e, q, ys, g)
    case False{}:
      +h1 = El.Term.subst(h, e, 0n)
      +m1 = El.Term.subst(m, e, 0n)
      +f = {Bk.Term.Mat{k, h1, m1} : Bk.Term}
      no.of(ys, ds, Bk.Term.App{q, f, x},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv), mat.rn(x, ds, k, h1, m1, q, g)), {==})

# Efq
# ---

def efq.rn(x: Bk.Term, -ds: List<&2, Bk.Def>, -q: Bk.Quan) -> {El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == None{} : Maybe<Bk.Term>}:
  match x:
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

def efq.no(tree: Bool, +ds: List<&2, Bk.Def>, -e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +ys: List<&2, El.Arg>, hv: Vx(tree, ds, q, x)) ->
  EN(tree, ds, El.Term.spine(Con{El.Arg{q, x}, ys}, El.Term.subst(Bk.Term.Efq{}, e, 0n)), W.WP(Bk.Term.Efq{}, e, Con{El.Arg{q, x}, ys})):
  match tree:
    case True{}:
      {==}
    case False{}:
      +f = {Bk.Term.Efq{} : Bk.Term}
      no.of(ys, ds, Bk.Term.App{q, f, x},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
          ap.step(q, ds, f, x, None{}, True{}, El.Eval.redex(ds, q, f, x), {==}, {==}, hv), efq.rn(x, ds, q)), {==})
