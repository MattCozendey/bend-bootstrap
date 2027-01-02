import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../live.bend as Lv
import ./run_live_alive.bend as Al
import ../../Shared/proofs/split.bend as By

# The steps of Eval as derivations
# ================================
#
# Eval.walk and Eval.step (src/Eval/impl.bend) work out what each case may need before they pick
# one. Here a walk that ends at a leaf, and a step, are derivations: a rule for each way that they
# go, as in bend/bend2/bendtt.lean (Walk, Eval), so that a proof on them has the cases that exist.

# Walks
# -----

# the case tree t, with e bound, goes on the arguments xs to the leaf u
type Walk<-t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term> is Data:
  Walk.lam{
    p: Bk.Quan,
    f: Bk.Term,
    q: Bk.Quan,
    x: Bk.Term,
    rest: List<&2, Ev.Arg>,
    hb: {Ev.Quan.binds(p, q, x) == True{} : Bool},
    w: Walk<f, Con{x, e}, rest, u>,
    et: {t == Bk.Term.Lam{p, f} : Bk.Term},
    ex: {xs == Con{Ev.Arg{q, x}, rest} : List<&2, Ev.Arg>}
  }
  Walk.prj{
    h: Bk.Term,
    q: Bk.Quan,
    r: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    rest: List<&2, Ev.Arg>,
    hq: {Ev.Quan.live(q) == True{} : Bool},
    w: Walk<h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u>,
    et: {t == Bk.Term.Prj{h} : Bk.Term},
    ex: {xs == Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest} : List<&2, Ev.Arg>}
  }
  Walk.hit{
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    q: Bk.Quan,
    rest: List<&2, Ev.Arg>,
    hq: {Ev.Quan.live(q) == True{} : Bool},
    w: Walk<h, e, rest, u>,
    et: {t == Bk.Term.Mat{k, h, m} : Bk.Term},
    ex: {xs == Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest} : List<&2, Ev.Arg>}
  }
  Walk.miss{
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    q: Bk.Quan,
    j: List<&2, Word(8n)>,
    rest: List<&2, Ev.Arg>,
    hj: {Sd.Name.is_eq(j, k) == False{} : Bool},
    hq: {Ev.Quan.live(q) == True{} : Bool},
    w: Walk<m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>,
    et: {t == Bk.Term.Mat{k, h, m} : Bk.Term},
    ex: {xs == Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, Ev.Arg>}
  }
  Walk.app{
    q: Bk.Quan,
    f: Bk.Term,
    v: Nat,
    hn: {Ev.Term.takes(Ev.Term.head(f)) == True{} : Bool},
    w: Walk<f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, u>,
    et: {t == Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
  }
  Walk.done{
    hn: {Lv.Term.node(t) == False{} : Bool},
    eu: {u == Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)) : Bk.Term}
  }

def Leafless(m: Maybe<Maybe<Bk.Term>>) -> Type:
  match m:
    case Some{Some{_}}:
      Empty
    case _:
      Unit

# no walk, or one that needs more arguments, is not a walk to a leaf
def no_walk(-G: Type, -u: Bk.Term, h: {None{} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> G:
  Empty.absurd(G, (%h : Leafless(_); Unit{}))

def waits(-G: Type, -u: Bk.Term, h: {Some{None{}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> G:
  Empty.absurd(G, (%h : Leafless(_); Unit{}))

def leaf_of(m: Maybe<Maybe<Bk.Term>>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{Some{u}}:
      u
    case _:
      d

def leaf_inj(-a: Bk.Term, -b: Bk.Term, h: {Some{Some{a}} == Some{Some{b}} : Maybe<Maybe<Bk.Term>>}) -> {b == a : Bk.Term}:
  %h : {leaf_of(_, a) == a : Bk.Term}
  {==}

def walk_rel.if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {Ev.Eval.walk.if(b, r) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> {b == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      no_walk({b == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)

# a walk that Eval.walk takes to a leaf is a derivation
def walk_rel(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +u: Bk.Term, h: {Ev.Eval.walk(t, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Walk<t, e, xs, u>:
  match t xs:
    case Bk.Term.Lam{+p, +f} Con{Ev.Arg{+q, +x}, +rest}:
      {\{Tuple: hb => w2 => Walk.lam{p, f, q, x, rest, hb, walk_rel(f, Con{x, e}, rest, u, w2), {==}, {==}}; \{}} : @g2: {Ev.Quan.binds(p, q, x) == True{} : Bool} & {Ev.Eval.walk(f, Con{x, e}, rest) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<Bk.Term.Lam{p, f}, e, Con{Ev.Arg{q, x}, rest}, u>}(walk_rel.if(Ev.Quan.binds(p, q, x), Ev.Eval.walk(f, Con{x, e}, rest), u, h))
    case Bk.Term.Lam{+p, +f} Nil{}:
      waits(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Efq{} Nil{}:
      waits(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Efq{} Con{+y, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Nil{}:
      waits(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Nil{}:
      waits(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      {\{Tuple: hq => w3 => Walk.prj{f, q, r, a, b, rest, hq, walk_rel(f, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w3), {==}, {==}}; \{}} : @g3: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk(f, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, u>}(walk_rel.if(Ev.Quan.live(q), Ev.Eval.walk(f, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), u, h))
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Lab{+j}}, +rest}:
      {\{Tuple: +hq2 => w4 => By.bool.of(Sd.Name.is_eq(j, k), b3 => @w22: {Ev.Eval.walk.pick(b3, Ev.Eval.walk(f, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>, eb2 => w22 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, eb2)) : Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{_}}, rest}, u>; Walk.hit{k, f, m, q, rest, hq2, walk_rel(f, e, rest, u, w22), {==}, {==}}), eb2 => w22 => Walk.miss{k, f, m, q, j, rest, eb2, hq2, walk_rel(m, e, xs, u, w22), {==}, {==}})(w4); \{}} : @g4: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(f, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>}(walk_rel.if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(f, e, rest), Ev.Eval.walk(m, e, xs)), u, h))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      By.bool.of(Ev.Term.takes(Ev.Term.head(f)), b2 => @w: {Ev.Eval.walk.app(b2, Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}), Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n))) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys, u>, eb => w => Walk.app{q, f, v, eb, walk_rel(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}, u, w), {==}}, eb => w => Walk.done{eb, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), u, w)})(h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Lab{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Tup{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<t, e, xs, u>, u, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Var{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Ref{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Ann{+z0, +z1} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Typ{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Min{+z0, +z1} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Enu{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Lab{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Rfl{} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), u, h)}

# Steps
# -----

# one step of Eval in the book ds (Lean: Eval)
type Step<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Step.ann{
    x: Bk.Term,
    T: Bk.Term,
    et: {t == Bk.Term.Ann{x, T} : Bk.Term},
    eu: {u == x : Bk.Term}
  }
  Step.app_f{
    q: Bk.Quan,
    f: Bk.Term,
    g: Bk.Term,
    x: Bk.Term,
    s: Step<ds, f, g>,
    et: {t == Bk.Term.App{q, f, x} : Bk.Term},
    eu: {u == Bk.Term.App{q, g, x} : Bk.Term}
  }
  Step.app_x{
    q: Bk.Quan,
    f: Bk.Term,
    x: Bk.Term,
    y: Bk.Term,
    vf: {Ev.Eval.vals(ds, f, False{}) == True{} : Bool},
    hq: {Ev.Quan.live(q) == True{} : Bool},
    s: Step<ds, x, y>,
    et: {t == Bk.Term.App{q, f, x} : Bk.Term},
    eu: {u == Bk.Term.App{q, f, y} : Bk.Term}
  }
  Step.beta{
    p: Bk.Quan,
    f: Bk.Term,
    q: Bk.Quan,
    x: Bk.Term,
    vx: {Al.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool},
    hb: {Ev.Quan.binds(p, q, x) == True{} : Bool},
    et: {t == Bk.Term.App{q, Bk.Term.Lam{p, f}, x} : Bk.Term},
    eu: {u == Ev.Term.inst(f, x) : Bk.Term}
  }
  Step.split{
    h: Bk.Term,
    q: Bk.Quan,
    r: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    vx: {Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}) == True{} : Bool},
    hq: {Ev.Quan.live(q) == True{} : Bool},
    et: {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term},
    eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b} : Bk.Term}
  }
  Step.hit{
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    q: Bk.Quan,
    hq: {Ev.Quan.live(q) == True{} : Bool},
    et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term},
    eu: {u == h : Bk.Term}
  }
  Step.miss{
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    q: Bk.Quan,
    j: List<&2, Word(8n)>,
    hj: {Sd.Name.is_eq(j, k) == False{} : Bool},
    hq: {Ev.Quan.live(q) == True{} : Bool},
    et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term},
    eu: {u == Bk.Term.App{q, m, Bk.Term.Lab{j}} : Bk.Term}
  }
  Step.call{
    k: List<&2, Word(8n)>,
    n: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term},
    hd: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
    va: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool},
    w: Walk<v, Nil{}, Ev.Term.args(t, Nil{}), u>
  }
  Step.let_v{
    q: Bk.Quan,
    v: Bk.Term,
    w: Bk.Term,
    f: Bk.Term,
    hq: {Ev.Quan.live(q) == True{} : Bool},
    s: Step<ds, v, w>,
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term},
    eu: {u == Bk.Term.Let{q, w, f} : Bk.Term}
  }
  Step.unlet{
    q: Bk.Quan,
    v: Bk.Term,
    f: Bk.Term,
    vv: {Al.Quan.when(q, Ev.Eval.vals(ds, v, False{})) == True{} : Bool},
    hf: {Ev.Quan.fits(q, v) == True{} : Bool},
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term},
    eu: {u == Ev.Term.inst(f, v) : Bk.Term}
  }
  Step.tup_a{
    q: Bk.Quan,
    a: Bk.Term,
    c: Bk.Term,
    b: Bk.Term,
    hq: {Ev.Quan.live(q) == True{} : Bool},
    s: Step<ds, a, c>,
    et: {t == Bk.Term.Tup{q, a, b} : Bk.Term},
    eu: {u == Bk.Term.Tup{q, c, b} : Bk.Term}
  }
  Step.tup_b{
    q: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    c: Bk.Term,
    va: {Al.Quan.when(q, Ev.Eval.vals(ds, a, False{})) == True{} : Bool},
    s: Step<ds, b, c>,
    et: {t == Bk.Term.Tup{q, a, b} : Bk.Term},
    eu: {u == Bk.Term.Tup{q, a, c} : Bk.Term}
  }
  Step.rwt{
    e: Bk.Term,
    c: Bk.Term,
    P: Bk.Term,
    f: Bk.Term,
    s: Step<ds, e, c>,
    et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term},
    eu: {u == Bk.Term.Rwt{c, P, f} : Bk.Term}
  }
  Step.cast{
    P: Bk.Term,
    f: Bk.Term,
    et: {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term},
    eu: {u == f : Bk.Term}
  }
  Step.min_a{
    a: Bk.Term,
    c: Bk.Term,
    b: Bk.Term,
    s: Step<ds, a, c>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eu: {u == Bk.Term.Min{c, b} : Bk.Term}
  }
  Step.min_b{
    a: Bk.Term,
    b: Bk.Term,
    c: Bk.Term,
    va: {Ev.Eval.vals(ds, a, False{}) == True{} : Bool},
    s: Step<ds, b, c>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eu: {u == Bk.Term.Min{a, c} : Bk.Term}
  }
  Step.meet{
    i: List<&2, Word(8n)>,
    j: List<&2, Word(8n)>,
    p: Bk.Quan,
    q: Bk.Quan,
    hi: {Ev.Quan.read(i) == Some{p} : Maybe<Bk.Quan>},
    hj: {Ev.Quan.read(j) == Some{q} : Maybe<Bk.Quan>},
    et: {t == Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}} : Bk.Term},
    eu: {u == Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))} : Bk.Term}
  }

def Stepped(m: Maybe<Bk.Term>) -> Type:
  match m:
    case Some{_}:
      Empty
    case None{}:
      Unit

def no_step(-G: Type, -u: Bk.Term, h: {None{} == Some{u} : Maybe<Bk.Term>}) -> G:
  Empty.absurd(G, (%h : Stepped(_); Unit{}))

def step_inj(-a: Bk.Term, -b: Bk.Term, h: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {b == a : Bk.Term}:
  %h : {{\{Some: u => u; \{None: a; \{}}} : @m2: Maybe<Bk.Term> -> Bk.Term}(_) == a : Bk.Term}
  {==}

def redex_if(b: Bool, -a: Bk.Term, -u: Bk.Term, h: {Ev.Eval.redex.if(b, a) == Some{u} : Maybe<Bk.Term>}) -> {b == True{} : Bool} & {u == a : Bk.Term}:
  match b:
    case True{}:
      ({==}, step_inj(a, u, h))
    case False{}:
      no_step({b == True{} : Bool} & {u == a : Bk.Term}, u, h)

def call_if(ok: Bool, r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {Ev.Eval.call.if(ok, r) == Some{u} : Maybe<Bk.Term>}) -> {ok == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  match ok r:
    case True{} Some{Some{+a}}:
      ({==}, (%step_inj(a, u, h) : {Some{Some{_}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}; {==}))
    case True{} Some{None{}}:
      no_step({ok == ok : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case True{} None{}:
      no_step({ok == ok : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} Some{Some{+a}}:
      no_step({ok == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} Some{None{}}:
      no_step({ok == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} None{}:
      no_step({ok == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)

def step_rel.def(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, -t: Bk.Term, +xs: List<&2, Ev.Arg>, +u: Bk.Term, +k: List<&2, Word(8n)>, em: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}, et: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, ex: {xs == Ev.Term.args(t, Nil{}) : List<&2, Ev.Arg>}, va: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, h: {Ev.Eval.callWalk.def(m, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Step<ds, t, u>:
  match m:
    case Some{Bk.Def{+n, +T, +v, +o}}:
      Step.call{k, n, T, v, o, et, em, va, (%ex : Walk<v, Nil{}, _, u>; walk_rel(v, Nil{}, xs, u, h))}
    case None{}:
      no_walk(Step<ds, t, u>, u, h)

def step_rel.call(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, h: {Ev.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, t, u>:
  {\{Tuple: va => w => {\{Bk.Term.Ref: +k => et2 => h2 => step_rel.def(Ev.Book.get(ds, k), ds, t, Ev.Term.args(t, Nil{}), u, k, {==}, et2, {==}, va, h2); \{Bk.Term.Var: _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Ann: _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Let: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Typ: _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Min: _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.All: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Lam: _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.App: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Sig: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Tup: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Prj: _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Enu: _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Lab: _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Mat: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Efq: et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Eql: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Rfl: et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{Bk.Term.Rwt: _ => _ => _ => et2 => h2 => no_walk(Step<ds, t, u>, u, h2); \{}}}}}}}}}}}}}}}}}}}} : @+hd2: Bk.Term -> @et2: {Ev.Term.head(t) == hd2 : Bk.Term} -> @h2: {Ev.Eval.callWalk.head(ds, hd2, Ev.Term.args(t, Nil{})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Step<ds, t, u>}(Ev.Term.head(t), {==}, w); \{}} : @g2: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool} & {Ev.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Step<ds, t, u>}(call_if(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t), u, h))

def when.on(q: Bk.Quan, -b: Bool, hq: {Ev.Quan.live(q) == True{} : Bool}, h: {Al.Quan.when(q, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def when.in(q: Bk.Quan, -b: Bool, h: {b == True{} : Bool}) -> {Al.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def when.dead(q: Bk.Quan, -b: Bool, h: {Ev.Quan.live(q) == False{} : Bool}) -> {Al.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.ft({b == True{} : Bool}, h)
    case Bk.Quan.Q2{}:
      K.ft({b == True{} : Bool}, h)

def step_rel.redex(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term, vx: {Al.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, h: {Ev.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.App{q, f, x}, u>:
  match f x:
    case Bk.Term.Lam{+p, +b} +y:
      {\{Tuple: hb => eu => Step.beta{p, b, q, y, vx, hb, {==}, eu}; \{}} : @g2: {Ev.Quan.binds(p, q, y) == True{} : Bool} & {u == Ev.Term.inst(b, y) : Bk.Term} -> Step<ds, Bk.Term.App{q, Bk.Term.Lam{p, b}, y}, u>}(redex_if(Ev.Quan.binds(p, q, y), Ev.Term.inst(b, y), u, h))
    case Bk.Term.Prj{+z0} Bk.Term.Var{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Ref{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Ann{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Let{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Typ{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Min{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.All{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Lam{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.App{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Sig{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Tup{+y0, +y1, +y2}:
      {\{Tuple: +hq => eu2 => Step.split{z0, q, y0, y1, y2, when.on(q, Ev.Eval.vals(ds, Bk.Term.Tup{y0, y1, y2}, False{}), hq, vx), hq, {==}, eu2}; \{}} : @g3: {Ev.Quan.live(q) == True{} : Bool} & {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(y0, q), z0, y1}, y2} : Bk.Term} -> Step<ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Tup{y0, y1, y2}}, u>}(redex_if(Ev.Quan.live(q), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(y0, q), z0, y1}, y2}, u, h))
    case Bk.Term.Prj{+z0} Bk.Term.Prj{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Enu{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Lab{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Mat{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Efq{}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Eql{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Rfl{}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Rwt{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Var{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Ref{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Ann{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Let{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Typ{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Min{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.All{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Lam{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.App{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Sig{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Tup{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Prj{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Enu{+y0}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Lab{+y0}:
      {\{Tuple: +hq2 => eu3 => By.bool.of(Sd.Name.is_eq(y0, z0), b2 => @eu22: {u == Ev.Eval.redex.pick(b2, z1, Bk.Term.App{q, z2, Bk.Term.Lab{y0}}) : Bk.Term} -> Step<ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lab{y0}}, u>, eb => eu22 => (%Equal.sym(List<&2, Word(8n)>, y0, z0, Np.name.eq(y0, z0, eb)) : Step<ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lab{_}}, u>; Step.hit{z0, z1, z2, q, hq2, {==}, eu22}), eb => eu22 => Step.miss{z0, z1, z2, q, y0, eb, hq2, {==}, eu22})(eu3); \{}} : @g4: {Ev.Quan.live(q) == True{} : Bool} & {u == Ev.Eval.redex.pick(Sd.Name.is_eq(y0, z0), z1, Bk.Term.App{q, z2, Bk.Term.Lab{y0}}) : Bk.Term} -> Step<ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lab{y0}}, u>}(redex_if(Ev.Quan.live(q), Ev.Eval.redex.pick(Sd.Name.is_eq(y0, z0), z1, Bk.Term.App{q, z2, x}), u, h))
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Mat{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Efq{}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Eql{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Rfl{}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Rwt{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, f, x}, u, h)
    case Bk.Term.Var{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Ref{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Ann{+z0, +z1} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Let{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Typ{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Min{+z0, +z1} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.All{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.App{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Enu{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Lab{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Efq{} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Rfl{} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, f, y}, u, h)

def step_rel.unlet(b: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, vv: {Al.Quan.when(q, Ev.Eval.vals(ds, v, False{})) == True{} : Bool}, eb: {Ev.Quan.fits(q, v) == b : Bool}, h: {Ev.Eval.step.unlet(b, f, v) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.Let{q, v, f}, u>:
  match b:
    case True{}:
      Step.unlet{q, v, f, vv, eb, {==}, step_inj(Ev.Term.inst(f, v), u, h)}
    case False{}:
      no_step(Step<ds, Bk.Term.Let{q, v, f}, u>, u, h)

def step_rel.tup_b(m: Maybe<Bk.Term>, -ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, va: {Al.Quan.when(q, Ev.Eval.vals(ds, a, False{})) == True{} : Bool}, em: {Ev.Eval.step(ds, b) == m : Maybe<Bk.Term>}, h: {Ev.Eval.step.tup_b(q, a, m) == Some{u} : Maybe<Bk.Term>}, rb: @y: Bk.Term -> @z: {Ev.Eval.step(ds, b) == Some{y} : Maybe<Bk.Term>} -> Step<ds, b, y>) -> Step<ds, Bk.Term.Tup{q, a, b}, u>:
  match m:
    case Some{+c}:
      Step.tup_b{q, a, b, c, va, rb(c, em), {==}, step_inj(Bk.Term.Tup{q, a, c}, u, h)}
    case None{}:
      no_step(Step<ds, Bk.Term.Tup{q, a, b}, u>, u, h)

def step_rel.rwt(m: Maybe<Bk.Term>, ve: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, em: {Ev.Eval.step(ds, e) == m : Maybe<Bk.Term>}, h: {Ev.Eval.step.rwt(e, P, f, m, ve) == Some{u} : Maybe<Bk.Term>}, re: @y: Bk.Term -> @z: {Ev.Eval.step(ds, e) == Some{y} : Maybe<Bk.Term>} -> Step<ds, e, y>) -> Step<ds, Bk.Term.Rwt{e, P, f}, u>:
  match m ve:
    case Some{+c} _:
      Step.rwt{e, c, P, f, re(c, em), {==}, step_inj(Bk.Term.Rwt{c, P, f}, u, h)}
    case None{} True{}:
      match e:
        case Bk.Term.Var{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Ref{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Ann{+z0, +z1}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Let{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Typ{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Min{+z0, +z1}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.All{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Lam{+z0, +z1}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.App{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Prj{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Enu{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Lab{+z0}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Mat{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Efq{}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
        case Bk.Term.Rfl{}:
          Step.cast{P, f, {==}, step_inj(f, u, h)}
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)
    case None{} False{}:
      no_step(Step<ds, Bk.Term.Rwt{e, P, f}, u>, u, h)

def step_rel.meet_of(m: Maybe<Bk.Quan>, n: Maybe<Bk.Quan>, -ds: List<&2, Bk.Def>, -u: Bk.Term, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, em: {Ev.Quan.read(i) == m : Maybe<Bk.Quan>}, en: {Ev.Quan.read(j) == n : Maybe<Bk.Quan>}, h: {Ev.Eval.meet.of(m, n) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, u>:
  match m n:
    case Some{+p} Some{+q}:
      Step.meet{i, j, p, q, em, en, {==}, step_inj(Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, u, h)}
    case Some{_} None{}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, u>, u, h)
    case None{} _:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, u>, u, h)

def step_rel.meet(+a: Bk.Term, +b: Bk.Term, -ds: List<&2, Bk.Def>, -u: Bk.Term, h: {Ev.Eval.meet(a, b) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.Min{a, b}, u>:
  match a b:
    case Bk.Term.Lab{+i} Bk.Term.Lab{+j}:
      step_rel.meet_of(Ev.Quan.read(i), Ev.Quan.read(j), ds, u, i, j, {==}, {==}, h)
    case Bk.Term.Lab{+i} Bk.Term.Var{+z0}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Ref{+z0}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Ann{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Let{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Typ{+z0}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Min{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.All{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Lam{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.App{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Sig{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Tup{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Prj{+z0}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Enu{+z0}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Mat{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Efq{}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Eql{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Rfl{}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Rwt{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Var{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Ref{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Ann{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Let{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Typ{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Min{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Lam{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.App{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Prj{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Enu{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Efq{} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Rfl{} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)

# a step of Eval.step is a derivation
def step_rel(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, h: {Ev.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, t, u>:
  match t:
    case Bk.Term.Ann{+x, +T}:
      Step.ann{x, T, {==}, step_inj(x, u, h)}
    case Bk.Term.Ref{+k}:
      step_rel.call(ds, t, u, h)
    case Bk.Term.App{+q, +f, +x}:
      {\{Some: +g => _ => em3 => ev3 => h4 => Step.app_f{q, f, g, x, step_rel(ds, f, g, em3), {==}, step_inj(Bk.Term.App{q, g, x}, u, h4)}; \{None: \{False: em3 => ev3 => h4 => no_step(Step<ds, Bk.Term.App{q, f, x}, u>, u, h4); \{True: em3 => ev3 => h4 => By.bool.of(Ev.Quan.live(q), b2 => @h2: {Ev.Eval.step.app(q, f, x, None{}, True{}, b2, Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.App{q, f, x}, u>, eb => h2 => {\{Some: +y2 => _ => em2 => ev2 => h3 => Step.app_x{q, f, x, y2, ev3, eb, step_rel(ds, x, y2, em2), {==}, step_inj(Bk.Term.App{q, f, y2}, u, h3)}; \{None: \{True: em2 => ev2 => h3 => step_rel.redex(ds, q, f, x, u, when.in(q, Ev.Eval.vals(ds, x, False{}), ev2), h3); \{False: em2 => ev2 => h3 => no_step(Step<ds, Bk.Term.App{q, f, x}, u>, u, h3); \{}}}; \{}}} : @m2: Maybe<Bk.Term> -> @vx2: Bool -> @em2: {Ev.Eval.step(ds, x) == m2 : Maybe<Bk.Term>} -> @ev2: {Ev.Eval.vals(ds, x, False{}) == vx2 : Bool} -> @h3: {Ev.Eval.step.app(q, f, x, None{}, True{}, True{}, m2, vx2, Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.App{q, f, x}, u>}(Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), {==}, {==}, h2), eb => h2 => step_rel.redex(ds, q, f, x, u, when.dead(q, Ev.Eval.vals(ds, x, False{}), eb), h2))(h4); \{}}}; \{}}} : @m3: Maybe<Bk.Term> -> @vf2: Bool -> @em3: {Ev.Eval.step(ds, f) == m3 : Maybe<Bk.Term>} -> @ev3: {Ev.Eval.vals(ds, f, False{}) == vf2 : Bool} -> @h4: {Ev.Eval.step.app(q, f, x, m3, vf2, Ev.Quan.live(q), Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.App{q, f, x}, u>}(Ev.Eval.step(ds, f), Ev.Eval.vals(ds, f, False{}), {==}, {==}, h)
    case Bk.Term.Let{+q, +v, +f}:
      {\{False: _ => _ => eb2 => em4 => ev4 => h5 => step_rel.unlet(Ev.Quan.fits(q, v), ds, u, q, v, f, when.dead(q, Ev.Eval.vals(ds, v, False{}), eb2), {==}, h5); \{True: \{Some: +w => _ => eb2 => em4 => ev4 => h5 => Step.let_v{q, v, w, f, eb2, step_rel(ds, v, w, em4), {==}, step_inj(Bk.Term.Let{q, w, f}, u, h5)}; \{None: \{True: eb2 => em4 => ev4 => h5 => step_rel.unlet(Ev.Quan.fits(q, v), ds, u, q, v, f, when.in(q, Ev.Eval.vals(ds, v, False{}), ev4), {==}, h5); \{False: eb2 => em4 => ev4 => h5 => no_step(Step<ds, Bk.Term.Let{q, v, f}, u>, u, h5); \{}}}; \{}}}; \{}}} : @b3: Bool -> @m4: Maybe<Bk.Term> -> @vv2: Bool -> @eb2: {Ev.Quan.live(q) == b3 : Bool} -> @em4: {Ev.Eval.step(ds, v) == m4 : Maybe<Bk.Term>} -> @ev4: {Ev.Eval.vals(ds, v, False{}) == vv2 : Bool} -> @h5: {Ev.Eval.step.let(q, v, f, b3, m4, vv2, Ev.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.Let{q, v, f}, u>}(Ev.Quan.live(q), Ev.Eval.step(ds, v), Ev.Eval.vals(ds, v, False{}), {==}, {==}, {==}, h)
    case Bk.Term.Tup{+q, +a, +b}:
      {\{False: _ => _ => eb3 => em5 => ev5 => h6 => step_rel.tup_b(Ev.Eval.step(ds, b), ds, u, q, a, b, when.dead(q, Ev.Eval.vals(ds, a, False{}), eb3), {==}, h6, y => z => step_rel(ds, b, y, z)); \{True: \{Some: +c => _ => eb3 => em5 => ev5 => h6 => Step.tup_a{q, a, c, b, eb3, step_rel(ds, a, c, em5), {==}, step_inj(Bk.Term.Tup{q, c, b}, u, h6)}; \{None: \{True: eb3 => em5 => ev5 => h6 => step_rel.tup_b(Ev.Eval.step(ds, b), ds, u, q, a, b, when.in(q, Ev.Eval.vals(ds, a, False{}), ev5), {==}, h6, y => z => step_rel(ds, b, y, z)); \{False: eb3 => em5 => ev5 => h6 => no_step(Step<ds, Bk.Term.Tup{q, a, b}, u>, u, h6); \{}}}; \{}}}; \{}}} : @l2: Bool -> @m5: Maybe<Bk.Term> -> @va2: Bool -> @eb3: {Ev.Quan.live(q) == l2 : Bool} -> @em5: {Ev.Eval.step(ds, a) == m5 : Maybe<Bk.Term>} -> @ev5: {Ev.Eval.vals(ds, a, False{}) == va2 : Bool} -> @h6: {Ev.Eval.step.tup(q, a, b, l2, m5, va2, Ev.Eval.step(ds, b)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.Tup{q, a, b}, u>}(Ev.Quan.live(q), Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), {==}, {==}, {==}, h)
    case Bk.Term.Rwt{+e, +P, +f}:
      step_rel.rwt(Ev.Eval.step(ds, e), Ev.Eval.vals(ds, e, False{}), ds, u, e, P, f, {==}, h, y => z => step_rel(ds, e, y, z))
    case Bk.Term.Min{+a, +b}:
      {\{Some: +c2 => _ => _ => _ => em6 => ev6 => en2 => h7 => Step.min_a{a, c2, b, step_rel(ds, a, c2, em6), {==}, step_inj(Bk.Term.Min{c2, b}, u, h7)}; \{None: \{False: _ => _ => em6 => ev6 => en2 => h7 => no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h7); \{True: \{Some: +c2 => _ => em6 => ev6 => en2 => h7 => Step.min_b{a, b, c2, ev6, step_rel(ds, b, c2, en2), {==}, step_inj(Bk.Term.Min{a, c2}, u, h7)}; \{None: \{True: em6 => ev6 => en2 => h7 => step_rel.meet(a, b, ds, u, h7); \{False: em6 => ev6 => en2 => h7 => no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h7); \{}}}; \{}}}; \{}}}; \{}}} : @m6: Maybe<Bk.Term> -> @va3: Bool -> @n2: Maybe<Bk.Term> -> @vb2: Bool -> @em6: {Ev.Eval.step(ds, a) == m6 : Maybe<Bk.Term>} -> @ev6: {Ev.Eval.vals(ds, a, False{}) == va3 : Bool} -> @en2: {Ev.Eval.step(ds, b) == n2 : Maybe<Bk.Term>} -> @h7: {Ev.Eval.step.min(a, b, m6, va3, n2, vb2, Ev.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>} -> Step<ds, Bk.Term.Min{a, b}, u>}(Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), Ev.Eval.step(ds, b), Ev.Eval.vals(ds, b, False{}), {==}, {==}, {==}, h)
    case Bk.Term.Var{+z0}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Typ{+z0}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Prj{+z0}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Enu{+z0}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Lab{+z0}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Efq{}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_step(Step<ds, t, u>, u, h)
    case Bk.Term.Rfl{}:
      no_step(Step<ds, t, u>, u, h)
