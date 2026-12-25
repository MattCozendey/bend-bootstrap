import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../live.bend as Lv
import ./run_live_alive.bend as Al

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
      no_walk({False{} == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)

def walk_rel.lam(-f: Bk.Term, -e: List<&2, Bk.Term>, -rest: List<&2, Ev.Arg>, -u: Bk.Term, +p: Bk.Quan, +f2: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +rest2: List<&2, Ev.Arg>, g: {Ev.Quan.binds(p, q, x) == True{} : Bool} & {Ev.Eval.walk(f2, Con{x, e}, rest2) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, rec: @z: {Ev.Eval.walk(f2, Con{x, e}, rest2) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<f2, Con{x, e}, rest2, u>) -> Walk<Bk.Term.Lam{p, f2}, e, Con{Ev.Arg{q, x}, rest2}, u>:
  (hb, w) = g
  Walk.lam{p, f2, q, x, rest2, hb, rec(w), {==}, {==}}

def walk_rel.prj(-e: List<&2, Bk.Term>, -u: Bk.Term, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, Ev.Arg>, g: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, rec: @z: {Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u>) -> Walk<Bk.Term.Prj{h}, e, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, u>:
  (hq, w) = g
  Walk.prj{h, q, r, a, b, rest, hq, rec(w), {==}, {==}}

def walk_rel.pick(b: Bool, -e: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, hq: {Ev.Quan.live(q) == True{} : Bool}, w: {Ev.Eval.walk.pick(b, Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, rh: @z: {Ev.Eval.walk(h, e, rest) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<h, e, rest, u>, rm: @z: {Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>) -> Walk<Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, eb)) : Walk<Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{_}}, rest}, u>
      Walk.hit{k, h, m, q, rest, hq, rh(w), {==}, {==}}
    case False{}:
      Walk.miss{k, h, m, q, j, rest, eb, hq, rm(w), {==}, {==}}

def walk_rel.mat(-e: List<&2, Bk.Term>, -u: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, +rest: List<&2, Ev.Arg>, g: {Ev.Quan.live(q) == True{} : Bool} & {Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, rh: @z: {Ev.Eval.walk(h, e, rest) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<h, e, rest, u>, rm: @z: {Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>) -> Walk<Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u>:
  (hq, w) = g
  walk_rel.pick(Sd.Name.is_eq(j, k), e, u, k, h, m, q, j, rest, {==}, hq, w, rh, rm)

def walk_rel.app(b: Bool, -e: List<&2, Bk.Term>, -u: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +xs: List<&2, Ev.Arg>, eb: {Ev.Term.takes(Ev.Term.head(f)) == b : Bool}, w: {Ev.Eval.walk.app(b, Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n))) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, rec: @z: {Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> Walk<f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, u>) -> Walk<Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs, u>:
  match b:
    case True{}:
      Walk.app{q, f, v, eb, rec(w), {==}}
    case False{}:
      Walk.done{eb, leaf_inj(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), u, w)}

# a walk that Eval.walk takes to a leaf is a derivation
def walk_rel(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +u: Bk.Term, h: {Ev.Eval.walk(t, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Walk<t, e, xs, u>:
  match t xs:
    case Bk.Term.Lam{+p, +f} Con{Ev.Arg{+q, +x}, +rest}:
      walk_rel.lam(f, e, rest, u, p, f, q, x, rest, walk_rel.if(Ev.Quan.binds(p, q, x), Ev.Eval.walk(f, Con{x, e}, rest), u, h), g => walk_rel(f, Con{x, e}, rest, u, g))
    case Bk.Term.Lam{+p, +f} Nil{}:
      waits(Walk<Bk.Term.Lam{p, f}, e, Nil{}, u>, u, h)
    case Bk.Term.Efq{} Nil{}:
      waits(Walk<Bk.Term.Efq{}, e, Nil{}, u>, u, h)
    case Bk.Term.Efq{} Con{+y, +rest}:
      no_walk(Walk<Bk.Term.Efq{}, e, Con{y, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Nil{}:
      waits(Walk<Bk.Term.Prj{f}, e, Nil{}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Nil{}:
      waits(Walk<Bk.Term.Mat{k, f, m}, e, Nil{}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      walk_rel.prj(e, u, f, q, r, a, b, rest, walk_rel.if(Ev.Quan.live(q), Ev.Eval.walk(f, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), u, h), g => walk_rel(f, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, g))
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Lab{+j}}, +rest}:
      walk_rel.mat(e, u, k, f, m, q, j, rest, walk_rel.if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(f, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})), u, h), g => walk_rel(f, e, rest, u, g), g => walk_rel(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, g))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      walk_rel.app(Ev.Term.takes(Ev.Term.head(f)), e, u, q, f, v, ys, {==}, h, g => walk_rel(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}, u, g))
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Var{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Ref{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Typ{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Min{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Prj{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Enu{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Lab{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Lab{z0}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Efq{}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Rfl{}}, rest}, u>, u, h)
    case Bk.Term.Prj{+f} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Prj{f}, e, Con{Ev.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Var{z0}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Ref{z0}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Typ{z0}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Min{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Tup{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Tup{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Prj{z0}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Enu{z0}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Efq{}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Rfl{}}, rest}, u>, u, h)
    case Bk.Term.Mat{+k, +f, +m} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      no_walk(Walk<Bk.Term.Mat{k, f, m}, e, Con{Ev.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, u>, u, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, 0n)), u, h)}
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, 0n)), u, h)}
    case Bk.Term.Var{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Var{z0}, e, 0n)), u, h)}
    case Bk.Term.Ref{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Ref{z0}, e, 0n)), u, h)}
    case Bk.Term.Ann{+z0, +z1} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)), u, h)}
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)), u, h)}
    case Bk.Term.Typ{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Typ{z0}, e, 0n)), u, h)}
    case Bk.Term.Min{+z0, +z1} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)), u, h)}
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)), u, h)}
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)), u, h)}
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)), u, h)}
    case Bk.Term.Enu{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Enu{z0}, e, 0n)), u, h)}
    case Bk.Term.Lab{+z0} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Lab{z0}, e, 0n)), u, h)}
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)), u, h)}
    case Bk.Term.Rfl{} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Rfl{}, e, 0n)), u, h)}
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      Walk.done{{==}, leaf_inj(Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)), u, h)}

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

def step_of(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{u}:
      u
    case None{}:
      d

def step_inj(-a: Bk.Term, -b: Bk.Term, h: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {b == a : Bk.Term}:
  %h : {step_of(_, a) == a : Bk.Term}
  {==}

def redex_if(b: Bool, -a: Bk.Term, -u: Bk.Term, h: {Ev.Eval.redex.if(b, a) == Some{u} : Maybe<Bk.Term>}) -> {b == True{} : Bool} & {u == a : Bk.Term}:
  match b:
    case True{}:
      ({==}, step_inj(a, u, h))
    case False{}:
      no_step({False{} == True{} : Bool} & {u == a : Bk.Term}, u, h)

def leaf_eq(-a: Bk.Term, -u: Bk.Term, h: {u == a : Bk.Term}) -> {Some{Some{a}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  %h : {Some{Some{_}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
  {==}

def call_if(ok: Bool, r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {Ev.Eval.call.if(ok, r) == Some{u} : Maybe<Bk.Term>}) -> {ok == True{} : Bool} & {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  match ok r:
    case True{} Some{Some{+a}}:
      ({==}, leaf_eq(a, u, step_inj(a, u, h)))
    case True{} Some{None{}}:
      no_step({True{} == True{} : Bool} & {Some{None{}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case True{} None{}:
      no_step({True{} == True{} : Bool} & {None{} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} Some{Some{+a}}:
      no_step({False{} == True{} : Bool} & {Some{Some{a}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} Some{None{}}:
      no_step({False{} == True{} : Bool} & {Some{None{}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)
    case False{} None{}:
      no_step({False{} == True{} : Bool} & {None{} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, u, h)

def step_rel.def(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, -t: Bk.Term, +xs: List<&2, Ev.Arg>, +u: Bk.Term, +k: List<&2, Word(8n)>, em: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}, et: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, ex: {xs == Ev.Term.args(t, Nil{}) : List<&2, Ev.Arg>}, va: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, h: {Ev.Eval.callWalk.def(m, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Step<ds, t, u>:
  match m:
    case Some{Bk.Def{+n, +T, +v, +o}}:
      Step.call{k, n, T, v, o, et, em, va, (%ex : Walk<v, Nil{}, _, u>; walk_rel(v, Nil{}, xs, u, h))}
    case None{}:
      no_walk(Step<ds, t, u>, u, h)

def step_rel.head(+hd: Bk.Term, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, et: {Ev.Term.head(t) == hd : Bk.Term}, va: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, h: {Ev.Eval.callWalk.head(ds, hd, Ev.Term.args(t, Nil{})) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Step<ds, t, u>:
  match hd:
    case Bk.Term.Ref{+k}:
      step_rel.def(Ev.Book.get(ds, k), ds, t, Ev.Term.args(t, Nil{}), u, k, {==}, et, {==}, va, h)
    case Bk.Term.Var{+z0}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Typ{+z0}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Min{+z0, +z1}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Prj{+z0}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Enu{+z0}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Lab{+z0}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Efq{}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Rfl{}:
      no_walk(Step<ds, t, u>, u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_walk(Step<ds, t, u>, u, h)

def step_rel.called(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, g: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool} & {Ev.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> Step<ds, t, u>:
  (va, w) = g
  step_rel.head(Ev.Term.head(t), ds, t, u, {==}, va, w)

def step_rel.call(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, h: {Ev.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, t, u>:
  step_rel.called(ds, t, u, call_if(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t), u, h))

def step_rel.beta(-ds: List<&2, Bk.Def>, -u: Bk.Term, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, vx: {Al.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, g: {Ev.Quan.binds(p, q, x) == True{} : Bool} & {u == Ev.Term.inst(f, x) : Bk.Term}) -> Step<ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, u>:
  (hb, eu) = g
  Step.beta{p, f, q, x, vx, hb, {==}, eu}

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

def step_rel.split(-ds: List<&2, Bk.Def>, -u: Bk.Term, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, vx: {Al.Quan.when(q, Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{})) == True{} : Bool}, g: {Ev.Quan.live(q) == True{} : Bool} & {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b} : Bk.Term}) -> Step<ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, u>:
  (+hq, eu) = g
  Step.split{h, q, r, a, b, when.on(q, Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}), hq, vx), hq, {==}, eu}

def step_rel.pick(b: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, hq: {Ev.Quan.live(q) == True{} : Bool}, eu: {u == Ev.Eval.redex.pick(b, h, Bk.Term.App{q, m, Bk.Term.Lab{j}}) : Bk.Term}) -> Step<ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, u>:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, eb)) : Step<ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{_}}, u>
      Step.hit{k, h, m, q, hq, {==}, eu}
    case False{}:
      Step.miss{k, h, m, q, j, eb, hq, {==}, eu}

def step_rel.mat(-ds: List<&2, Bk.Def>, -u: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, g: {Ev.Quan.live(q) == True{} : Bool} & {u == Ev.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}}) : Bk.Term}) -> Step<ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, u>:
  (hq, eu) = g
  step_rel.pick(Sd.Name.is_eq(j, k), ds, u, k, h, m, q, j, {==}, hq, eu)

def step_rel.redex(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term, vx: {Al.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, h: {Ev.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.App{q, f, x}, u>:
  match f x:
    case Bk.Term.Lam{+p, +b} +y:
      step_rel.beta(ds, u, p, b, q, y, vx, redex_if(Ev.Quan.binds(p, q, y), Ev.Term.inst(b, y), u, h))
    case Bk.Term.Prj{+z0} Bk.Term.Var{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Var{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Ref{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ref{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Ann{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ann{y0, y1}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Let{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Let{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Typ{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Typ{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Min{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Min{y0, y1}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.All{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.All{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Lam{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lam{y0, y1}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.App{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.App{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Sig{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Sig{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Tup{+y0, +y1, +y2}:
      step_rel.split(ds, u, z0, q, y0, y1, y2, vx, redex_if(Ev.Quan.live(q), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(y0, q), z0, y1}, y2}, u, h))
    case Bk.Term.Prj{+z0} Bk.Term.Prj{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Prj{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Enu{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Enu{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Lab{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lab{y0}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Mat{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Mat{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Efq{}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Efq{}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Eql{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Eql{y0, y1, y2}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Rfl{}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rfl{}}, u, h)
    case Bk.Term.Prj{+z0} Bk.Term.Rwt{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rwt{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Var{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Var{y0}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Ref{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ref{y0}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Ann{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ann{y0, y1}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Let{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Let{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Typ{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Typ{y0}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Min{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Min{y0, y1}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.All{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.All{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Lam{+y0, +y1}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lam{y0, y1}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.App{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.App{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Sig{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Sig{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Tup{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Tup{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Prj{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Prj{y0}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Enu{+y0}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Enu{y0}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Lab{+y0}:
      step_rel.mat(ds, u, z0, z1, z2, q, y0, redex_if(Ev.Quan.live(q), Ev.Eval.redex.pick(Sd.Name.is_eq(y0, z0), z1, Bk.Term.App{q, z2, Bk.Term.Lab{y0}}), u, h))
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Mat{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Mat{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Efq{}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Efq{}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Eql{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Eql{y0, y1, y2}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Rfl{}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rfl{}}, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} Bk.Term.Rwt{+y0, +y1, +y2}:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rwt{y0, y1, y2}}, u, h)
    case Bk.Term.Var{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Var{z0}, y}, u, h)
    case Bk.Term.Ref{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, y}, u, h)
    case Bk.Term.Ann{+z0, +z1} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, y}, u, h)
    case Bk.Term.Let{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, y}, u, h)
    case Bk.Term.Typ{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, y}, u, h)
    case Bk.Term.Min{+z0, +z1} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, y}, u, h)
    case Bk.Term.All{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, y}, u, h)
    case Bk.Term.App{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, y}, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, y}, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, y}, u, h)
    case Bk.Term.Enu{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, y}, u, h)
    case Bk.Term.Lab{+z0} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, y}, u, h)
    case Bk.Term.Efq{} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, y}, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, y}, u, h)
    case Bk.Term.Rfl{} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, y}, u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +y:
      step_rel.call(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, y}, u, h)

# App q f x, once f is a value and q is live
def step_rel.arg(m: Maybe<Bk.Term>, vx: Bool, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, vf: {Ev.Eval.vals(ds, f, False{}) == True{} : Bool}, em: {Ev.Eval.step(ds, x) == m : Maybe<Bk.Term>}, ev: {Ev.Eval.vals(ds, x, False{}) == vx : Bool}, h: {Ev.Eval.step.app(q, f, x, None{}, True{}, True{}, m, vx, Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}, rx: @y: Bk.Term -> @z: {Ev.Eval.step(ds, x) == Some{y} : Maybe<Bk.Term>} -> Step<ds, x, y>) -> Step<ds, Bk.Term.App{q, f, x}, u>:
  match m vx:
    case Some{+y} _:
      Step.app_x{q, f, x, y, vf, hq, rx(y, em), {==}, step_inj(Bk.Term.App{q, f, y}, u, h)}
    case None{} True{}:
      step_rel.redex(ds, q, f, x, u, when.in(q, Ev.Eval.vals(ds, x, False{}), ev), h)
    case None{} False{}:
      no_step(Step<ds, Bk.Term.App{q, f, x}, u>, u, h)

def step_rel.live(b: Bool, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term, eb: {Ev.Quan.live(q) == b : Bool}, vf: {Ev.Eval.vals(ds, f, False{}) == True{} : Bool}, h: {Ev.Eval.step.app(q, f, x, None{}, True{}, b, Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}, rx: @y: Bk.Term -> @z: {Ev.Eval.step(ds, x) == Some{y} : Maybe<Bk.Term>} -> Step<ds, x, y>) -> Step<ds, Bk.Term.App{q, f, x}, u>:
  match b:
    case True{}:
      step_rel.arg(Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), ds, q, f, x, u, eb, vf, {==}, {==}, h, rx)
    case False{}:
      step_rel.redex(ds, q, f, x, u, when.dead(q, Ev.Eval.vals(ds, x, False{}), eb), h)

def step_rel.app(m: Maybe<Bk.Term>, vf: Bool, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term, em: {Ev.Eval.step(ds, f) == m : Maybe<Bk.Term>}, ev: {Ev.Eval.vals(ds, f, False{}) == vf : Bool}, h: {Ev.Eval.step.app(q, f, x, m, vf, Ev.Quan.live(q), Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), Ev.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}, rf: @y: Bk.Term -> @z: {Ev.Eval.step(ds, f) == Some{y} : Maybe<Bk.Term>} -> Step<ds, f, y>, rx: @y: Bk.Term -> @z: {Ev.Eval.step(ds, x) == Some{y} : Maybe<Bk.Term>} -> Step<ds, x, y>) -> Step<ds, Bk.Term.App{q, f, x}, u>:
  match m vf:
    case Some{+g} _:
      Step.app_f{q, f, g, x, rf(g, em), {==}, step_inj(Bk.Term.App{q, g, x}, u, h)}
    case None{} False{}:
      no_step(Step<ds, Bk.Term.App{q, f, x}, u>, u, h)
    case None{} True{}:
      step_rel.live(Ev.Quan.live(q), ds, q, f, x, u, {==}, ev, h, rx)

def step_rel.unlet(b: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, vv: {Al.Quan.when(q, Ev.Eval.vals(ds, v, False{})) == True{} : Bool}, eb: {Ev.Quan.fits(q, v) == b : Bool}, h: {Ev.Eval.step.unlet(b, f, v) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.Let{q, v, f}, u>:
  match b:
    case True{}:
      Step.unlet{q, v, f, vv, eb, {==}, step_inj(Ev.Term.inst(f, v), u, h)}
    case False{}:
      no_step(Step<ds, Bk.Term.Let{q, v, f}, u>, u, h)

def step_rel.let(b: Bool, m: Maybe<Bk.Term>, vv: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, eb: {Ev.Quan.live(q) == b : Bool}, em: {Ev.Eval.step(ds, v) == m : Maybe<Bk.Term>}, ev: {Ev.Eval.vals(ds, v, False{}) == vv : Bool}, h: {Ev.Eval.step.let(q, v, f, b, m, vv, Ev.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>}, rv: @y: Bk.Term -> @z: {Ev.Eval.step(ds, v) == Some{y} : Maybe<Bk.Term>} -> Step<ds, v, y>) -> Step<ds, Bk.Term.Let{q, v, f}, u>:
  match b m vv:
    case False{} _ _:
      step_rel.unlet(Ev.Quan.fits(q, v), ds, u, q, v, f, when.dead(q, Ev.Eval.vals(ds, v, False{}), eb), {==}, h)
    case True{} Some{+w} _:
      Step.let_v{q, v, w, f, eb, rv(w, em), {==}, step_inj(Bk.Term.Let{q, w, f}, u, h)}
    case True{} None{} True{}:
      step_rel.unlet(Ev.Quan.fits(q, v), ds, u, q, v, f, when.in(q, Ev.Eval.vals(ds, v, False{}), ev), {==}, h)
    case True{} None{} False{}:
      no_step(Step<ds, Bk.Term.Let{q, v, f}, u>, u, h)

def step_rel.tup_b(m: Maybe<Bk.Term>, -ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, va: {Al.Quan.when(q, Ev.Eval.vals(ds, a, False{})) == True{} : Bool}, em: {Ev.Eval.step(ds, b) == m : Maybe<Bk.Term>}, h: {Ev.Eval.step.tup_b(q, a, m) == Some{u} : Maybe<Bk.Term>}, rb: @y: Bk.Term -> @z: {Ev.Eval.step(ds, b) == Some{y} : Maybe<Bk.Term>} -> Step<ds, b, y>) -> Step<ds, Bk.Term.Tup{q, a, b}, u>:
  match m:
    case Some{+c}:
      Step.tup_b{q, a, b, c, va, rb(c, em), {==}, step_inj(Bk.Term.Tup{q, a, c}, u, h)}
    case None{}:
      no_step(Step<ds, Bk.Term.Tup{q, a, b}, u>, u, h)

def step_rel.tup(l: Bool, m: Maybe<Bk.Term>, va: Bool, +ds: List<&2, Bk.Def>, -u: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, eb: {Ev.Quan.live(q) == l : Bool}, em: {Ev.Eval.step(ds, a) == m : Maybe<Bk.Term>}, ev: {Ev.Eval.vals(ds, a, False{}) == va : Bool}, h: {Ev.Eval.step.tup(q, a, b, l, m, va, Ev.Eval.step(ds, b)) == Some{u} : Maybe<Bk.Term>}, ra: @y: Bk.Term -> @z: {Ev.Eval.step(ds, a) == Some{y} : Maybe<Bk.Term>} -> Step<ds, a, y>, rb: @y: Bk.Term -> @z: {Ev.Eval.step(ds, b) == Some{y} : Maybe<Bk.Term>} -> Step<ds, b, y>) -> Step<ds, Bk.Term.Tup{q, a, b}, u>:
  match l m va:
    case False{} _ _:
      step_rel.tup_b(Ev.Eval.step(ds, b), ds, u, q, a, b, when.dead(q, Ev.Eval.vals(ds, a, False{}), eb), {==}, h, rb)
    case True{} Some{+c} _:
      Step.tup_a{q, a, c, b, eb, ra(c, em), {==}, step_inj(Bk.Term.Tup{q, c, b}, u, h)}
    case True{} None{} True{}:
      step_rel.tup_b(Ev.Eval.step(ds, b), ds, u, q, a, b, when.in(q, Ev.Eval.vals(ds, a, False{}), ev), {==}, h, rb)
    case True{} None{} False{}:
      no_step(Step<ds, Bk.Term.Tup{q, a, b}, u>, u, h)

def step_rel.cast(+e: Bk.Term, -ds: List<&2, Bk.Def>, -u: Bk.Term, +P: Bk.Term, +f: Bk.Term, h: {Ev.Eval.step.cast(e, f) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, Bk.Term.Rwt{e, P, f}, u>:
  match e:
    case Bk.Term.Var{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Var{z0}, P, f}, u>, u, h)
    case Bk.Term.Ref{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Ref{z0}, P, f}, u>, u, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Ann{z0, z1}, P, f}, u>, u, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Let{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Typ{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Typ{z0}, P, f}, u>, u, h)
    case Bk.Term.Min{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Min{z0, z1}, P, f}, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.All{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Lam{z0, z1}, P, f}, u>, u, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.App{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Sig{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Tup{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Prj{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Prj{z0}, P, f}, u>, u, h)
    case Bk.Term.Enu{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Enu{z0}, P, f}, u>, u, h)
    case Bk.Term.Lab{+z0}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Lab{z0}, P, f}, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Mat{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Efq{}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Efq{}, P, f}, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Eql{z0, z1, z2}, P, f}, u>, u, h)
    case Bk.Term.Rfl{}:
      Step.cast{P, f, {==}, step_inj(f, u, h)}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Rwt{Bk.Term.Rwt{z0, z1, z2}, P, f}, u>, u, h)

def step_rel.rwt(m: Maybe<Bk.Term>, ve: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, em: {Ev.Eval.step(ds, e) == m : Maybe<Bk.Term>}, h: {Ev.Eval.step.rwt(e, P, f, m, ve) == Some{u} : Maybe<Bk.Term>}, re: @y: Bk.Term -> @z: {Ev.Eval.step(ds, e) == Some{y} : Maybe<Bk.Term>} -> Step<ds, e, y>) -> Step<ds, Bk.Term.Rwt{e, P, f}, u>:
  match m ve:
    case Some{+c} _:
      Step.rwt{e, c, P, f, re(c, em), {==}, step_inj(Bk.Term.Rwt{c, P, f}, u, h)}
    case None{} True{}:
      step_rel.cast(e, ds, u, P, f, h)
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
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Var{z0}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Ref{+z0}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Ref{z0}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Ann{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Ann{z0, z1}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Let{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Let{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Typ{+z0}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Typ{z0}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Min{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Min{z0, z1}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.All{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.All{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Lam{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lam{z0, z1}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.App{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.App{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Sig{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Sig{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Tup{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Tup{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Prj{+z0}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Prj{z0}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Enu{+z0}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Enu{z0}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Mat{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Mat{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Efq{}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Efq{}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Eql{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Eql{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Rfl{}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Rfl{}}, u>, u, h)
    case Bk.Term.Lab{+i} Bk.Term.Rwt{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Rwt{z0, z1, z2}}, u>, u, h)
    case Bk.Term.Var{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Var{z0}, b}, u>, u, h)
    case Bk.Term.Ref{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Ref{z0}, b}, u>, u, h)
    case Bk.Term.Ann{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Ann{z0, z1}, b}, u>, u, h)
    case Bk.Term.Let{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Let{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Typ{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Typ{z0}, b}, u>, u, h)
    case Bk.Term.Min{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Min{z0, z1}, b}, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.All{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Lam{+z0, +z1} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Lam{z0, z1}, b}, u>, u, h)
    case Bk.Term.App{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.App{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Sig{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Tup{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Tup{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Prj{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Prj{z0}, b}, u>, u, h)
    case Bk.Term.Enu{+z0} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Enu{z0}, b}, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Mat{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Efq{} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Efq{}, b}, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Eql{z0, z1, z2}, b}, u>, u, h)
    case Bk.Term.Rfl{} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Rfl{}, b}, u>, u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2} +b:
      no_step(Step<ds, Bk.Term.Min{Bk.Term.Rwt{z0, z1, z2}, b}, u>, u, h)

def step_rel.min(m: Maybe<Bk.Term>, va: Bool, n: Maybe<Bk.Term>, vb: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, +a: Bk.Term, +b: Bk.Term, em: {Ev.Eval.step(ds, a) == m : Maybe<Bk.Term>}, ev: {Ev.Eval.vals(ds, a, False{}) == va : Bool}, en: {Ev.Eval.step(ds, b) == n : Maybe<Bk.Term>}, h: {Ev.Eval.step.min(a, b, m, va, n, vb, Ev.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>}, ra: @y: Bk.Term -> @z: {Ev.Eval.step(ds, a) == Some{y} : Maybe<Bk.Term>} -> Step<ds, a, y>, rb: @y: Bk.Term -> @z: {Ev.Eval.step(ds, b) == Some{y} : Maybe<Bk.Term>} -> Step<ds, b, y>) -> Step<ds, Bk.Term.Min{a, b}, u>:
  match m va n vb:
    case Some{+c} _ _ _:
      Step.min_a{a, c, b, ra(c, em), {==}, step_inj(Bk.Term.Min{c, b}, u, h)}
    case None{} False{} _ _:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)
    case None{} True{} Some{+c} _:
      Step.min_b{a, b, c, ev, rb(c, en), {==}, step_inj(Bk.Term.Min{a, c}, u, h)}
    case None{} True{} None{} True{}:
      step_rel.meet(a, b, ds, u, h)
    case None{} True{} None{} False{}:
      no_step(Step<ds, Bk.Term.Min{a, b}, u>, u, h)

# a step of Eval.step is a derivation
def step_rel(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, h: {Ev.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Step<ds, t, u>:
  match t:
    case Bk.Term.Ann{+x, +T}:
      Step.ann{x, T, {==}, step_inj(x, u, h)}
    case Bk.Term.Ref{+k}:
      step_rel.call(ds, Bk.Term.Ref{k}, u, h)
    case Bk.Term.App{+q, +f, +x}:
      step_rel.app(Ev.Eval.step(ds, f), Ev.Eval.vals(ds, f, False{}), ds, q, f, x, u, {==}, {==}, h, y => z => step_rel(ds, f, y, z), y => z => step_rel(ds, x, y, z))
    case Bk.Term.Let{+q, +v, +f}:
      step_rel.let(Ev.Quan.live(q), Ev.Eval.step(ds, v), Ev.Eval.vals(ds, v, False{}), ds, u, q, v, f, {==}, {==}, {==}, h, y => z => step_rel(ds, v, y, z))
    case Bk.Term.Tup{+q, +a, +b}:
      step_rel.tup(Ev.Quan.live(q), Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), ds, u, q, a, b, {==}, {==}, {==}, h, y => z => step_rel(ds, a, y, z), y => z => step_rel(ds, b, y, z))
    case Bk.Term.Rwt{+e, +P, +f}:
      step_rel.rwt(Ev.Eval.step(ds, e), Ev.Eval.vals(ds, e, False{}), ds, u, e, P, f, {==}, h, y => z => step_rel(ds, e, y, z))
    case Bk.Term.Min{+a, +b}:
      step_rel.min(Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), Ev.Eval.step(ds, b), Ev.Eval.vals(ds, b, False{}), ds, u, a, b, {==}, {==}, {==}, h, y => z => step_rel(ds, a, y, z), y => z => step_rel(ds, b, y, z))
    case Bk.Term.Var{+z0}:
      no_step(Step<ds, Bk.Term.Var{z0}, u>, u, h)
    case Bk.Term.Typ{+z0}:
      no_step(Step<ds, Bk.Term.Typ{z0}, u>, u, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.All{z0, z1, z2}, u>, u, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_step(Step<ds, Bk.Term.Lam{z0, z1}, u>, u, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Sig{z0, z1, z2}, u>, u, h)
    case Bk.Term.Prj{+z0}:
      no_step(Step<ds, Bk.Term.Prj{z0}, u>, u, h)
    case Bk.Term.Enu{+z0}:
      no_step(Step<ds, Bk.Term.Enu{z0}, u>, u, h)
    case Bk.Term.Lab{+z0}:
      no_step(Step<ds, Bk.Term.Lab{z0}, u>, u, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Mat{z0, z1, z2}, u>, u, h)
    case Bk.Term.Efq{}:
      no_step(Step<ds, Bk.Term.Efq{}, u>, u, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_step(Step<ds, Bk.Term.Eql{z0, z1, z2}, u>, u, h)
    case Bk.Term.Rfl{}:
      no_step(Step<ds, Bk.Term.Rfl{}, u>, u, h)
