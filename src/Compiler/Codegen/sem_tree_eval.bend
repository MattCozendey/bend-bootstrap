# compiler: pure Eval lemmas for the tree's call leaves (no machine)
# ================================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Machine/shared.bend as K
import ../Machine/heap/spec.bend as Hp
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST

# 1. small facts
# --------------

def ste.mm_ss(z: Maybe<Maybe<Bk.Term>>) -> Bool:
  match z:
    case None{}:
      False{}
    case Some{m}:
      match m:
        case None{}:
          False{}
        case Some{_}:
          True{}

def ste.unss(z: Maybe<Maybe<Bk.Term>>, d: Bk.Term) -> Bk.Term:
  match z:
    case None{}:
      d
    case Some{m}:
      match m:
        case None{}:
          d
        case Some{v}:
          v

def ste.inj(+a: Bk.Term, +b: Bk.Term, +h: {Some{Some{a}} == Some{Some{b}} : Maybe<Maybe<Bk.Term>>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Maybe<Bk.Term>>, Bk.Term, z => ste.unss(z, a),
    Some{Some{a}}, Some{Some{b}}, h)

def ste.spine_app(xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +t: Bk.Term) ->
  {El.Term.spine(List.append(&2, El.Arg, xs, ys), t) == El.Term.spine(ys, El.Term.spine(xs, t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      ste.spine_app(rest, ys, Bk.Term.App{q, t, x})

def ste.head_spine(xs: List<&2, El.Arg>, +t: Bk.Term) -> {El.Term.head(El.Term.spine(xs, t)) == El.Term.head(t) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      ste.head_spine(rest, Bk.Term.App{q, t, x})

def ste.args_spine(xs: List<&2, El.Arg>, +t: Bk.Term, +acc: List<&2, El.Arg>) ->
  {El.Term.args(El.Term.spine(xs, t), acc) == El.Term.args(t, List.append(&2, El.Arg, xs, acc)) : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      ste.args_spine(rest, Bk.Term.App{q, t, x}, acc)

def ste.app_nil(xs: List<&2, El.Arg>) -> {List.append(&2, El.Arg, xs, Nil{}) == xs : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{a, z}, List.append(&2, El.Arg, rest, Nil{}), rest, ste.app_nil(rest))

def ste.sm_ext(+xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +s: Bk.Term, +u: Bk.Term,
  +h: {Some{Some{El.Term.spine(xs, s)}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  {Some{Some{El.Term.spine(List.append(&2, El.Arg, xs, ys), s)}} == Some{Some{El.Term.spine(ys, u)}} : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, El.Term.spine(List.append(&2, El.Arg, xs, ys), s), El.Term.spine(ys, El.Term.spine(xs, s)), ste.spine_app(xs, ys, s)) :
    {Some{Some{_}} == Some{Some{El.Term.spine(ys, u)}} : Maybe<Maybe<Bk.Term>>}
  Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => Some{Some{El.Term.spine(ys, z)}}, El.Term.spine(xs, s), u, ste.inj(El.Term.spine(xs, s), u, h))

def ste.WExt(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>, +v: Bk.Term) -> Type:
  {El.Eval.walk(t, e, zs) == Some{Some{v}} : Maybe<Maybe<Bk.Term>>}

def ste.WNone(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>) -> Type:
  {El.Eval.walk(t, e, zs) == None{} : Maybe<Maybe<Bk.Term>>}

def ste.abs_n(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>, +v: Bk.Term, +u: Bk.Term,
  +h: {None{} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> ste.WExt(t, e, zs, v):
  K.bool.ff(ste.WExt(t, e, zs, v), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))

def ste.abs_w(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>, +v: Bk.Term, +u: Bk.Term,
  +h: {Some{None{}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) -> ste.WExt(t, e, zs, v):
  K.bool.tf(ste.WExt(t, e, zs, v), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), Some{None{}}, Some{Some{u}}, h))

def ste.abs_ssn(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>, +s: Bk.Term,
  +h: {Some{Some{s}} == None{} : Maybe<Maybe<Bk.Term>>}) -> ste.WNone(t, e, zs):
  K.bool.tf(ste.WNone(t, e, zs), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), Some{Some{s}}, None{}, h))

def ste.abs_wn(+t: Bk.Term, +e: List<&2, Bk.Term>, +zs: List<&2, El.Arg>,
  +h: {Some{None{}} == None{} : Maybe<Maybe<Bk.Term>>}) -> ste.WNone(t, e, zs):
  K.bool.tf(ste.WNone(t, e, zs), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), Some{None{}}, None{}, h))

def ste.if_ext(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, +u: Bk.Term, +u2: Bk.Term,
  +h: {El.Eval.walk.if(b, r) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>},
  f: {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> {r2 == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.if(b, r2) == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      f(h)
    case False{}:
      K.bool.ff({None{} == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}, Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))

def ste.pick_ext(b: Bool, -a1: Maybe<Maybe<Bk.Term>>, -b1: Maybe<Maybe<Bk.Term>>, -a2: Maybe<Maybe<Bk.Term>>, -b2: Maybe<Maybe<Bk.Term>>, +u: Bk.Term, +u2: Bk.Term,
  +h: {El.Eval.walk.pick(b, a1, b1) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>},
  fa: {a1 == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> {a2 == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>},
  fb: {b1 == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> {b2 == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.pick(b, a2, b2) == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      fa(h)
    case False{}:
      fb(h)

def ste.app_ext(node: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -s1: Bk.Term, -s2: Bk.Term, +u: Bk.Term, +u2: Bk.Term,
  +h: {El.Eval.walk.app(node, r, s1) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>},
  f: {r == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> {r2 == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>},
  g: {Some{Some{s1}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>} -> {Some{Some{s2}} == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.app(node, r2, s2) == Some{Some{u2}} : Maybe<Maybe<Bk.Term>>}:
  match node:
    case True{}:
      f(h)
    case False{}:
      g(h)

def ste.if_none(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  +h: {El.Eval.walk.if(b, r) == None{} : Maybe<Maybe<Bk.Term>>},
  f: {r == None{} : Maybe<Maybe<Bk.Term>>} -> {r2 == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.if(b, r2) == None{} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      f(h)
    case False{}:
      {==}

def ste.pick_none(b: Bool, -a1: Maybe<Maybe<Bk.Term>>, -b1: Maybe<Maybe<Bk.Term>>, -a2: Maybe<Maybe<Bk.Term>>, -b2: Maybe<Maybe<Bk.Term>>,
  +h: {El.Eval.walk.pick(b, a1, b1) == None{} : Maybe<Maybe<Bk.Term>>},
  fa: {a1 == None{} : Maybe<Maybe<Bk.Term>>} -> {a2 == None{} : Maybe<Maybe<Bk.Term>>},
  fb: {b1 == None{} : Maybe<Maybe<Bk.Term>>} -> {b2 == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.pick(b, a2, b2) == None{} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      fa(h)
    case False{}:
      fb(h)

def ste.app_none(node: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, +s1: Bk.Term, -s2: Bk.Term,
  +h: {El.Eval.walk.app(node, r, s1) == None{} : Maybe<Maybe<Bk.Term>>},
  f: {r == None{} : Maybe<Maybe<Bk.Term>>} -> {r2 == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.app(node, r2, s2) == None{} : Maybe<Maybe<Bk.Term>>}:
  match node:
    case True{}:
      f(h)
    case False{}:
      K.bool.tf({Some{Some{s2}} == None{} : Maybe<Maybe<Bk.Term>>}, Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), Some{Some{s1}}, None{}, h))

# 2. A1: a walk that reaches a leaf reaches it on more arguments too
# ------------------------------------------------------------------

def ste.walk_ext(t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +u: Bk.Term,
  +h: {El.Eval.walk(t, e, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  ste.WExt(t, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)):
  match t:
    case Bk.Term.Var{+z0}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Var{z0}, e, 0n), u, h)
    case Bk.Term.Ref{+z0}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Ref{z0}, e, 0n), u, h)
    case Bk.Term.Ann{+z0, +z1}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n), u, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n), u, h)
    case Bk.Term.Typ{+z0}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Typ{z0}, e, 0n), u, h)
    case Bk.Term.Min{+z0, +z1}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n), u, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n), u, h)
    case Bk.Term.Lam{+p, +body}:
      match xs:
        case Nil{}:
          ste.abs_w(Bk.Term.Lam{p, body}, e, ys, El.Term.spine(ys, u), u, h)
        case Con{El.Arg{+q, +x}, +rest}:
          ste.if_ext(El.Quan.binds(p, q, x), El.Eval.walk(body, Con{x, e}, rest),
            El.Eval.walk(body, Con{x, e}, List.append(&2, El.Arg, rest, ys)), u, El.Term.spine(ys, u), h,
            hr => ste.walk_ext(body, Con{x, e}, rest, ys, u, hr))
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          ste.app_ext(El.Term.takes(El.Term.head(f)),
            El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}),
            El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, List.append(&2, El.Arg, xs, ys)}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            El.Term.spine(List.append(&2, El.Arg, xs, ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            u, El.Term.spine(ys, u), h,
            hr => ste.walk_ext(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}, ys, u, hr),
            hs => ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n), u, hs))
        case Bk.Term.Ref{+z0}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, 0n), u, h)
        case Bk.Term.Ann{+z0, +z1}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, 0n), u, h)
        case Bk.Term.Let{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Typ{+z0}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, 0n), u, h)
        case Bk.Term.Min{+z0, +z1}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, 0n), u, h)
        case Bk.Term.All{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Lam{+z0, +z1}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, 0n), u, h)
        case Bk.Term.App{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Prj{+z0}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, 0n), u, h)
        case Bk.Term.Enu{+z0}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, 0n), u, h)
        case Bk.Term.Lab{+z0}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, 0n), u, h)
        case Bk.Term.Mat{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Efq{}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, 0n), u, h)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, 0n), u, h)
        case Bk.Term.Rfl{}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, 0n), u, h)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, 0n), u, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n), u, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n), u, h)
    case Bk.Term.Prj{+body}:
      match xs:
        case Nil{}:
          ste.abs_w(Bk.Term.Prj{body}, e, ys, El.Term.spine(ys, u), u, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              ste.if_ext(El.Quan.live(q),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, List.append(&2, El.Arg, rest, ys)}}),
                u, El.Term.spine(ys, u), h,
                hr => ste.walk_ext(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, ys, u, hr))
            case Bk.Term.Var{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Var{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Ref{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Ref{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Ann{+z0, +z1}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Let{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Typ{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Typ{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Min{+z0, +z1}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Min{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.All{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Lam{+z0, +z1}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.App{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Sig{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Prj{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Prj{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Enu{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Enu{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Lab{+z0}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Lab{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Mat{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Efq{}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Efq{}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Eql{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Rfl{}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Rfl{}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Rwt{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Prj{body}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
    case Bk.Term.Enu{+z0}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Enu{z0}, e, 0n), u, h)
    case Bk.Term.Lab{+z0}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Lab{z0}, e, 0n), u, h)
    case Bk.Term.Mat{+l, +hit, +miss}:
      match xs:
        case Nil{}:
          ste.abs_w(Bk.Term.Mat{l, hit, miss}, e, ys, El.Term.spine(ys, u), u, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+k}:
              ste.if_ext(El.Quan.live(q),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest})),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)})),
                u, El.Term.spine(ys, u), h,
                hr => ste.pick_ext(Sd.Name.is_eq(k, l),
                  El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}),
                  El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)}),
                  u, El.Term.spine(ys, u), hr,
                  a1 => ste.walk_ext(hit, e, rest, ys, u, a1),
                  a2 => ste.walk_ext(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}, ys, u, a2)))
            case Bk.Term.Var{+z0}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Var{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Ref{+z0}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Ref{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Ann{+z0, +z1}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Ann{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Let{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Let{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Typ{+z0}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Typ{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Min{+z0, +z1}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Min{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.All{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.All{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Lam{+z0, +z1}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Lam{z0, z1}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.App{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.App{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Sig{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Sig{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Tup{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Tup{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Prj{+z0}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Prj{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Enu{+z0}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Enu{z0}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Mat{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Mat{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Efq{}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Efq{}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Eql{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Eql{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Rfl{}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Rfl{}}, rest}, ys), El.Term.spine(ys, u), u, h)
            case Bk.Term.Rwt{+z0, +z1, +z2}:
              ste.abs_n(Bk.Term.Mat{l, hit, miss}, e, List.append(&2, El.Arg, Con{El.Arg{q, Bk.Term.Rwt{z0, z1, z2}}, rest}, ys), El.Term.spine(ys, u), u, h)
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          ste.abs_w(Bk.Term.Efq{}, e, ys, El.Term.spine(ys, u), u, h)
        case Con{+a, +rest}:
          ste.abs_n(Bk.Term.Efq{}, e, List.append(&2, El.Arg, Con{a, rest}, ys), El.Term.spine(ys, u), u, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n), u, h)
    case Bk.Term.Rfl{}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Rfl{}, e, 0n), u, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      ste.sm_ext(xs, ys, El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n), u, h)

def ste.walk_none_ext(t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.walk(t, e, xs) == None{} : Maybe<Maybe<Bk.Term>>}) ->
  ste.WNone(t, e, List.append(&2, El.Arg, xs, ys)):
  match t:
    case Bk.Term.Var{+z0}:
      ste.abs_ssn(Bk.Term.Var{z0}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Var{z0}, e, 0n)), h)
    case Bk.Term.Ref{+z0}:
      ste.abs_ssn(Bk.Term.Ref{z0}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Ref{z0}, e, 0n)), h)
    case Bk.Term.Ann{+z0, +z1}:
      ste.abs_ssn(Bk.Term.Ann{z0, z1}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.Let{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)), h)
    case Bk.Term.Typ{+z0}:
      ste.abs_ssn(Bk.Term.Typ{z0}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Typ{z0}, e, 0n)), h)
    case Bk.Term.Min{+z0, +z1}:
      ste.abs_ssn(Bk.Term.Min{z0, z1}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.All{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)), h)
    case Bk.Term.Lam{+p, +body}:
      match xs:
        case Nil{}:
          ste.abs_wn(Bk.Term.Lam{p, body}, e, ys, h)
        case Con{El.Arg{+q, +x}, +rest}:
          ste.if_none(El.Quan.binds(p, q, x), El.Eval.walk(body, Con{x, e}, rest),
            El.Eval.walk(body, Con{x, e}, List.append(&2, El.Arg, rest, ys)), h,
            hr => ste.walk_none_ext(body, Con{x, e}, rest, ys, hr))
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          ste.app_none(El.Term.takes(El.Term.head(f)),
            El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}),
            El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, List.append(&2, El.Arg, xs, ys)}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            El.Term.spine(List.append(&2, El.Arg, xs, ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            h, hr => ste.walk_none_ext(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}, ys, hr))
        case Bk.Term.Ref{+z0}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, 0n)), h)
        case Bk.Term.Ann{+z0, +z1}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, 0n)), h)
        case Bk.Term.Let{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Typ{+z0}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, 0n)), h)
        case Bk.Term.Min{+z0, +z1}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, 0n)), h)
        case Bk.Term.All{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Lam{+z0, +z1}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, 0n)), h)
        case Bk.Term.App{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Sig{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Tup{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Prj{+z0}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, 0n)), h)
        case Bk.Term.Enu{+z0}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, 0n)), h)
        case Bk.Term.Lab{+z0}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, 0n)), h)
        case Bk.Term.Mat{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Efq{}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, 0n)), h)
        case Bk.Term.Eql{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, 0n)), h)
        case Bk.Term.Rfl{}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, 0n)), h)
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          ste.abs_ssn(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, 0n)), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.Sig{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.Tup{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)), h)
    case Bk.Term.Prj{+body}:
      match xs:
        case Nil{}:
          ste.abs_wn(Bk.Term.Prj{body}, e, ys, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              ste.if_none(El.Quan.live(q),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, List.append(&2, El.Arg, rest, ys)}}),
                h, hr => ste.walk_none_ext(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, ys, hr))
            case Bk.Term.Var{_}: {==}
            case Bk.Term.Ref{_}: {==}
            case Bk.Term.Ann{_, _}: {==}
            case Bk.Term.Let{_, _, _}: {==}
            case Bk.Term.Typ{_}: {==}
            case Bk.Term.Min{_, _}: {==}
            case Bk.Term.All{_, _, _}: {==}
            case Bk.Term.Lam{_, _}: {==}
            case Bk.Term.App{_, _, _}: {==}
            case Bk.Term.Sig{_, _, _}: {==}
            case Bk.Term.Prj{_}: {==}
            case Bk.Term.Enu{_}: {==}
            case Bk.Term.Lab{_}: {==}
            case Bk.Term.Mat{_, _, _}: {==}
            case Bk.Term.Efq{}: {==}
            case Bk.Term.Eql{_, _, _}: {==}
            case Bk.Term.Rfl{}: {==}
            case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Enu{+z0}:
      ste.abs_ssn(Bk.Term.Enu{z0}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Enu{z0}, e, 0n)), h)
    case Bk.Term.Lab{+z0}:
      ste.abs_ssn(Bk.Term.Lab{z0}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Lab{z0}, e, 0n)), h)
    case Bk.Term.Mat{+l, +hit, +miss}:
      match xs:
        case Nil{}:
          ste.abs_wn(Bk.Term.Mat{l, hit, miss}, e, ys, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+k}:
              ste.if_none(El.Quan.live(q),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest})),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)})),
                h, hr => ste.pick_none(Sd.Name.is_eq(k, l),
                  El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}),
                  El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)}),
                  hr, a1 => ste.walk_none_ext(hit, e, rest, ys, a1),
                  a2 => ste.walk_none_ext(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}, ys, a2)))
            case Bk.Term.Var{_}: {==}
            case Bk.Term.Ref{_}: {==}
            case Bk.Term.Ann{_, _}: {==}
            case Bk.Term.Let{_, _, _}: {==}
            case Bk.Term.Typ{_}: {==}
            case Bk.Term.Min{_, _}: {==}
            case Bk.Term.All{_, _, _}: {==}
            case Bk.Term.Lam{_, _}: {==}
            case Bk.Term.App{_, _, _}: {==}
            case Bk.Term.Sig{_, _, _}: {==}
            case Bk.Term.Tup{_, _, _}: {==}
            case Bk.Term.Prj{_}: {==}
            case Bk.Term.Enu{_}: {==}
            case Bk.Term.Mat{_, _, _}: {==}
            case Bk.Term.Efq{}: {==}
            case Bk.Term.Eql{_, _, _}: {==}
            case Bk.Term.Rfl{}: {==}
            case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          ste.abs_wn(Bk.Term.Efq{}, e, ys, h)
        case Con{_, _}:
          {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.Eql{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)), h)
    case Bk.Term.Rfl{}:
      ste.abs_ssn(Bk.Term.Rfl{}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Rfl{}, e, 0n)), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      ste.abs_ssn(Bk.Term.Rwt{z0, z1, z2}, e, List.append(&2, El.Arg, xs, ys), El.Term.spine(xs, El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)), h)

# 3. the same for callWalk
# ------------------------

def ste.CwhExt(+ds: List<&2, Bk.Def>, +hd: Bk.Term, +zs: List<&2, El.Arg>, +v: Bk.Term) -> Type:
  {El.Eval.callWalk.head(ds, hd, zs) == Some{Some{v}} : Maybe<Maybe<Bk.Term>>}

def ste.cwd_ext(mb: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +u: Bk.Term,
  +h: {El.Eval.callWalk.def(mb, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk.def(mb, List.append(&2, El.Arg, xs, ys)) == Some{Some{El.Term.spine(ys, u)}} : Maybe<Maybe<Bk.Term>>}:
  match mb:
    case None{}:
      K.bool.ff({None{} == Some{Some{El.Term.spine(ys, u)}} : Maybe<Maybe<Bk.Term>>}, Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Some{Bk.Def{_, _, +v, _}}:
      ste.walk_ext(v, Nil{}, xs, ys, u, h)

def ste.cwd_none(mb: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.callWalk.def(mb, xs) == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk.def(mb, List.append(&2, El.Arg, xs, ys)) == None{} : Maybe<Maybe<Bk.Term>>}:
  match mb:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, +v, _}}:
      ste.walk_none_ext(v, Nil{}, xs, ys, h)

def ste.cwh_ext(+ds: List<&2, Bk.Def>, hd: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, +u: Bk.Term,
  +h: {El.Eval.callWalk.head(ds, hd, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  ste.CwhExt(ds, hd, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)):
  match hd:
    case Bk.Term.Ref{+k}:
      ste.cwd_ext(El.Book.get(ds, k), xs, ys, u, h)
    case Bk.Term.Var{+z0}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Var{z0}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Ann{+z0, +z1}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Ann{z0, z1}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Let{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Typ{+z0}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Typ{z0}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Min{+z0, +z1}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Min{z0, z1}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.All{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Lam{+z0, +z1}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Lam{z0, z1}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.App{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Sig{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Tup{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Prj{+z0}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Prj{z0}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Enu{+z0}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Enu{z0}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Lab{+z0}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Lab{z0}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Mat{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Efq{}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Efq{}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Eql{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Rfl{}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Rfl{}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.bool.ff(ste.CwhExt(ds, Bk.Term.Rwt{z0, z1, z2}, List.append(&2, El.Arg, xs, ys), El.Term.spine(ys, u)), Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => ste.mm_ss(z), None{}, Some{Some{u}}, h))

def ste.cwh_none(+ds: List<&2, Bk.Def>, hd: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.callWalk.head(ds, hd, xs) == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk.head(ds, hd, List.append(&2, El.Arg, xs, ys)) == None{} : Maybe<Maybe<Bk.Term>>}:
  match hd:
    case Bk.Term.Ref{+k}:
      ste.cwd_none(El.Book.get(ds, k), xs, ys, h)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def ste.cw_app_ext(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u1: Bk.Term,
  +hr: {El.Eval.callWalk(ds, f) == Some{Some{u1}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, f, x}) == Some{Some{Bk.Term.App{q, u1, x}}} : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(List<&2, El.Arg>, El.Term.args(f, Con{El.Arg{q, x}, Nil{}}),
      List.append(&2, El.Arg, El.Term.args(f, Nil{}), Con{El.Arg{q, x}, Nil{}}),
      ST.st.args_app(f, Nil{}, Con{El.Arg{q, x}, Nil{}})) :
    {El.Eval.callWalk.head(ds, El.Term.head(f), _) == Some{Some{Bk.Term.App{q, u1, x}}} : Maybe<Maybe<Bk.Term>>}
  ste.cwh_ext(ds, El.Term.head(f), El.Term.args(f, Nil{}), Con{El.Arg{q, x}, Nil{}}, u1, hr)

def ste.cw_app_none(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +hr: {El.Eval.callWalk(ds, f) == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(List<&2, El.Arg>, El.Term.args(f, Con{El.Arg{q, x}, Nil{}}),
      List.append(&2, El.Arg, El.Term.args(f, Nil{}), Con{El.Arg{q, x}, Nil{}}),
      ST.st.args_app(f, Nil{}, Con{El.Arg{q, x}, Nil{}})) :
    {El.Eval.callWalk.head(ds, El.Term.head(f), _) == None{} : Maybe<Maybe<Bk.Term>>}
  ste.cwh_none(ds, El.Term.head(f), El.Term.args(f, Nil{}), Con{El.Arg{q, x}, Nil{}}, hr)

# 4. a spine of a def whose live args are values steps as its call
# ----------------------------------------------------------------

def ste.ValsF(+ds: List<&2, Bk.Def>, +f: Bk.Term) -> Type:
  {El.Eval.vals(ds, f, False{}) == El.Eval.waits(El.Eval.callWalk(ds, f)) : Bool}

def ste.vals_f(+ds: List<&2, Bk.Def>, f: Bk.Term, +h: {El.Eval.vals(ds, f, True{}) == True{} : Bool}) ->
  ste.ValsF(ds, f):
  match f:
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.App{+q, +g, +y}:
      %Equal.sym(Bool, Bool.and(El.Eval.vals(ds, g, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, y, False{}))), True{}, h) :
        {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, g, y}))) == El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, g, y})) : Bool}
      {==}
    case Bk.Term.Var{+z0}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Var{z0}), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Ann{z0, z1}), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Let{z0, z1, z2}), h)
    case Bk.Term.Typ{+z0}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Typ{z0}), h)
    case Bk.Term.Min{+z0, +z1}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Min{z0, z1}), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.All{z0, z1, z2}), h)
    case Bk.Term.Lam{+z0, +z1}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Lam{z0, z1}), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Sig{z0, z1, z2}), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Tup{z0, z1, z2}), h)
    case Bk.Term.Prj{+z0}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Prj{z0}), h)
    case Bk.Term.Enu{+z0}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Enu{z0}), h)
    case Bk.Term.Lab{+z0}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Lab{z0}), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Mat{z0, z1, z2}), h)
    case Bk.Term.Efq{}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Eql{z0, z1, z2}), h)
    case Bk.Term.Rfl{}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.bool.ff(ste.ValsF(ds, Bk.Term.Rwt{z0, z1, z2}), h)

def ste.app_core2(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  live: Bool, sx: Maybe<Bk.Term>, vx: Bool,
  +hx: {Bool.or(Bool.not(live), vx) == True{} : Bool},
  esx: {vx == True{} : Bool} -> {sx == None{} : Maybe<Bk.Term>},
  he: @+u1:Bk.Term -> {r == Some{Some{u1}} : Maybe<Maybe<Bk.Term>>} -> {r2 == Some{Some{Bk.Term.App{q, u1, x}}} : Maybe<Maybe<Bk.Term>>},
  hn: {r == None{} : Maybe<Maybe<Bk.Term>>} -> {r2 == None{} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step.app(q, f, x, El.Eval.call.if(True{}, r), El.Eval.waits(r), live, sx, vx, El.Eval.call.if(True{}, r2)) ==
    El.Eval.call.if(True{}, r2) : Maybe<Bk.Term>}:
  match r:
    case None{}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, r2, None{}, hn({==})) : {None{} == El.Eval.call.if(True{}, _) : Maybe<Bk.Term>}
      {==}
    case Some{m}:
      match m:
        case None{}:
          match live:
            case False{}:
              {==}
            case True{}:
              match vx:
                case False{}:
                  K.bool.ff({El.Eval.step.app(q, f, x, None{}, True{}, True{}, sx, False{}, El.Eval.call.if(True{}, r2)) ==
                    El.Eval.call.if(True{}, r2) : Maybe<Bk.Term>}, hx)
                case True{}:
                  %Equal.sym(Maybe<Bk.Term>, sx, None{}, esx({==})) :
                    {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, True{}, El.Eval.call.if(True{}, r2)) == El.Eval.call.if(True{}, r2) : Maybe<Bk.Term>}
                  {==}
        case Some{+u1}:
          %Equal.sym(Maybe<Maybe<Bk.Term>>, r2, Some{Some{Bk.Term.App{q, u1, x}}}, he(u1, {==})) :
            {Some{Bk.Term.App{q, u1, x}} == El.Eval.call.if(True{}, _) : Maybe<Bk.Term>}
          {==}

def ste.StepCall(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Type:
  {El.Eval.step(ds, t) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, t)) : Maybe<Bk.Term>}

# t is Ref k applied to args whose live ones are values: it steps as its call
def ste.step_call(+ds: List<&2, Bk.Def>, t: Bk.Term, +h: {El.Eval.vals(ds, t, True{}) == True{} : Bool}) ->
  ste.StepCall(ds, t):
  match t:
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      +hf = K.bool.and_l(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), h)
      +hx = K.bool.and_r(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), h)
      +eR : {El.Eval.redex(ds, q, f, x) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>} =
        Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), El.Eval.call(ds, Bk.Term.App{q, f, x}),
          El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})),
          ST.st.redex_call(ds, f, q, x, hf),
          Equal.cong(Bool, Maybe<Bk.Term>, z => El.Eval.call.if(z, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})),
            El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}), True{}, h))
      +esf : {El.Eval.step(ds, f) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, f)) : Maybe<Bk.Term>} = ste.step_call(ds, f, hf)
      +evf : {El.Eval.vals(ds, f, False{}) == El.Eval.waits(El.Eval.callWalk(ds, f)) : Bool} = ste.vals_f(ds, f, hf)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), El.Eval.call.if(True{}, El.Eval.callWalk(ds, f)), esf) :
        {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
          El.Eval.redex(ds, q, f, x)) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), El.Eval.waits(El.Eval.callWalk(ds, f)), evf) :
        {El.Eval.step.app(q, f, x, El.Eval.call.if(True{}, El.Eval.callWalk(ds, f)), _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
          El.Eval.redex(ds, q, f, x)) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), eR) :
        {El.Eval.step.app(q, f, x, El.Eval.call.if(True{}, El.Eval.callWalk(ds, f)), El.Eval.waits(El.Eval.callWalk(ds, f)), El.Quan.live(q),
          El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) == El.Eval.call.if(True{}, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      ste.app_core2(q, f, x, El.Eval.callWalk(ds, f), El.Eval.callWalk(ds, Bk.Term.App{q, f, x}),
        El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), hx,
        hv => ST.st.vals_no_step(ds, x, hv),
        u1 => hr => ste.cw_app_ext(ds, q, f, x, u1, hr),
        hr => ste.cw_app_none(ds, q, f, x, hr))
    case Bk.Term.Var{+z0}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Var{z0}), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Ann{z0, z1}), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Let{z0, z1, z2}), h)
    case Bk.Term.Typ{+z0}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Typ{z0}), h)
    case Bk.Term.Min{+z0, +z1}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Min{z0, z1}), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.All{z0, z1, z2}), h)
    case Bk.Term.Lam{+z0, +z1}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Lam{z0, z1}), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Sig{z0, z1, z2}), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Tup{z0, z1, z2}), h)
    case Bk.Term.Prj{+z0}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Prj{z0}), h)
    case Bk.Term.Enu{+z0}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Enu{z0}), h)
    case Bk.Term.Lab{+z0}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Lab{z0}), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Mat{z0, z1, z2}), h)
    case Bk.Term.Efq{}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Eql{z0, z1, z2}), h)
    case Bk.Term.Rfl{}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.bool.ff(ste.StepCall(ds, Bk.Term.Rwt{z0, z1, z2}), h)

# 5. call terms
# -------------

def ste.cw_call(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +xs: List<&2, El.Arg>) ->
  {El.Eval.callWalk(ds, SS.CallTerm(sk, xs)) == El.Eval.callWalk.def(El.Book.get(ds, sk), xs) : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, El.Term.head(SS.CallTerm(sk, xs)), Bk.Term.Ref{sk}, ste.head_spine(xs, Bk.Term.Ref{sk})) :
    {El.Eval.callWalk.head(ds, _, El.Term.args(SS.CallTerm(sk, xs), Nil{})) == El.Eval.callWalk.def(El.Book.get(ds, sk), xs) : Maybe<Maybe<Bk.Term>>}
  %Equal.sym(List<&2, El.Arg>, El.Term.args(SS.CallTerm(sk, xs), Nil{}), xs,
      Equal.trans(List<&2, El.Arg>, El.Term.args(SS.CallTerm(sk, xs), Nil{}), List.append(&2, El.Arg, xs, Nil{}), xs,
        ste.args_spine(xs, Bk.Term.Ref{sk}, Nil{}), ste.app_nil(xs))) :
    {El.Eval.callWalk.head(ds, Bk.Term.Ref{sk}, _) == El.Eval.callWalk.def(El.Book.get(ds, sk), xs) : Maybe<Maybe<Bk.Term>>}
  {==}

def ste.cw_eq(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +xs: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>}) ->
  {El.Eval.callWalk(ds, SS.CallTerm(sk, xs)) == El.Eval.walk(sbody, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, SS.CallTerm(sk, xs)), El.Eval.callWalk.def(El.Book.get(ds, sk), xs),
    El.Eval.walk(sbody, Nil{}, xs), ste.cw_call(ds, sk, xs),
    Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, z => El.Eval.callWalk.def(z, xs), El.Book.get(ds, sk), Some{Bk.Def{n, T, sbody, o}}, hg))

# ArgsMatchMask (ParamsOk) gives the live-args-are-values premise
def ste.amm_vals(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, +qm: U32, +i: Nat, +t: Bk.Term,
  +ht: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  +h: {SS.ArgsMatchMask(ds, xs, qm, i) == True{} : Bool}) ->
  {El.Eval.vals(ds, El.Term.spine(xs, t), True{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      ht
    case Con{El.Arg{+q, +x}, +rest}:
      +h1 = K.bool.and_l(Bool.and(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), SS.ArgsMatchMask(ds, rest, qm, 1n+i), h)
      +h2 = K.bool.and_r(Bool.and(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), SS.ArgsMatchMask(ds, rest, qm, 1n+i), h)
      +hb = K.bool.and_r(Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)),
        Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), h1)
      ste.amm_vals(ds, rest, qm, 1n+i, Bk.Term.App{q, t, x},
        K.bool.and_i(El.Eval.vals(ds, t, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), ht, hb), h2)

def ste.ct_vals(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +p_args: List<&2, El.Arg>, +qm: U32,
  +h: {SS.ArgsMatchMask(ds, p_args, qm, 0n) == True{} : Bool}) ->
  {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool}:
  ste.amm_vals(ds, p_args, qm, 0n, Bk.Term.Ref{sk}, {==}, h)

# 6. A2 / A3: a call leaf steps to the walk's leaf, or is stuck
# -------------------------------------------------------------

def ste.call_step(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>, +u: Bk.Term,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  +hw: {El.Eval.walk(sbody, Nil{}, p_args) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, SS.CallTerm(sk, p_args)) == Some{u} : Maybe<Bk.Term>}:
  +ecw = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, SS.CallTerm(sk, p_args)), El.Eval.walk(sbody, Nil{}, p_args), Some{Some{u}},
    ste.cw_eq(ds, sk, n, T, sbody, o, p_args, hg), hw)
  Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, SS.CallTerm(sk, p_args)), El.Eval.call.if(True{}, El.Eval.callWalk(ds, SS.CallTerm(sk, p_args))),
    Some{u}, ste.step_call(ds, SS.CallTerm(sk, p_args), hv),
    Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => El.Eval.call.if(True{}, z), El.Eval.callWalk(ds, SS.CallTerm(sk, p_args)), Some{Some{u}}, ecw))

def ste.call_leaf(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>, +u: Bk.Term, bd: SS.Bound,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  +hw: {El.Eval.walk(sbody, Nil{}, p_args) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>},
  tb: SS.TermBound(ds, SS.CallTerm(sk, p_args), bd)) ->
  SS.Steps1B(ds, SS.CallTerm(sk, p_args), u, bd):
  ST.st.steps1_of_step(ds, SS.CallTerm(sk, p_args), u, bd, ste.call_step(ds, sk, n, T, sbody, o, p_args, u, hg, hv, hw), tb)

def ste.call_stuck(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  +hw: {El.Eval.walk(sbody, Nil{}, p_args) == None{} : Maybe<Maybe<Bk.Term>>}) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  +ecw = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, SS.CallTerm(sk, p_args)), El.Eval.walk(sbody, Nil{}, p_args), None{},
    ste.cw_eq(ds, sk, n, T, sbody, o, p_args, hg), hw)
  +hst : {El.Eval.step(ds, SS.CallTerm(sk, p_args)) == None{} : Maybe<Bk.Term>} =
    Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, SS.CallTerm(sk, p_args)), El.Eval.call.if(True{}, El.Eval.callWalk(ds, SS.CallTerm(sk, p_args))),
      None{}, ste.step_call(ds, SS.CallTerm(sk, p_args), hv),
      Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => El.Eval.call.if(True{}, z), El.Eval.callWalk(ds, SS.CallTerm(sk, p_args)), None{}, ecw))
  +hvf : {El.Eval.vals(ds, SS.CallTerm(sk, p_args), False{}) == False{} : Bool} =
    Equal.trans(Bool, El.Eval.vals(ds, SS.CallTerm(sk, p_args), False{}), El.Eval.waits(El.Eval.callWalk(ds, SS.CallTerm(sk, p_args))),
      False{}, ste.vals_f(ds, SS.CallTerm(sk, p_args), hv),
      Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), El.Eval.callWalk(ds, SS.CallTerm(sk, p_args)), None{}, ecw))
  (0n, (SS.CallTerm(sk, p_args), ({==}, (hvf, hst))))
