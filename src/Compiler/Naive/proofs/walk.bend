# Naive: the walk of a case tree, with the node where it ends
# ===========================================================
#
# WP is Eval.walk, but it says where the walk stands: so a walk that waits can
# go on with more arguments.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El

type WR is Data:
  # a term that is no node, with its environment and the arguments left
  WR.leaf{u: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, El.Arg>}
  # a node with no argument left
  WR.waits{u: Bk.Term, e: List<&2, Bk.Term>}
  WR.none{}

def WP.if(b: Bool, r: WR) -> WR:
  match b:
    case True{}:
      r
    case False{}:
      WR.none{}

def WP.pick(b: Bool, r: WR, s: WR) -> WR:
  match b:
    case True{}:
      r
    case False{}:
      s

def WP.app(node: Bool, r: WR, u: Bk.Term, e: List<&2, Bk.Term>, ys: List<&2, El.Arg>) -> WR:
  match node:
    case True{}:
      r
    case False{}:
      WR.leaf{u, e, ys}

def WP.end(node: Bool, u: Bk.Term, e: List<&2, Bk.Term>, ys: List<&2, El.Arg>) -> WR:
  match node:
    case True{}:
      match ys:
        case Nil{}:
          WR.waits{u, e}
        case _:
          WR.none{}
    case False{}:
      WR.leaf{u, e, ys}

def WP(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> WR:
  match t xs:
    case Bk.Term.Lam{p, f} Con{El.Arg{q, x}, rest}:
      WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))
    case Bk.Term.Prj{h} Con{El.Arg{q, Bk.Term.Tup{r, a, b}}, rest}:
      WP.if(El.Quan.live(q), WP(h, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}))
    case Bk.Term.Mat{k, h, m} Con{El.Arg{q, Bk.Term.Lab{j}}, rest}:
      WP.if(El.Quan.live(q), WP.pick(Sd.Name.is_eq(j, k), WP(h, e, rest), WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})))
    case Bk.Term.App{q, f, Bk.Term.Var{v}} ys:
      WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, ys}), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys)
    case u ys:
      WP.end(El.Term.takes(u), u, e, ys)

# Eval's walk
# -----------

def ev(w: WR) -> Maybe<Maybe<Bk.Term>>:
  match w:
    case WR.leaf{u, e, xs}:
      Some{Some{El.Term.spine(xs, El.Term.subst(u, e, 0n))}}
    case WR.waits{_, _}:
      Some{None{}}
    case WR.none{}:
      None{}

def ev.if(b: Bool, r: WR) -> {El.Eval.walk.if(b, ev(r)) == ev(WP.if(b, r)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.pick(b: Bool, r: WR, s: WR) -> {El.Eval.walk.pick(b, ev(r), ev(s)) == ev(WP.pick(b, r, s)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.app(b: Bool, r: WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>) ->
  {El.Eval.walk.app(b, ev(r), El.Term.spine(ys, El.Term.subst(u, e, 0n))) == ev(WP.app(b, r, u, e, ys)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def wp.eval(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> {El.Eval.walk(t, e, xs) == ev(WP(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Lam{+p, +f}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(f, Con{x, e}, rest), ev(WP(f, Con{x, e}, rest)), wp.eval(f, Con{x, e}, rest)) :
            {El.Eval.walk.if(El.Quan.binds(p, q, x), _) == ev(WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))) : Maybe<Maybe<Bk.Term>>}
          ev.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest))
    case Bk.Term.Prj{+h}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              +ys = {Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}} : List<&2, El.Arg>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(h, e, ys), ev(WP(h, e, ys)), wp.eval(h, e, ys)) :
                {El.Eval.walk.if(El.Quan.live(q), _) == ev(WP.if(El.Quan.live(q), WP(h, e, ys))) : Maybe<Maybe<Bk.Term>>}
              ev.if(El.Quan.live(q), WP(h, e, ys))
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
    case Bk.Term.Mat{+k, +h, +m}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+j}:
              +ys = {Con{El.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, El.Arg>}
              +b = Sd.Name.is_eq(j, k)
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(h, e, rest), ev(WP(h, e, rest)), wp.eval(h, e, rest)) :
                {El.Eval.walk.if(El.Quan.live(q), El.Eval.walk.pick(b, _, El.Eval.walk(m, e, ys))) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(m, e, ys), ev(WP(m, e, ys)), wp.eval(m, e, ys)) :
                {El.Eval.walk.if(El.Quan.live(q), El.Eval.walk.pick(b, ev(WP(h, e, rest)), _)) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk.pick(b, ev(WP(h, e, rest)), ev(WP(m, e, ys))), ev(WP.pick(b, WP(h, e, rest), WP(m, e, ys))), ev.pick(b, WP(h, e, rest), WP(m, e, ys))) :
                {El.Eval.walk.if(El.Quan.live(q), _) == ev(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))) : Maybe<Maybe<Bk.Term>>}
              ev.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, ys)))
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
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          +ys = {Con{El.Arg{q, El.Env.sub(e, v)}, xs} : List<&2, El.Arg>}
          +u = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(f, e, ys), ev(WP(f, e, ys)), wp.eval(f, e, ys)) :
            {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), _, El.Term.spine(xs, El.Term.subst(u, e, 0n))) == ev(WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, ys), u, e, xs)) : Maybe<Maybe<Bk.Term>>}
          ev.app(El.Term.takes(El.Term.head(f)), WP(f, e, ys), u, e, xs)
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
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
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
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# More arguments
# --------------

def app(xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, app(rest, ys)}

# the walk that ends in w, with ys after its arguments
def cont(w: WR, ys: List<&2, El.Arg>) -> WR:
  match w:
    case WR.leaf{u, e, xs}:
      WR.leaf{u, e, app(xs, ys)}
    case WR.waits{u, e}:
      WP(u, e, ys)
    case WR.none{}:
      WR.none{}

def cont.if(b: Bool, r: WR, -ys: List<&2, El.Arg>) -> {WP.if(b, cont(r, ys)) == cont(WP.if(b, r), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cont.pick(b: Bool, r: WR, s: WR, -ys: List<&2, El.Arg>) -> {WP.pick(b, cont(r, ys), cont(s, ys)) == cont(WP.pick(b, r, s), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cont.app(b: Bool, r: WR, -u: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, El.Arg>, -ys: List<&2, El.Arg>) ->
  {WP.app(b, cont(r, ys), u, e, app(xs, ys)) == cont(WP.app(b, r, u, e, xs), ys) : WR}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def wp.app(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> {WP(t, e, app(xs, ys)) == cont(WP(t, e, xs), ys) : WR}:
  match t:
    case Bk.Term.Lam{+p, +f}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          %Equal.sym(WR, WP(f, Con{x, e}, app(rest, ys)), cont(WP(f, Con{x, e}, rest), ys), wp.app(f, Con{x, e}, rest, ys)) :
            {WP.if(El.Quan.binds(p, q, x), _) == cont(WP.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest)), ys) : WR}
          cont.if(El.Quan.binds(p, q, x), WP(f, Con{x, e}, rest), ys)
    case Bk.Term.Prj{+h}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              +zs = {Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}} : List<&2, El.Arg>}
              %Equal.sym(WR, WP(h, e, app(zs, ys)), cont(WP(h, e, zs), ys), wp.app(h, e, zs, ys)) :
                {WP.if(El.Quan.live(q), _) == cont(WP.if(El.Quan.live(q), WP(h, e, zs)), ys) : WR}
              cont.if(El.Quan.live(q), WP(h, e, zs), ys)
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
    case Bk.Term.Mat{+k, +h, +m}:
      match xs:
        case Nil{}:
          {==}
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+j}:
              +zs = {Con{El.Arg{q, Bk.Term.Lab{j}}, rest} : List<&2, El.Arg>}
              +b = Sd.Name.is_eq(j, k)
              %Equal.sym(WR, WP(h, e, app(rest, ys)), cont(WP(h, e, rest), ys), wp.app(h, e, rest, ys)) :
                {WP.if(El.Quan.live(q), WP.pick(b, _, WP(m, e, app(zs, ys)))) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR}
              %Equal.sym(WR, WP(m, e, app(zs, ys)), cont(WP(m, e, zs), ys), wp.app(m, e, zs, ys)) :
                {WP.if(El.Quan.live(q), WP.pick(b, cont(WP(h, e, rest), ys), _)) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR}
              %Equal.sym(WR, WP.pick(b, cont(WP(h, e, rest), ys), cont(WP(m, e, zs), ys)), cont(WP.pick(b, WP(h, e, rest), WP(m, e, zs)), ys), cont.pick(b, WP(h, e, rest), WP(m, e, zs), ys)) :
                {WP.if(El.Quan.live(q), _) == cont(WP.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs))), ys) : WR}
              cont.if(El.Quan.live(q), WP.pick(b, WP(h, e, rest), WP(m, e, zs)), ys)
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
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          +zs = {Con{El.Arg{q, El.Env.sub(e, v)}, xs} : List<&2, El.Arg>}
          +u = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
          %Equal.sym(WR, WP(f, e, app(zs, ys)), cont(WP(f, e, zs), ys), wp.app(f, e, zs, ys)) :
            {WP.app(El.Term.takes(El.Term.head(f)), _, u, e, app(xs, ys)) == cont(WP.app(El.Term.takes(El.Term.head(f)), WP(f, e, zs), u, e, xs), ys) : WR}
          cont.app(El.Term.takes(El.Term.head(f)), WP(f, e, zs), u, e, xs, ys)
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
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{_, _}:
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
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
