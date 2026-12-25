import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../parts.bend as Pt
import ./run_live_steps.bend as LS
import ./swap_session.bend as SE

# A part of a book runs as the book
# =================================
#
# Claim.part. Eval reads a book only for the body of a name at the head of a call. The terms that a
# run reaches hold only names whose bodies are the same in both books.

# Kept terms
# ----------

def Terms.Kept(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match e:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Sigma<&2, &2, Pt.Term.Kept(t, ds, ps), _ => Terms.Kept(rest, ds, ps)>

def Args.Kept(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Ev.Arg{_, t}, rest}:
      Sigma<&2, &2, Pt.Term.Kept(t, ds, ps), _ => Args.Kept(rest, ds, ps)>

def May.Kept(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match m:
    case Some{t}:
      Pt.Term.Kept(t, ds, ps)
    case None{}:
      Unit

def fst(-A: Data, -B: Data, x: Sigma<&2, &2, A, _ => B>) -> A:
  (a, b) = x
  a

def snd(-A: Data, -B: Data, x: Sigma<&2, &2, A, _ => B>) -> B:
  (a, b) = x
  b

def kept_shift(t: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps), +d: Nat, +c: Nat) -> Pt.Term.Kept(Ev.Term.shift(t, d, c), ds, ps):
  match t:
    case Bk.Term.Var{+z0}:
      Unit{}
    case Bk.Term.Ref{+z0}:
      kt
    case Bk.Term.Ann{+z0, +z1}:
      kept_shift(z0, ds, ps, kt, d, c)
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_shift(z1, ds, ps, k1, d, c), kept_shift(z2, ds, ps, k2, d, 1n+c))
    case Bk.Term.Typ{+z0}:
      Unit{}
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      (kept_shift(z0, ds, ps, k1, d, c), kept_shift(z1, ds, ps, k2, d, c))
    case Bk.Term.All{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Lam{+z0, +z1}:
      kept_shift(z1, ds, ps, kt, d, 1n+c)
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_shift(z1, ds, ps, k1, d, c), kept_shift(z2, ds, ps, k2, d, c))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_shift(z1, ds, ps, k1, d, c), kept_shift(z2, ds, ps, k2, d, c))
    case Bk.Term.Prj{+z0}:
      kept_shift(z0, ds, ps, kt, d, c)
    case Bk.Term.Enu{+z0}:
      Unit{}
    case Bk.Term.Lab{+z0}:
      Unit{}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_shift(z1, ds, ps, k1, d, c), kept_shift(z2, ds, ps, k2, d, c))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_shift(z0, ds, ps, k1, d, c), kept_shift(z2, ds, ps, k2, d, c))

def kept_env(e: List<&2, Bk.Term>, i: Nat, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, ke: Terms.Kept(e, ds, ps)) -> Pt.Term.Kept(Ev.Env.sub(e, i), ds, ps):
  match e:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      match i:
        case 0n:
          (kx, kr) = ke
          kx
        case 1n+j:
          (kx, kr) = ke
          kept_env(rest, j, ds, ps, kr)

def kept_lift.at(b: Bool, +i: Nat, +v: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, kv: Pt.Term.Kept(v, ds, ps)) -> Pt.Term.Kept(Ev.Term.lift.at(b, i, v), ds, ps):
  match b:
    case True{}:
      Unit{}
    case False{}:
      kv

def kept_lift(+e: List<&2, Bk.Term>, d: Nat, +i: Nat, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, ke: Terms.Kept(e, ds, ps)) -> Pt.Term.Kept(Ev.Term.lift(e, d, i), ds, ps):
  match d:
    case 0n:
      kept_env(e, i, ds, ps, ke)
    case 1n++p:
      kept_lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), ds, ps, kept_shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), ds, ps, kept_env(e, Nat.sub(i, 1n+p), ds, ps, ke), 1n+p, 0n))

def kept_subst(t: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps), +e: List<&2, Bk.Term>, +ke: Terms.Kept(e, ds, ps), +d: Nat) -> Pt.Term.Kept(Ev.Term.subst(t, e, d), ds, ps):
  match t:
    case Bk.Term.Var{+z0}:
      kept_lift(e, d, z0, ds, ps, ke)
    case Bk.Term.Ref{+z0}:
      kt
    case Bk.Term.Ann{+z0, +z1}:
      kept_subst(z0, ds, ps, kt, e, ke, d)
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_subst(z1, ds, ps, k1, e, ke, d), kept_subst(z2, ds, ps, k2, e, ke, 1n+d))
    case Bk.Term.Typ{+z0}:
      Unit{}
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      (kept_subst(z0, ds, ps, k1, e, ke, d), kept_subst(z1, ds, ps, k2, e, ke, d))
    case Bk.Term.All{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Lam{+z0, +z1}:
      kept_subst(z1, ds, ps, kt, e, ke, 1n+d)
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_subst(z1, ds, ps, k1, e, ke, d), kept_subst(z2, ds, ps, k2, e, ke, d))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_subst(z1, ds, ps, k1, e, ke, d), kept_subst(z2, ds, ps, k2, e, ke, d))
    case Bk.Term.Prj{+z0}:
      kept_subst(z0, ds, ps, kt, e, ke, d)
    case Bk.Term.Enu{+z0}:
      Unit{}
    case Bk.Term.Lab{+z0}:
      Unit{}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_subst(z1, ds, ps, k1, e, ke, d), kept_subst(z2, ds, ps, k2, e, ke, d))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (kept_subst(z0, ds, ps, k1, e, ke, d), kept_subst(z2, ds, ps, k2, e, ke, d))

def kept_inst(+f: Bk.Term, +x: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, kf: Pt.Term.Kept(f, ds, ps), kx: Pt.Term.Kept(x, ds, ps)) -> Pt.Term.Kept(Ev.Term.inst(f, x), ds, ps):
  kept_subst(f, ds, ps, kf, Con{x, Nil{}}, (kx, Unit{}), 0n)

def kept_spine(xs: List<&2, Ev.Arg>, +t: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, kx: Args.Kept(xs, ds, ps), kt: Pt.Term.Kept(t, ds, ps)) -> Pt.Term.Kept(Ev.Term.spine(xs, t), ds, ps):
  match xs:
    case Nil{}:
      kt
    case Con{Ev.Arg{+q, +x}, +rest}:
      (k1, k2) = kx
      kept_spine(rest, Bk.Term.App{q, t, x}, ds, ps, k2, (kt, k1))

def kept_args(t: Bk.Term, +xs: List<&2, Ev.Arg>, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps), kx: Args.Kept(xs, ds, ps)) -> Args.Kept(Ev.Term.args(t, xs), ds, ps):
  match t:
    case Bk.Term.Var{+z0}:
      kx
    case Bk.Term.Ref{+z0}:
      kx
    case Bk.Term.Ann{+z0, +z1}:
      kx
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kx
    case Bk.Term.Typ{+z0}:
      kx
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      kx
    case Bk.Term.All{+z0, +z1, +z2}:
      kx
    case Bk.Term.Lam{+z0, +z1}:
      kx
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kept_args(z1, Con{Ev.Arg{z0, z2}, xs}, ds, ps, k1, (k2, kx))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      kx
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kx
    case Bk.Term.Prj{+z0}:
      kx
    case Bk.Term.Enu{+z0}:
      kx
    case Bk.Term.Lab{+z0}:
      kx
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kx
    case Bk.Term.Efq{}:
      kx
    case Bk.Term.Eql{+z0, +z1, +z2}:
      kx
    case Bk.Term.Rfl{}:
      kx
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kx

def kept_head(t: Bk.Term, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps)) -> Pt.Term.Kept(Ev.Term.head(t), ds, ps):
  match t:
    case Bk.Term.Var{+z0}:
      kt
    case Bk.Term.Ref{+z0}:
      kt
    case Bk.Term.Ann{+z0, +z1}:
      kt
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (k1, k2)
    case Bk.Term.Typ{+z0}:
      kt
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      (k1, k2)
    case Bk.Term.All{+z0, +z1, +z2}:
      kt
    case Bk.Term.Lam{+z0, +z1}:
      kt
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      kept_head(z1, ds, ps, k1)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      kt
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (k1, k2)
    case Bk.Term.Prj{+z0}:
      kt
    case Bk.Term.Enu{+z0}:
      kt
    case Bk.Term.Lab{+z0}:
      kt
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (k1, k2)
    case Bk.Term.Efq{}:
      kt
    case Bk.Term.Eql{+z0, +z1, +z2}:
      kt
    case Bk.Term.Rfl{}:
      kt
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      (k1, k2)

# The same reads
# --------------

def walk_body(b: Maybe<Bk.Term>, xs: List<&2, Ev.Arg>) -> Maybe<Maybe<Bk.Term>>:
  match b:
    case Some{+v}:
      Ev.Eval.walk(v, Nil{}, xs)
    case None{}:
      None{}

def walk_def(m: Maybe<Bk.Def>, -xs: List<&2, Ev.Arg>) -> {Ev.Eval.callWalk.def(m, xs) == walk_body(Pt.Def.body(m), xs) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{Bk.Def{_, _, _, _}}:
      {==}
    case None{}:
      {==}

def same_head(h: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, kt: Pt.Term.Kept(h, ds, ps), -xs: List<&2, Ev.Arg>) -> {Ev.Eval.callWalk.head(ds, h, xs) == Ev.Eval.callWalk.head(ps, h, xs) : Maybe<Maybe<Bk.Term>>}:
  match h:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, Ev.Eval.callWalk.def(Ev.Book.get(ds, z0), xs), walk_body(Pt.Def.body(Ev.Book.get(ds, z0)), xs), walk_def(Ev.Book.get(ds, z0), xs)) : {_ == Ev.Eval.callWalk.def(Ev.Book.get(ps, z0), xs) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, Ev.Eval.callWalk.def(Ev.Book.get(ps, z0), xs), walk_body(Pt.Def.body(Ev.Book.get(ps, z0)), xs), walk_def(Ev.Book.get(ps, z0), xs)) : {walk_body(Pt.Def.body(Ev.Book.get(ds, z0)), xs) == _ : Maybe<Maybe<Bk.Term>>}
      %kt : {walk_body(Pt.Def.body(Ev.Book.get(ds, z0)), xs) == walk_body(_, xs) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      {==}

def same_walk(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, kt: Pt.Term.Kept(t, ds, ps)) -> {Ev.Eval.callWalk(ds, t) == Ev.Eval.callWalk(ps, t) : Maybe<Maybe<Bk.Term>>}:
  same_head(Ev.Term.head(t), ds, ps, kept_head(t, ds, ps, kt), Ev.Term.args(t, Nil{}))

def same_vals(t: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps), a: Bool) -> {Ev.Eval.vals(ds, t, a) == Ev.Eval.vals(ps, t, a) : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      %same_walk(Bk.Term.Ref{z0}, ds, ps, kt) : {Ev.Eval.vals.ref(a, Ev.Eval.callWalk(ds, Bk.Term.Ref{z0})) == Ev.Eval.vals.ref(a, _) : Bool}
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
      (+k1, +k2) = kt
      %same_vals(z1, ds, ps, k1, True{}) : {Ev.Eval.vals.app(a, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})) == Ev.Eval.vals.app(a, Bool.and(_, Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ps, z2, False{}))), Ev.Eval.callWalk(ps, Bk.Term.App{z0, z1, z2})) : Bool}
      %same_vals(z2, ds, ps, k2, False{}) : {Ev.Eval.vals.app(a, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})) == Ev.Eval.vals.app(a, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), _)), Ev.Eval.callWalk(ps, Bk.Term.App{z0, z1, z2})) : Bool}
      %same_walk(Bk.Term.App{z0, z1, z2}, ds, ps, (k1, k2)) : {Ev.Eval.vals.app(a, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})) == Ev.Eval.vals.app(a, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), _) : Bool}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      match a:
        case True{}:
          {==}
        case False{}:
          %same_vals(z1, ds, ps, k1, False{}) : {Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Ev.Eval.vals(ds, z2, False{})) == Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), _), Ev.Eval.vals(ps, z2, False{})) : Bool}
          %same_vals(z2, ds, ps, k2, False{}) : {Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Ev.Eval.vals(ds, z2, False{})) == Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), _) : Bool}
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

def same_call(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps)) -> {Ev.Eval.call(ds, t) == Ev.Eval.call(ps, t) : Maybe<Bk.Term>}:
  %same_vals(t, ds, ps, kt, True{}) : {Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t)) == Ev.Eval.call.if(_, Ev.Eval.callWalk(ps, t)) : Maybe<Bk.Term>}
  %same_walk(t, ds, ps, kt) : {Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t)) == Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def same_redex(+q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, kf: Pt.Term.Kept(f, ds, ps), kx: Pt.Term.Kept(x, ds, ps)) -> {Ev.Eval.redex(ds, q, f, x) == Ev.Eval.redex(ps, q, f, x) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Var{+z0}:
      same_call(Bk.Term.App{q, Bk.Term.Var{z0}, x}, ds, ps, (kf, kx))
    case Bk.Term.Ref{+z0}:
      same_call(Bk.Term.App{q, Bk.Term.Ref{z0}, x}, ds, ps, (kf, kx))
    case Bk.Term.Ann{+z0, +z1}:
      same_call(Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x}, ds, ps, (kf, kx))
    case Bk.Term.Let{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Typ{+z0}:
      same_call(Bk.Term.App{q, Bk.Term.Typ{z0}, x}, ds, ps, (kf, kx))
    case Bk.Term.Min{+z0, +z1}:
      same_call(Bk.Term.App{q, Bk.Term.Min{z0, z1}, x}, ds, ps, (kf, kx))
    case Bk.Term.All{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Prj{+z0}:
      match x:
        case Bk.Term.Var{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Var{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Ref{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ref{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Ann{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ann{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.Let{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Let{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Typ{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Typ{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Min{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Min{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.All{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.All{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Lam{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lam{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.App{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.App{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Sig{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Sig{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Tup{+y0, +y1, +y2}:
          {==}
        case Bk.Term.Prj{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Prj{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Enu{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Enu{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Lab{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lab{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Mat{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Mat{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Efq{}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Efq{}}, ds, ps, (kf, kx))
        case Bk.Term.Eql{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Eql{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Rfl{}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rfl{}}, ds, ps, (kf, kx))
        case Bk.Term.Rwt{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rwt{y0, y1, y2}}, ds, ps, (kf, kx))
    case Bk.Term.Enu{+z0}:
      same_call(Bk.Term.App{q, Bk.Term.Enu{z0}, x}, ds, ps, (kf, kx))
    case Bk.Term.Lab{+z0}:
      same_call(Bk.Term.App{q, Bk.Term.Lab{z0}, x}, ds, ps, (kf, kx))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match x:
        case Bk.Term.Var{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Var{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Ref{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ref{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Ann{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ann{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.Let{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Let{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Typ{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Typ{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Min{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Min{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.All{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.All{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Lam{+y0, +y1}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lam{y0, y1}}, ds, ps, (kf, kx))
        case Bk.Term.App{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.App{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Sig{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Sig{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Tup{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Tup{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Prj{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Prj{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Enu{+y0}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Enu{y0}}, ds, ps, (kf, kx))
        case Bk.Term.Lab{+y0}:
          {==}
        case Bk.Term.Mat{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Mat{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Efq{}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Efq{}}, ds, ps, (kf, kx))
        case Bk.Term.Eql{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Eql{y0, y1, y2}}, ds, ps, (kf, kx))
        case Bk.Term.Rfl{}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rfl{}}, ds, ps, (kf, kx))
        case Bk.Term.Rwt{+y0, +y1, +y2}:
          same_call(Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rwt{y0, y1, y2}}, ds, ps, (kf, kx))
    case Bk.Term.Efq{}:
      same_call(Bk.Term.App{q, Bk.Term.Efq{}, x}, ds, ps, (kf, kx))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x}, ds, ps, (kf, kx))
    case Bk.Term.Rfl{}:
      same_call(Bk.Term.App{q, Bk.Term.Rfl{}, x}, ds, ps, (kf, kx))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      same_call(Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x}, ds, ps, (kf, kx))

def same_step(t: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +kt: Pt.Term.Kept(t, ds, ps)) -> {Ev.Eval.step(ds, t) == Ev.Eval.step(ps, t) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      same_call(Bk.Term.Ref{z0}, ds, ps, kt)
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      %same_step(z1, ds, ps, k1) : {Ev.Eval.step.let(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, z1, z2, Ev.Quan.live(z0), _, Ev.Eval.vals(ps, z1, False{}), Ev.Quan.fits(z0, z1)) : Maybe<Bk.Term>}
      %same_vals(z1, ds, ps, k1, False{}) : {Ev.Eval.step.let(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), _, Ev.Quan.fits(z0, z1)) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      (+k1, +k2) = kt
      %same_step(z0, ds, ps, k1) : {Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1)) == Ev.Eval.step.min(z0, z1, _, Ev.Eval.vals(ps, z0, False{}), Ev.Eval.step(ps, z1), Ev.Eval.vals(ps, z1, False{}), Ev.Eval.meet(z0, z1)) : Maybe<Bk.Term>}
      %same_vals(z0, ds, ps, k1, False{}) : {Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1)) == Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), _, Ev.Eval.step(ps, z1), Ev.Eval.vals(ps, z1, False{}), Ev.Eval.meet(z0, z1)) : Maybe<Bk.Term>}
      %same_step(z1, ds, ps, k2) : {Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1)) == Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), _, Ev.Eval.vals(ps, z1, False{}), Ev.Eval.meet(z0, z1)) : Maybe<Bk.Term>}
      %same_vals(z1, ds, ps, k2, False{}) : {Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1)) == Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), _, Ev.Eval.meet(z0, z1)) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      %same_step(z1, ds, ps, k1) : {Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2)) == Ev.Eval.step.app(z0, z1, z2, _, Ev.Eval.vals(ps, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ps, z2), Ev.Eval.vals(ps, z2, False{}), Ev.Eval.redex(ps, z0, z1, z2)) : Maybe<Bk.Term>}
      %same_vals(z1, ds, ps, k1, False{}) : {Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2)) == Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), _, Ev.Quan.live(z0), Ev.Eval.step(ps, z2), Ev.Eval.vals(ps, z2, False{}), Ev.Eval.redex(ps, z0, z1, z2)) : Maybe<Bk.Term>}
      %same_step(z2, ds, ps, k2) : {Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2)) == Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), _, Ev.Eval.vals(ps, z2, False{}), Ev.Eval.redex(ps, z0, z1, z2)) : Maybe<Bk.Term>}
      %same_vals(z2, ds, ps, k2, False{}) : {Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2)) == Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), _, Ev.Eval.redex(ps, z0, z1, z2)) : Maybe<Bk.Term>}
      %same_redex(z0, z1, z2, ds, ps, k1, k2) : {Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2)) == Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      (+k1, +k2) = kt
      %same_step(z1, ds, ps, k1) : {Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2)) == Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), _, Ev.Eval.vals(ps, z1, False{}), Ev.Eval.step(ps, z2)) : Maybe<Bk.Term>}
      %same_vals(z1, ds, ps, k1, False{}) : {Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2)) == Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), _, Ev.Eval.step(ps, z2)) : Maybe<Bk.Term>}
      %same_step(z2, ds, ps, k2) : {Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2)) == Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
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
      (+k1, +k2) = kt
      %same_step(z0, ds, ps, k1) : {Ev.Eval.step.rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(z0, z1, z2, _, Ev.Eval.vals(ps, z0, False{})) : Maybe<Bk.Term>}
      %same_vals(z0, ds, ps, k1, False{}) : {Ev.Eval.step.rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(z0, z1, z2, Ev.Eval.step(ds, z0), _) : Maybe<Bk.Term>}
      {==}

# Kept through a step
# -------------------

def body_kept.if(b: Bool, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -n1: List<&2, Word(8n)>, -T1: Bk.Term, -v1: Bk.Term, -o1: Bool, -r: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, h: {Ev.Book.get.if(b, Bk.Def{n1, T1, v1, o1}, r) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, kv: Pt.Term.Kept(v1, ds, ps), rec: {r == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Pt.Term.Kept(v, ds, ps)) -> Pt.Term.Kept(v, ds, ps):
  match b:
    case True{}:
      %h : May.Kept(Pt.Def.body(_), ds, ps)
      kv
    case False{}:
      rec(h)

def body_kept(rest: List<&2, Bk.Def>, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, kr: Pt.Defs.Kept(rest, ds, ps), +k: List<&2, Word(8n)>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, h: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Pt.Term.Kept(v, ds, ps):
  match rest:
    case Nil{}:
      Empty.absurd(Pt.Term.Kept(v, ds, ps), (%h : LS.Stepped(Pt.Def.body(_)); Unit{}))
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +tail}:
      (kv, kt) = kr
      body_kept.if(Sd.Name.is_eq(n1, k), ds, ps, n1, T1, v1, o1, Ev.Book.get(tail, k), n, T, v, o, h, kv, (g => body_kept(tail, ds, ps, kt, k, n, T, v, o, g)))

def kept_walk(-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -t: Bk.Term, -e: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term, w: LS.Walk<t, e, xs, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}, +E1: List<&2, Bk.Term>, +e2: {e == E1 : List<&2, Bk.Term>}, +xs1: List<&2, Ev.Arg>, +e3: {xs == xs1 : List<&2, Ev.Arg>}, +kt: Pt.Term.Kept(t1, ds, ps), +ke: Terms.Kept(E1, ds, ps), +kx: Args.Kept(xs1, ds, ps)) -> Pt.Term.Kept(u, ds, ps):
  match w:
    case LS.Walk.lam{+p, +f, +q, +x, +rest, hb, w, et, ex}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Lam{p, f}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Lam{p, f}, ds, ps)}
      +b = {(%Equal.trans(List<&2, Ev.Arg>, xs1, xs, Con{Ev.Arg{q, x}, rest}, Equal.sym(List<&2, Ev.Arg>, xs, xs1, e3), ex) : Args.Kept(_, ds, ps); kx) : Args.Kept(Con{Ev.Arg{q, x}, rest}, ds, ps)}
      +kx1 = {fst(Pt.Term.Kept(x, ds, ps), Args.Kept(rest, ds, ps), b) : Pt.Term.Kept(x, ds, ps)}
      +kr = {snd(Pt.Term.Kept(x, ds, ps), Args.Kept(rest, ds, ps), b) : Args.Kept(rest, ds, ps)}
      kept_walk(ds, ps, f, Con{x, e}, rest, u, w, f, {==}, Con{x, E1}, (%e2 : {Con{x, e} == Con{x, _} : List<&2, Bk.Term>}; {==}), rest, {==}, a, (kx1, ke), kr)
    case LS.Walk.prj{+h, +q, +r, +a0, +b0, +rest, hq, w, et, ex}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Prj{h}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Prj{h}, ds, ps)}
      +b = {(%Equal.trans(List<&2, Ev.Arg>, xs1, xs, Con{Ev.Arg{q, Bk.Term.Tup{r, a0, b0}}, rest}, Equal.sym(List<&2, Ev.Arg>, xs, xs1, e3), ex) : Args.Kept(_, ds, ps); kx) : Args.Kept(Con{Ev.Arg{q, Bk.Term.Tup{r, a0, b0}}, rest}, ds, ps)}
      +kab = {fst(Pt.Term.Kept(Bk.Term.Tup{r, a0, b0}, ds, ps), Args.Kept(rest, ds, ps), b) : Pt.Term.Kept(Bk.Term.Tup{r, a0, b0}, ds, ps)}
      +kr = {snd(Pt.Term.Kept(Bk.Term.Tup{r, a0, b0}, ds, ps), Args.Kept(rest, ds, ps), b) : Args.Kept(rest, ds, ps)}
      +ka = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b0, ds, ps), kab) : Pt.Term.Kept(a0, ds, ps)}
      +kb = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b0, ds, ps), kab) : Pt.Term.Kept(b0, ds, ps)}
      kept_walk(ds, ps, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a0}, Con{Ev.Arg{q, b0}, rest}}, u, w, h, {==}, E1, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a0}, Con{Ev.Arg{q, b0}, rest}}, {==}, a, ke, (ka, (kb, kr)))
    case LS.Walk.hit{+k, +h, +m, +q, +rest, hq, w, et, ex}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps)}
      +b = {(%Equal.trans(List<&2, Ev.Arg>, xs1, xs, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, Equal.sym(List<&2, Ev.Arg>, xs, xs1, e3), ex) : Args.Kept(_, ds, ps); kx) : Args.Kept(Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ds, ps)}
      +kh = {fst(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), a) : Pt.Term.Kept(h, ds, ps)}
      +km = {snd(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), a) : Pt.Term.Kept(m, ds, ps)}
      +kl = {fst(Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps), Args.Kept(rest, ds, ps), b) : Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps)}
      +kr = {snd(Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps), Args.Kept(rest, ds, ps), b) : Args.Kept(rest, ds, ps)}
      kept_walk(ds, ps, h, e, rest, u, w, h, {==}, E1, e2, rest, {==}, kh, ke, kr)
    case LS.Walk.miss{+k, +h, +m, +q, +j, +rest, hj, hq, w, et, ex}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps)}
      +b = {(%Equal.trans(List<&2, Ev.Arg>, xs1, xs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, Equal.sym(List<&2, Ev.Arg>, xs, xs1, e3), ex) : Args.Kept(_, ds, ps); kx) : Args.Kept(Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ds, ps)}
      +kh = {fst(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), a) : Pt.Term.Kept(h, ds, ps)}
      +km = {snd(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), a) : Pt.Term.Kept(m, ds, ps)}
      kept_walk(ds, ps, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, m, {==}, E1, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==}, km, ke, b)
    case LS.Walk.app{+q, +f, +v, hn, w, et}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, Bk.Term.Var{v}}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, f, Bk.Term.Var{v}}, ds, ps)}
      +kf = {fst(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(Bk.Term.Var{v}, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      +kv = {snd(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(Bk.Term.Var{v}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Var{v}, ds, ps)}
      kept_walk(ds, ps, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs}, u, w, f, {==}, E1, e2, Con{Ev.Arg{q, Ev.Env.sub(E1, v)}, xs1},
        (%e2 : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs1} : List<&2, Ev.Arg>}; %e3 : {Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(e, v)}, _} : List<&2, Ev.Arg>}; {==}),
        kf, ke, (kept_env(E1, v, ds, ps, ke), kx))
    case LS.Walk.done{hn, eu}:
      %Equal.sym(Bk.Term, u, Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), eu) : Pt.Term.Kept(_, ds, ps)
      %Equal.sym(List<&2, Ev.Arg>, xs, xs1, e3) : Pt.Term.Kept(Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), ds, ps)
      %Equal.sym(List<&2, Bk.Term>, e, E1, e2) : Pt.Term.Kept(Ev.Term.spine(xs1, Ev.Term.subst(t, _, 0n)), ds, ps)
      %Equal.sym(Bk.Term, t, t1, e1) : Pt.Term.Kept(Ev.Term.spine(xs1, Ev.Term.subst(_, E1, 0n)), ds, ps)
      kept_spine(xs1, Ev.Term.subst(t1, E1, 0n), ds, ps, kx, kept_subst(t1, ds, ps, kt, E1, ke, 0n))

def kept_step(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Defs.Kept(ps, ds, ps), -t: Bk.Term, -u: Bk.Term, s: LS.Step<ps, t, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}, +kt: Pt.Term.Kept(t1, ds, ps)) -> Pt.Term.Kept(u, ds, ps):
  match s:
    case LS.Step.ann{+x, +T, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Ann{x, T}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Ann{x, T}, ds, ps)}
      %Equal.sym(Bk.Term, u, x, eu) : Pt.Term.Kept(_, ds, ps)
      a
    case LS.Step.app_f{+q, +f, +g, +x, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, x}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, f, x}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, g, x}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(x, ds, ps)}
      (kept_step(ds, ps, part, f, g, s, f, {==}, k1), k2)
    case LS.Step.app_x{+q, +f, +x, +y, vf, hq, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, x}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, f, x}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(f, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(x, ds, ps)}
      (k1, kept_step(ds, ps, part, x, y, s, x, {==}, k2))
    case LS.Step.let_v{+q, +v, +w, +f, hq, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Let{q, v, f}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Let{q, v, f}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(v, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(v, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(v, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      (kept_step(ds, ps, part, v, w, s, v, {==}, k1), k2)
    case LS.Step.tup_a{+q, +a0, +c, +b, hq, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Tup{q, a0, b}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Tup{q, a0, b}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(a0, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(b, ds, ps)}
      (kept_step(ds, ps, part, a0, c, s, a0, {==}, k1), k2)
    case LS.Step.tup_b{+q, +a0, +b, +c, va, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Tup{q, a0, b}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Tup{q, a0, b}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a0, c}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(a0, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(b, ds, ps)}
      (k1, kept_step(ds, ps, part, b, c, s, b, {==}, k2))
    case LS.Step.rwt{+e, +c, +Q, +f, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Rwt{e, Q, f}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Rwt{e, Q, f}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{c, Q, f}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(e, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(e, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(e, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      (kept_step(ds, ps, part, e, c, s, e, {==}, k1), k2)
    case LS.Step.min_a{+a0, +c, +b, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Min{a0, b}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Min{a0, b}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{c, b}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(a0, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(b, ds, ps)}
      (kept_step(ds, ps, part, a0, c, s, a0, {==}, k1), k2)
    case LS.Step.min_b{+a0, +b, +c, va, s, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Min{a0, b}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Min{a0, b}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a0, c}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(a0, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), a) : Pt.Term.Kept(b, ds, ps)}
      (k1, kept_step(ds, ps, part, b, c, s, b, {==}, k2))
    case LS.Step.beta{+p, +f, +q, +x, vx, hb, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, ps)}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(Bk.Term.Lam{p, f}, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(Bk.Term.Lam{p, f}, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(Bk.Term.Lam{p, f}, ds, ps), Pt.Term.Kept(x, ds, ps), a) : Pt.Term.Kept(x, ds, ps)}
      kept_inst(f, x, ds, ps, k1, k2)
    case LS.Step.split{+h, +q, +r, +a0, +b, vx, hq, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a0, b}}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a0, b}}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a0}, b}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(Bk.Term.Prj{h}, ds, ps), Pt.Term.Kept(Bk.Term.Tup{r, a0, b}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Prj{h}, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(Bk.Term.Prj{h}, ds, ps), Pt.Term.Kept(Bk.Term.Tup{r, a0, b}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Tup{r, a0, b}, ds, ps)}
      +ka = {fst(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), k2) : Pt.Term.Kept(a0, ds, ps)}
      +kb = {snd(Pt.Term.Kept(a0, ds, ps), Pt.Term.Kept(b, ds, ps), k2) : Pt.Term.Kept(b, ds, ps)}
      ((k1, ka), kb)
    case LS.Step.hit{+k, +h, +m, +q, hq, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ds, ps)}
      %Equal.sym(Bk.Term, u, h, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps), Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps), Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Lab{k}, ds, ps)}
      +kh = {fst(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), k1) : Pt.Term.Kept(h, ds, ps)}
      +km = {snd(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), k1) : Pt.Term.Kept(m, ds, ps)}
      kh
    case LS.Step.miss{+k, +h, +m, +q, +j, hj, hq, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ds, ps)}
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps), Pt.Term.Kept(Bk.Term.Lab{j}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(Bk.Term.Mat{k, h, m}, ds, ps), Pt.Term.Kept(Bk.Term.Lab{j}, ds, ps), a) : Pt.Term.Kept(Bk.Term.Lab{j}, ds, ps)}
      +kh = {fst(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), k1) : Pt.Term.Kept(h, ds, ps)}
      +km = {snd(Pt.Term.Kept(h, ds, ps), Pt.Term.Kept(m, ds, ps), k1) : Pt.Term.Kept(m, ds, ps)}
      (km, k2)
    case LS.Step.call{+k, +n, +T, +v, +o, hh, hd, va, w}:
      kept_walk(ds, ps, v, Nil{}, Ev.Term.args(t, Nil{}), u, w, v, {==}, Nil{}, {==}, Ev.Term.args(t1, Nil{}), (%e1 : {Ev.Term.args(t, Nil{}) == Ev.Term.args(_, Nil{}) : List<&2, Ev.Arg>}; {==}), body_kept(ps, ds, ps, part, k, n, T, v, o, hd), Unit{}, kept_args(t1, Nil{}, ds, ps, kt, Unit{}))
    case LS.Step.unlet{+q, +v, +f, vv, hf, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Let{q, v, f}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Let{q, v, f}, ds, ps)}
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, v), eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(v, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(v, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(v, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      kept_inst(f, v, ds, ps, k2, k1)
    case LS.Step.cast{+Q, +f, et, eu}:
      +a = {(%Equal.trans(Bk.Term, t1, t, Bk.Term.Rwt{Bk.Term.Rfl{}, Q, f}, Equal.sym(Bk.Term, t, t1, e1), et) : Pt.Term.Kept(_, ds, ps); kt) : Pt.Term.Kept(Bk.Term.Rwt{Bk.Term.Rfl{}, Q, f}, ds, ps)}
      %Equal.sym(Bk.Term, u, f, eu) : Pt.Term.Kept(_, ds, ps)
      +k1 = {fst(Pt.Term.Kept(Bk.Term.Rfl{}, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(Bk.Term.Rfl{}, ds, ps)}
      +k2 = {snd(Pt.Term.Kept(Bk.Term.Rfl{}, ds, ps), Pt.Term.Kept(f, ds, ps), a) : Pt.Term.Kept(f, ds, ps)}
      k2
    case LS.Step.meet{+i, +j, +p, +q, hi, hj, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, eu) : Pt.Term.Kept(_, ds, ps)
      Unit{}

def kept_next(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Defs.Kept(ps, ds, ps), +t: Bk.Term, +kt: Pt.Term.Kept(t, ds, ps), h: {Ev.Eval.step(ps, t) == m : Maybe<Bk.Term>}) -> May.Kept(m, ds, ps):
  match m:
    case None{}:
      Unit{}
    case Some{+u}:
      kept_step(ds, ps, part, t, u, LS.step_rel(ps, t, u, h), t, {==}, kt)

# Runs
# ----

type Run<-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -a: Maybe<Bk.Term>, -b: Maybe<Bk.Term>> is Data:
  Run{e: {a == b : Maybe<Bk.Term>}, k: May.Kept(b, ds, ps)}

def run(n: Nat, m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Defs.Kept(ps, ds, ps), +km: May.Kept(m, ds, ps)) -> Run<ds, ps, Ev.Eval.run(n, ds, m), Ev.Eval.run(n, ps, m)>:
  match n:
    case 0n:
      Run{{==}, km}
    case 1n+p:
      match m:
        case None{}:
          Run{{==}, Unit{}}
        case Some{+t}:
          %Equal.sym(Maybe<Bk.Term>, Ev.Eval.step(ds, t), Ev.Eval.step(ps, t), same_step(t, ds, ps, km)) : Run<ds, ps, Ev.Eval.run(p, ds, _), Ev.Eval.run(p, ps, Ev.Eval.step(ps, t))>
          run(p, Ev.Eval.step(ps, t), ds, ps, part, kept_next(Ev.Eval.step(ps, t), ds, ps, part, t, km, {==}))

def same_result.at(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, km: May.Kept(m, ds, ps)) -> {Pg.Program.result(ds, m) == Pg.Program.result(ps, m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      {==}
    case Some{+v}:
      %same_vals(v, ds, ps, km, False{}) : {Pg.Program.result.if(Ev.Eval.vals(ds, v, False{}), v) == Pg.Program.result.if(_, v) : Maybe<&2, List<&2, Word(8n)>>}
      {==}

def same_result(-m1: Maybe<Bk.Term>, m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, r: Run<ds, ps, m1, m>) -> {Pg.Program.result(ds, m1) == Pg.Program.result(ps, m) : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Run{e, k}:
      %Equal.sym(Maybe<Bk.Term>, m1, m, e) : {Pg.Program.result(ds, _) == Pg.Program.result(ps, m) : Maybe<&2, List<&2, Word(8n)>>}
      same_result.at(m, ds, ps, k)

# Turns
# -----

def Step.Kept(s: Maybe<&2, Ss.Session.Step>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match s:
    case Some{Ss.Session.Step.do{_, k}}:
      Pt.Term.Kept(k, ds, ps)
    case _:
      Unit

def do_k(-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -rq: Bk.Term, -k: Bk.Term, kv: Pt.Term.Kept(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, ds, ps)) -> Pt.Term.Kept(k, ds, ps):
  (k1, r) = kv
  (k2, s) = r
  (k3, u) = s
  k3

def kept_do(-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +v: Bk.Term, kv: Pt.Term.Kept(v, ds, ps), -req: List<&2, Word(8n)>, -k: Bk.Term, x: SE.IsDo<v, req, k>) -> Pt.Term.Kept(k, ds, ps):
  match x:
    case SE.IsDo{+rq, e, _}:
      do_k(ds, ps, rq, k, (%e : Pt.Term.Kept(_, ds, ps); kv))

def kept_unstep(s: Maybe<&2, Ss.Session.Step>, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +v: Bk.Term, kv: Pt.Term.Kept(v, ds, ps), h: {Ss.Session.unstep(v) == s : Maybe<&2, Ss.Session.Step>}) -> Step.Kept(s, ds, ps):
  match s:
    case None{}:
      Unit{}
    case Some{Ss.Session.Step.halt{+x}}:
      Unit{}
    case Some{Ss.Session.Step.do{+req, +k}}:
      kept_do(ds, ps, v, kv, req, k, SE.do.of(Pg.Program.unbytes(v), v, req, k, h))

type Next<-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -a: Maybe<&2, Ss.Session.Step>, -b: Maybe<&2, Ss.Session.Step>> is Data:
  Next{e: {a == b : Maybe<&2, Ss.Session.Step>}, k: Step.Kept(b, ds, ps)}

def next.if(b: Bool, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, +v: Bk.Term, kv: Pt.Term.Kept(v, ds, ps)) -> Step.Kept(Ss.Session.step_of.if(b, v), ds, ps):
  match b:
    case True{}:
      kept_unstep(Ss.Session.unstep(v), ds, ps, v, kv, {==})
    case False{}:
      Unit{}

def next.at(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +km: May.Kept(m, ds, ps)) -> Next<ds, ps, Ss.Session.step_of(ds, m), Ss.Session.step_of(ps, m)>:
  match m:
    case None{}:
      Next{{==}, Unit{}}
    case Some{+v}:
      Next{(%same_vals(v, ds, ps, km, False{}) : {Ss.Session.step_of.if(Ev.Eval.vals(ds, v, False{}), v) == Ss.Session.step_of.if(_, v) : Maybe<&2, Ss.Session.Step>}; {==}), next.if(Ev.Eval.vals(ps, v, False{}), ds, ps, v, km)}

def next(-m1: Maybe<Bk.Term>, m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, r: Run<ds, ps, m1, m>) -> Next<ds, ps, Ss.Session.step_of(ds, m1), Ss.Session.step_of(ps, m)>:
  match r:
    case Run{e, k}:
      %Equal.sym(Maybe<Bk.Term>, m1, m, e) : Next<ds, ps, Ss.Session.step_of(ds, _), Ss.Session.step_of(ps, m)>
      next.at(m, ds, ps, k)

def kept_bit(b: Bool, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>) -> Pt.Term.Kept(Pg.Program.bit(b), ds, ps):
  match b:
    case True{}:
      (Unit{}, Unit{})
    case False{}:
      (Unit{}, Unit{})

def kept_word(n: Nat, w: Word(n), -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>) -> Pt.Term.Kept(Pg.Program.word(n, w), ds, ps):
  match n:
    case 0n:
      (Unit{}, Unit{})
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          (Unit{}, (kept_bit(b, ds, ps), (kept_word(p, t, ds, ps), Unit{})))

def kept_bytes(i: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>) -> Pt.Term.Kept(Pg.Program.bytes(i), ds, ps):
  match i:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+w, +rest}:
      (Unit{}, (kept_word(8n, w, ds, ps), (kept_bytes(rest, ds, ps), Unit{})))

def same_turns(-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -rest: List<&2, List<&2, Word(8n)>>, -req: List<&2, Word(8n)>, -ns: List<&2, Nat>, -a: Maybe<&2, Ss.Session.Step>, +b: Maybe<&2, Ss.Session.Step>, x: Next<ds, ps, a, b>, f: @+s: Maybe<&2, Ss.Session.Step> -> @+q: Step.Kept(s, ds, ps) -> {Ss.Session.gives.turn(ds, rest, s, ns) == Ss.Session.gives.turn(ps, rest, s, ns) : Maybe<&2, Ss.Session.Trace>}) -> {Ss.Session.trace.cons(req, Ss.Session.gives.turn(ds, rest, a, ns)) == Ss.Session.trace.cons(req, Ss.Session.gives.turn(ps, rest, b, ns)) : Maybe<&2, Ss.Session.Trace>}:
  match x:
    case Next{e, +k}:
      %Equal.sym(Maybe<&2, Ss.Session.Step>, a, b, e) : {Ss.Session.trace.cons(req, Ss.Session.gives.turn(ds, rest, _, ns)) == Ss.Session.trace.cons(req, Ss.Session.gives.turn(ps, rest, b, ns)) : Maybe<&2, Ss.Session.Trace>}
      %f(b, k) : {Ss.Session.trace.cons(req, Ss.Session.gives.turn(ds, rest, b, ns)) == Ss.Session.trace.cons(req, _) : Maybe<&2, Ss.Session.Trace>}
      {==}

def same_turn(as: List<&2, List<&2, Word(8n)>>, st: Maybe<&2, Ss.Session.Step>, ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Defs.Kept(ps, ds, ps), +ks: Step.Kept(st, ds, ps)) -> {Ss.Session.gives.turn(ds, as, st, ns) == Ss.Session.gives.turn(ps, as, st, ns) : Maybe<&2, Ss.Session.Trace>}:
  match as:
    case Nil{}:
      match st:
        case None{}:
          {==}
        case Some{Ss.Session.Step.halt{+x}}:
          {==}
        case Some{Ss.Session.Step.do{+req, +k}}:
          {==}
    case Con{+r, +rest}:
      match st:
        case None{}:
          {==}
        case Some{Ss.Session.Step.halt{+x}}:
          {==}
        case Some{Ss.Session.Step.do{+req, +k}}:
          match ns:
            case Nil{}:
              {==}
            case Con{+n, +ns2}:
              +t = {Ss.Session.resume(k, r) : Bk.Term}
              +rn = {run(n, Some{t}, ds, ps, part, (ks, kept_bytes(r, ds, ps))) : Run<ds, ps, Ev.Eval.steps(n, ds, t), Ev.Eval.steps(n, ps, t)>}
              same_turns(ds, ps, rest, req, ns2, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), Ss.Session.step_of(ps, Ev.Eval.steps(n, ps, t)), next(Ev.Eval.steps(n, ds, t), Ev.Eval.steps(n, ps, t), ds, ps, rn), (s => q => same_turn(rest, s, ns2, ds, ps, part, q)))

def same_first(-ds: List<&2, Bk.Def>, -ps: List<&2, Bk.Def>, -as: List<&2, List<&2, Word(8n)>>, -ns: List<&2, Nat>, -a: Maybe<&2, Ss.Session.Step>, +b: Maybe<&2, Ss.Session.Step>, x: Next<ds, ps, a, b>, f: @+q: Step.Kept(b, ds, ps) -> {Ss.Session.gives.turn(ds, as, b, ns) == Ss.Session.gives.turn(ps, as, b, ns) : Maybe<&2, Ss.Session.Trace>}) -> {Ss.Session.gives.turn(ds, as, a, ns) == Ss.Session.gives.turn(ps, as, b, ns) : Maybe<&2, Ss.Session.Trace>}:
  match x:
    case Next{e, +k}:
      %Equal.sym(Maybe<&2, Ss.Session.Step>, a, b, e) : {Ss.Session.gives.turn(ds, as, _, ns) == Ss.Session.gives.turn(ps, as, b, ns) : Maybe<&2, Ss.Session.Trace>}
      f(k)

def same_gives(ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Defs.Kept(ps, ds, ps), +i: List<&2, Word(8n)>, +ks: Pt.Term.Kept(Pg.Program.start(i), ds, ps), +as: List<&2, List<&2, Word(8n)>>) -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +ns2}:
      +t = {Pg.Program.start(i) : Bk.Term}
      +b = {Ss.Session.step_of(ps, Ev.Eval.steps(n, ps, t)) : Maybe<&2, Ss.Session.Step>}
      same_first(ds, ps, as, ns2, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), b, next(Ev.Eval.steps(n, ds, t), Ev.Eval.steps(n, ps, t), ds, ps, run(n, Some{t}, ds, ps, part, ks)), (q => same_turn(as, b, ns2, ds, ps, part, q)))

def part.of(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, x: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>) -> Sigma<(@+n: Nat -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+ns: List<&2, Nat> -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>})>:
  match x:
    case (+km, +part):
      +t = {Pg.Program.start(i) : Bk.Term}
      +ks = {(km, kept_bytes(i, ds, ps)) : Pt.Term.Kept(t, ds, ps)}
      ((+n => same_result(Ev.Eval.steps(n, ds, t), Ev.Eval.steps(n, ps, t), ds, ps, run(n, Some{t}, ds, ps, part, ks))),
       (+as => +ns => same_gives(ns, ds, ps, part, i, ks, as)))

# Claim.part
def part() -> Pt.Claim.part():
  +ds => +ps => +x => +i => part.of(ds, ps, x, i)
