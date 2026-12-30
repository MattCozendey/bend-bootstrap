# recode: the ends of old blocks and of new blocks
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proofs/view.bend as Vf
import ../../Select/impl.bend as Sl
import ../impl.bend as Rc
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./twin.bend as Js
import ../../Select/proofs/walk_wrong.bend as Wr
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ./run.bend as Rn

def Mb() -> Data:
  Maybe<&2, Fl.Block>

def Ok(+p: Js.Twin) -> Data:
  Js.Ok(p)

def start(z: Bool, z2: Bool, +p: Js.Twin, +n: Nat, +c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), e: {Nat.is_eq(n, Fl.Val.length(vs)) == z2 : Bool}, g: Js.Good(c, d, n)) -> Rn.R(p, Fl.Step.start(z && z2, c, vs, F), Fl.Step.start(z && z2, d, vs, F)):
  match z z2:
    case True{} True{}:
      Inr{(c, (d, (vs, (F, ((%K.eq.nat(n, Fl.Val.length(vs), e) : Js.Good(c, d, _); g), ({==}, {==}))))))}
    case True{} False{}:
      Inl{{==}}
    case False{} +z3:
      Inl{{==}}

def enter.some(b: Fl.Block, b2: Fl.Block, +p: Js.Twin, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), h: Js.Becomes(b, b2)) ->
  Rn.R(p, Fl.Step.enter(Some{b}, w, vs, F), Fl.Step.enter(Some{b2}, w, vs, F)):
  match b:
    case Fl.Block{+g, +w2, +n, +c}:
      match h:
        case Inl{q}:
          %q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F))
          Inl{{==}}
        case Inr{Tuple{+d, Tuple{i, q}}}:
          %q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F))
          start(Fl.Way.is_eq(w2, w), Nat.is_eq(n, Fl.Val.length(vs)), p, n, c, d, vs, F, {==}, i)

def enter.of(a: Mb(), b: Mb(), +p: Js.Twin, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), h: Js.Pairs(a, b)) -> Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      enter.some(x, y, p, w, vs, F, h)
    case Some{+x} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(Some{x}, w, vs, F), Fl.Step.enter(None{}, w, vs, F)), h)
    case None{} Some{+y}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(None{}, w, vs, F), Fl.Step.enter(Some{y}, w, vs, F)), h)

def enter(+p: Js.Twin, +ok: Ok(p), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), w, vs, F), Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), w, vs, F)):
  enter.of(Fl.Block.find(Js.Raw(p), f), Fl.Block.find(Js.Mid(p), f), p, w, vs, F, Js.find(Js.Raw(p), Js.Mid(p), f, ok))

def app.if(z: Bool, z2: Bool, +p: Js.Twin, +n: Nat, +c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), e: {Nat.is_eq(n, Fl.Val.length(vs)) == z2 : Bool}, g: Js.Good(c, d, n)) -> Rn.R(p, Fl.Step.app.if(z, z2, c, vs, F), Fl.Step.app.if(z, z2, d, vs, F)):
  match z z2:
    case True{} True{}:
      Inr{(c, (d, (vs, (F, ((%K.eq.nat(n, Fl.Val.length(vs), e) : Js.Good(c, d, _); g), ({==}, {==}))))))}
    case True{} False{}:
      Inl{{==}}
    case False{} True{}:
      Inl{{==}}
    case False{} False{}:
      Inl{{==}}

def app.fun(w: Fl.Way, +p: Js.Twin, +q: Bool, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), i: Js.Good(c, d, n)) -> Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w, n, c}}, q, vs, F), Fl.Step.app.enter(Some{Fl.Block{g, w, n, d}}, q, vs, F)):
  match w:
    case Fl.Way.fun{+d2}:
      app.if(Nt.Bool.is_eq(q, d2), Nat.is_eq(n, Fl.Val.length(vs)), p, n, c, d, vs, F, {==}, i)
    case Fl.Way.run{}:
      Inl{{==}}
    case Fl.Way.exp{}:
      Inl{{==}}
    case Fl.Way.frame{}:
      Inl{{==}}

def app.some(b: Fl.Block, b2: Fl.Block, +p: Js.Twin, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), h: Js.Becomes(b, b2)) ->
  Rn.R(p, Fl.Step.app.enter(Some{b}, d, vs, F), Fl.Step.app.enter(Some{b2}, d, vs, F)):
  match b:
    case Fl.Block{+g, +w2, +n, +c}:
      match h:
        case Inl{q}:
          %q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F))
          Inl{{==}}
        case Inr{Tuple{+c2, Tuple{i, q}}}:
          %q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F))
          app.fun(w2, p, d, g, n, c, c2, vs, F, i)

def app.of(a: Mb(), b: Mb(), +p: Js.Twin, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), h: Js.Pairs(a, b)) -> Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      app.some(x, y, p, d, vs, F, h)
    case Some{+x} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(Some{x}, d, vs, F), Fl.Step.app.enter(None{}, d, vs, F)), h)
    case None{} Some{+y}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(None{}, d, vs, F), Fl.Step.app.enter(Some{y}, d, vs, F)), h)

# Steps
# -----

def ret(F: Y.Frs(), +p: Js.Twin, +ok: Ok(p), +v: Fl.Val) -> Rn.R(p, Fl.Step.ret(Js.Raw(p), v, F), Fl.Step.ret(Js.Mid(p), v, F)):
  match F:
    case Nil{}:
      Inl{{==}}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter(p, ok, f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def two(t: Maybe<&2, Fl.Two>, +p: Js.Twin, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.two(Js.Raw(p), t, v, F), Fl.Step.eval.two(Js.Mid(p), t, v, F)):
  match t:
    case None{}:
      ret(F, p, ok, v)
    case Some{Fl.Two{+q, +a, +b}}:
      Inl{{==}}

def St2() -> Data:
  K.P2(Fl.Step, Fl.Step)

def R2(+p: Js.Twin, +s: St2()) -> Type:
  Rn.R(p, K.p2.fst(Fl.Step, Fl.Step, s), K.p2.snd(Fl.Step, Fl.Step, s))

def eval.if(z: Bool, v: Fl.Val, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.if(z, Js.Raw(p), v, F), Fl.Step.eval.if(z, Js.Mid(p), v, F)):
  match z:
    case True{}:
      ret(F, p, ok, v)
    case False{}:
      Vf.val.at.f(10n, St2(), v,
        u => Tuple{Fl.Step.eval.if(False{}, Js.Raw(p), u, F), Fl.Step.eval.if(False{}, Js.Mid(p), u, F)},
        u => Tuple{Fl.Step.eval.two(Js.Raw(p), Fl.Val.two(u), u, F), Fl.Step.eval.two(Js.Mid(p), Fl.Val.two(u), u, F)},
        _ => s => R2(p, s),
        +u => two(Fl.Val.two(u), p, ok, u, F), {==},
        +f => +vs => enter(p, ok, f, Fl.Way.exp{}, vs, F))

def app(f: Fl.Val, +p: Js.Twin, +ok: Ok(p), +d: Bool, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.app(Js.Raw(p), d, f, x, F), Fl.Step.app(Js.Mid(p), d, f, x, F)):
  Vf.val.at.f(9n, St2(), f,
    u => Tuple{Fl.Step.app(Js.Raw(p), d, u, x, F), Fl.Step.app(Js.Mid(p), d, u, x, F)},
    _ => Tuple{Fl.Step.stuck{}, Fl.Step.stuck{}},
    _ => s => R2(p, s),
    _ => Inl{{==}}, {==},
    +g => +vs => app.of(Fl.Block.find(Js.Raw(p), g), Fl.Block.find(Js.Mid(p), g), p, d, Fl.Val.con{x, vs}, F, Js.find(Js.Raw(p), Js.Mid(p), g, ok)))

def apply.if(z: Bool, t: Bool, +p: Js.Twin, +ok: Ok(p), +f: Fl.Val, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply.if(z, t, Js.Raw(p), f, x, F), Fl.Step.apply.if(z, t, Js.Mid(p), f, x, F)):
  match z t:
    case True{} +t0:
      app(f, p, ok, True{}, x, F)
    case False{} False{}:
      app(f, p, ok, False{}, x, F)
    case False{} True{}:
      Inl{{==}}

def min.of(m: Maybe<Bk.Term>, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min.of(m, Js.Raw(p), F), Fl.Step.min.of(m, Js.Mid(p), F)):
  match m:
    case None{}:
      Inl{{==}}
    case Some{t}:
      Vt.term.at.f(13n, St2(), t,
        u => Tuple{Fl.Step.min.of(Some{u}, Js.Raw(p), F), Fl.Step.min.of(Some{u}, Js.Mid(p), F)},
        _ => Tuple{Fl.Step.stuck{}, Fl.Step.stuck{}},
        _ => s => R2(p, s),
        _ => Inl{{==}}, {==},
        +k => ret(F, p, ok, Fl.Val.lab{k}))

def eval(+p: Js.Twin, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval(Js.Raw(p), v, F), Fl.Step.eval(Js.Mid(p), v, F)):
  eval.if(Fl.Val.is_data(v), v, p, ok, F)

def apply(xs: Fl.Val, +p: Js.Twin, +ok: Ok(p), +t: Bool, +f: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, xs, F), Fl.Step.apply(Js.Mid(p), t, f, xs, F)):
  Vf.val.at.f2(11n, 12n, St2(), xs,
    u => Tuple{Fl.Step.apply(Js.Raw(p), t, f, u, F), Fl.Step.apply(Js.Mid(p), t, f, u, F)},
    _ => Tuple{Fl.Step.wrong{}, Fl.Step.wrong{}},
    _ => s => R2(p, s),
    _ => Inl{{==}}, {==},
    ret(F, p, ok, f),
    +h => +tl => Vf.val.at.f(0n, St2(), h,
      u => Tuple{Fl.Step.apply(Js.Raw(p), t, f, Fl.Val.con{u, tl}, F), Fl.Step.apply(Js.Mid(p), t, f, Fl.Val.con{u, tl}, F)},
      _ => Tuple{Fl.Step.wrong{}, Fl.Step.wrong{}},
      _ => s => R2(p, s),
      _ => Inl{{==}}, {==},
      +q => Vf.val.at.f(12n, St2(), tl,
        u => Tuple{Fl.Step.apply(Js.Raw(p), t, f, Fl.Val.con{Fl.Val.lab{q}, u}, F), Fl.Step.apply(Js.Mid(p), t, f, Fl.Val.con{Fl.Val.lab{q}, u}, F)},
        _ => Tuple{Fl.Step.wrong{}, Fl.Step.wrong{}},
        _ => s => R2(p, s),
        _ => Inl{{==}}, {==},
        +x => +rest => apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, p, ok, f, x, Fl.Step.apply.rest(t, rest, F)))))

def min(a: Fl.Val, b: Fl.Val, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min(a, b, Js.Raw(p), F), Fl.Step.min(a, b, Js.Mid(p), F)):
  Vf.val.at.f(0n, St2(), a,
    u => Tuple{Fl.Step.min(u, b, Js.Raw(p), F), Fl.Step.min(u, b, Js.Mid(p), F)},
    _ => Tuple{Fl.Step.stuck{}, Fl.Step.stuck{}},
    _ => s => R2(p, s),
    _ => Inl{{==}}, {==},
    +i => Vf.val.at.f(0n, St2(), b,
      u => Tuple{Fl.Step.min(Fl.Val.lab{i}, u, Js.Raw(p), F), Fl.Step.min(Fl.Val.lab{i}, u, Js.Mid(p), F)},
      _ => Tuple{Fl.Step.stuck{}, Fl.Step.stuck{}},
      _ => s => R2(p, s),
      _ => Inl{{==}}, {==},
      +j => min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), p, ok, F)))
