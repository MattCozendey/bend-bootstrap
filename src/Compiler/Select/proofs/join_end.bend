# selection: the ends of blocks and of joined blocks
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./join_spec.bend as Js
import ./join_blocks.bend as Jb
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ../../Native/proofs/same.bend as Sam
import ../../Flow/proofs/view.bend as Fv
import ../../../Book/proofs/view_term.bend as Tv

def Mb() -> Data:
  Maybe<&2, Fl.Block>

def Ok(+p: Fs.Prog) -> Data:
  {Fs.Prog.is_ok(p) == True{} : Bool}

# A block starts
# --------------

def name.if(z: Bool, +b: Fl.Block, +f: Nt.Fn, +r: Mb(), +x: Fl.Block, e: {Fl.Block.is_at(b, f) == z : Bool}, h: {Fl.Block.find.if(z, b, u => r) == Some{x} : Mb()},
  k: @h: {r == Some{x} : Mb()} -> E.T(Fl.Block.is_at(x, f))) -> E.T(Fl.Block.is_at(x, f)):
  match z:
    case True{}:
      %K.some.inj(Fl.Block, b, x, h) : E.T(Fl.Block.is_at(_, f))
      e
    case False{}:
      k(h)

def name.of(bs: Rn.Bs(), +f: Nt.Fn, +x: Fl.Block, h: {Fl.Block.find(bs, f) == Some{x} : Mb()}) -> E.T(Fl.Block.is_at(x, f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, E.T(Fl.Block.is_at(x, f)), x, h)
    case Con{+b, +rest}:
      name.if(Fl.Block.is_at(b, f), b, f, Fl.Block.find(rest, f), x, {==}, h, h1 => name.of(rest, f, x, h1))

def its.name(+bs: Rn.Bs(), +f: Nt.Fn, +g: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{g, w, n, c}} : Mb()}) -> {Fl.Block.find(bs, g) == Some{Fl.Block{g, w, n, c}} : Mb()}:
  %Equal.sym(Nt.Fn, g, f, Sam.fn.eq(g, f, name.of(bs, f, Fl.Block{g, w, n, c}, h))) : {Fl.Block.find(bs, _) == Some{Fl.Block{g, w, n, c}} : Mb()}
  h

def start(z: Bool, z2: Bool, +p: Fs.Prog, +h: Nt.Home, +all: Rn.Bs(), +g: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), e: {Nat.is_eq(n, Fl.Val.length(vs)) == z2 : Bool}, i: Js.In(p, h, all),
  +f: {Fl.Block.find(Js.Raw(p), g) == Some{Fl.Block{g, w, n, c}} : Mb()}) -> Rn.R(p, Fl.Step.start(z && z2, c, vs, F), Fl.Step.start(z && z2, Rn.Block.joined(h, all, g, w, n, c), vs, F)):
  match z z2:
    case True{} True{}:
      Inr{(h, (all, (Fl.Block{g, w, n, c}, (vs, (F, (i, (f, (K.eq.nat(n, Fl.Val.length(vs), e), ({==}, {==})))))))))}
    case True{} False{}:
      Inl{{==}}
    case False{} +z3:
      Inl{{==}}

def enter.some(b: Fl.Block, b2: Fl.Block, +p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == Some{b} : Mb()}, h: Js.Becomes(p, b, b2)) ->
  Rn.R(p, Fl.Step.enter(Some{b}, w, vs, F), Fl.Step.enter(Some{b2}, w, vs, F)):
  match b:
    case Fl.Block{+g, +w2, +n, +c}:
      match h:
        case Inl{q}:
          %q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F))
          Inl{{==}}
        case Inr{Tuple{+hm, Tuple{+all, Tuple{i, q}}}}:
          %q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F))
          start(Fl.Way.is_eq(w2, w), Nat.is_eq(n, Fl.Val.length(vs)), p, hm, all, g, w2, n, c, vs, F, {==}, i, its.name(Js.Raw(p), f, g, w2, n, c, e))

def enter.of(a: Mb(), b: Mb(), +p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == a : Mb()}, h: Js.Pairs(p, a, b)) -> Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      enter.some(x, y, p, f, w, vs, F, e, h)
    case Some{+x} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(Some{x}, w, vs, F), Fl.Step.enter(None{}, w, vs, F)), h)
    case None{} Some{+y}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(None{}, w, vs, F), Fl.Step.enter(Some{y}, w, vs, F)), h)

def enter(+p: Fs.Prog, +ok: Ok(p), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), w, vs, F), Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), w, vs, F)):
  enter.of(Fl.Block.find(Js.Raw(p), f), Fl.Block.find(Js.Mid(p), f), p, f, w, vs, F, {==}, Js.a_joined_block_is_the_block(p, ok, f))

def app.if(z: Bool, z2: Bool, +p: Fs.Prog, +h: Nt.Home, +all: Rn.Bs(), +g: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), e: {Nat.is_eq(n, Fl.Val.length(vs)) == z2 : Bool}, i: Js.In(p, h, all),
  +f: {Fl.Block.find(Js.Raw(p), g) == Some{Fl.Block{g, w, n, c}} : Mb()}) -> Rn.R(p, Fl.Step.app.if(z, z2, c, vs, F), Fl.Step.app.if(z, z2, Rn.Block.joined(h, all, g, w, n, c), vs, F)):
  match z z2:
    case True{} True{}:
      Inr{(h, (all, (Fl.Block{g, w, n, c}, (vs, (F, (i, (f, (K.eq.nat(n, Fl.Val.length(vs), e), ({==}, {==})))))))))}
    case True{} False{}:
      Inl{{==}}
    case False{} True{}:
      Inl{{==}}
    case False{} False{}:
      Inl{{==}}

def app.fun(w: Fl.Way, +p: Fs.Prog, +d: Bool, +h: Nt.Home, +all: Rn.Bs(), +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), i: Js.In(p, h, all),
  +f: {Fl.Block.find(Js.Raw(p), g) == Some{Fl.Block{g, w, n, c}} : Mb()}) -> Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w, n, c}}, d, vs, F), Fl.Step.app.enter(Some{Fl.Block{g, w, n, Rn.Block.joined(h, all, g, w, n, c)}}, d, vs, F)):
  match w:
    case Fl.Way.fun{+d2}:
      app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), p, h, all, g, Fl.Way.fun{d2}, n, c, vs, F, {==}, i, f)
    case Fl.Way.run{}:
      Inl{{==}}
    case Fl.Way.exp{}:
      Inl{{==}}
    case Fl.Way.frame{}:
      Inl{{==}}

def app.some(b: Fl.Block, b2: Fl.Block, +p: Fs.Prog, +f: Nt.Fn, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == Some{b} : Mb()}, h: Js.Becomes(p, b, b2)) ->
  Rn.R(p, Fl.Step.app.enter(Some{b}, d, vs, F), Fl.Step.app.enter(Some{b2}, d, vs, F)):
  match b:
    case Fl.Block{+g, +w2, +n, +c}:
      match h:
        case Inl{q}:
          %q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F))
          Inl{{==}}
        case Inr{Tuple{+hm, Tuple{+all, Tuple{i, q}}}}:
          %q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F))
          app.fun(w2, p, d, hm, all, g, n, c, vs, F, i, its.name(Js.Raw(p), f, g, w2, n, c, e))

def app.of(a: Mb(), b: Mb(), +p: Fs.Prog, +f: Nt.Fn, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == a : Mb()}, h: Js.Pairs(p, a, b)) -> Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      app.some(x, y, p, f, d, vs, F, e, h)
    case Some{+x} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(Some{x}, d, vs, F), Fl.Step.app.enter(None{}, d, vs, F)), h)
    case None{} Some{+y}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(None{}, d, vs, F), Fl.Step.app.enter(Some{y}, d, vs, F)), h)

# Steps
# -----

def ret(F: Y.Frs(), +p: Fs.Prog, +ok: Ok(p), +v: Fl.Val) -> Rn.R(p, Fl.Step.ret(Js.Raw(p), v, F), Fl.Step.ret(Js.Mid(p), v, F)):
  match F:
    case Nil{}:
      Inl{{==}}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter(p, ok, f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def two(t: Maybe<&2, Fl.Two>, +p: Fs.Prog, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.two(Js.Raw(p), t, v, F), Fl.Step.eval.two(Js.Mid(p), t, v, F)):
  match t:
    case None{}:
      ret(F, p, ok, v)
    case Some{Fl.Two{+q, +a, +b}}:
      Inl{{==}}

def eval.if(z: Bool, v: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.if(z, Js.Raw(p), v, F), Fl.Step.eval.if(z, Js.Mid(p), v, F)):
  match z:
    case True{}:
      ret(F, p, ok, v)
    case False{}:
      Fv.val.at.f(10n, Data, v, u => Rn.R(p, Fl.Step.eval.if(False{}, Js.Raw(p), u, F), Fl.Step.eval.if(False{}, Js.Mid(p), u, F)),
        u => Rn.R(p, Fl.Step.eval.two(Js.Raw(p), Fl.Val.two(u), u, F), Fl.Step.eval.two(Js.Mid(p), Fl.Val.two(u), u, F)),
        _ => r => r, u => two(Fl.Val.two(u), p, ok, u, F), {==}, f => vs => enter(p, ok, f, Fl.Way.exp{}, vs, F))

def app(f: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +d: Bool, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.app(Js.Raw(p), d, f, x, F), Fl.Step.app(Js.Mid(p), d, f, x, F)):
  Fv.val.at.f(9n, Data, f, u => Rn.R(p, Fl.Step.app(Js.Raw(p), d, u, x, F), Fl.Step.app(Js.Mid(p), d, u, x, F)),
    _ => Rn.R(p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Inl{{==}}, {==},
    g => vs => app.of(Fl.Block.find(Js.Raw(p), g), Fl.Block.find(Js.Mid(p), g), p, g, d, Fl.Val.con{x, vs}, F, {==}, Js.a_joined_block_is_the_block(p, ok, g)))

def apply.if(z: Bool, t: Bool, +p: Fs.Prog, +ok: Ok(p), +f: Fl.Val, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply.if(z, t, Js.Raw(p), f, x, F), Fl.Step.apply.if(z, t, Js.Mid(p), f, x, F)):
  match z t:
    case True{} +t0:
      app(f, p, ok, True{}, x, F)
    case False{} False{}:
      app(f, p, ok, False{}, x, F)
    case False{} True{}:
      Inl{{==}}

def min.of(m: Maybe<Bk.Term>, +p: Fs.Prog, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min.of(m, Js.Raw(p), F), Fl.Step.min.of(m, Js.Mid(p), F)):
  match m:
    case None{}:
      Inl{{==}}
    case Some{+t}:
      Tv.term.at.f(13n, Data, t, u => Rn.R(p, Fl.Step.min.of(Some{u}, Js.Raw(p), F), Fl.Step.min.of(Some{u}, Js.Mid(p), F)),
        _ => Rn.R(p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Inl{{==}}, {==}, k => ret(F, p, ok, Fl.Val.lab{k}))

def eval(+p: Fs.Prog, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval(Js.Raw(p), v, F), Fl.Step.eval(Js.Mid(p), v, F)):
  eval.if(Fl.Val.is_data(v), v, p, ok, F)

def apply(xs: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +t: Bool, +f: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, xs, F), Fl.Step.apply(Js.Mid(p), t, f, xs, F)):
  Fv.val.at.f2(11n, 12n, Data, xs, u => Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, u, F), Fl.Step.apply(Js.Mid(p), t, f, u, F)),
    _ => Rn.R(p, Fl.Step.wrong{}, Fl.Step.wrong{}), _ => r => r, _ => Inl{{==}}, {==},
    ret(F, p, ok, f),
    a => b => Fv.val.at.f(0n, Data, a, u => Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, Fl.Val.con{u, b}, F), Fl.Step.apply(Js.Mid(p), t, f, Fl.Val.con{u, b}, F)),
      _ => Rn.R(p, Fl.Step.wrong{}, Fl.Step.wrong{}), _ => r => r, _ => Inl{{==}}, {==},
      q => Fv.val.at.f(12n, Data, b, u => Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, Fl.Val.con{Fl.Val.lab{q}, u}, F), Fl.Step.apply(Js.Mid(p), t, f, Fl.Val.con{Fl.Val.lab{q}, u}, F)),
        _ => Rn.R(p, Fl.Step.wrong{}, Fl.Step.wrong{}), _ => r => r, _ => Inl{{==}}, {==},
        x => rest => apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, p, ok, f, x, Fl.Step.apply.rest(t, rest, F)))))

def min(a: Fl.Val, b: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min(a, b, Js.Raw(p), F), Fl.Step.min(a, b, Js.Mid(p), F)):
  Fv.val.at.f(0n, Data, a, u => Rn.R(p, Fl.Step.min(u, b, Js.Raw(p), F), Fl.Step.min(u, b, Js.Mid(p), F)),
    _ => Rn.R(p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Inl{{==}}, {==},
    i => Fv.val.at.f(0n, Data, b, u => Rn.R(p, Fl.Step.min(Fl.Val.lab{i}, u, Js.Raw(p), F), Fl.Step.min(Fl.Val.lab{i}, u, Js.Mid(p), F)),
      _ => Rn.R(p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Inl{{==}}, {==},
      j => min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), p, ok, F)))
