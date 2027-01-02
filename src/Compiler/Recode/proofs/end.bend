# recode: the ends of old blocks and of new blocks
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/impl.bend as Sl
import ../impl.bend as Rc
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./twin.bend as Js
import ../../Select/proofs/walk_wrong.bend as Wr
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ./run.bend as Rn
import ../../../Shared/proofs/split.bend as By

def Mb() -> Data:
  Maybe<&2, Fl.Block>

def Ok(+p: Js.Twin) -> Data:
  Js.Ok(p)

def enter.of(a: Mb(), b: Mb(), +p: Js.Twin, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), h: Js.Pairs(a, b)) -> Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      {\{Fl.Block: +w1 => +w2 => +n => +c => \{Inl: q => (%q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{w1, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F)); Inl{{==}}); \{Inr: \{Tuple: +d => \{Tuple: i => q => (%q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{w1, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F)); {\{True: \{True: e2 => Inr{(c, (d, (vs, (F, ((%K.eq.nat(n, Fl.Val.length(vs), e2) : Js.Good(c, d, _); i), ({==}, {==}))))))}; \{False: e2 => Inl{{==}}; \{}}}; \{False: +z3 => e2 => Inl{{==}}; \{}}} : @z4: Bool -> @z22: Bool -> @e2: {Nat.is_eq(n, Fl.Val.length(vs)) == z22 : Bool} -> Rn.R(p, Fl.Step.start(z4 && z22, c, vs, F), Fl.Step.start(z4 && z22, d, vs, F))}(Fl.Way.is_eq(w2, w), Nat.is_eq(n, Fl.Val.length(vs)), {==})); \{}}; \{}}; \{}}}; \{}} : @b2: Fl.Block -> @h2: Js.Becomes(b2, y) -> Rn.R(p, Fl.Step.enter(Some{b2}, w, vs, F), Fl.Step.enter(Some{y}, w, vs, F))}(x, h)
    case Some{_} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)), h)
    case None{} Some{_}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)), h)

def enter(+p: Js.Twin, +ok: Ok(p), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), w, vs, F), Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), w, vs, F)):
  enter.of(Fl.Block.find(Js.Raw(p), f), Fl.Block.find(Js.Mid(p), f), p, w, vs, F, Js.find(Js.Raw(p), Js.Mid(p), f, ok))

def app.of(a: Mb(), b: Mb(), +p: Js.Twin, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), h: Js.Pairs(a, b)) -> Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      {\{Fl.Block: +g => +w2 => +n => +c => \{Inl: q => (%q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F)); Inl{{==}}); \{Inr: \{Tuple: +c2 => \{Tuple: i => q => (%q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F)); {\{Fl.Way.fun: +d2 => By.bool(Nt.Bool.is_eq(d, d2), z => Rn.R(p, Fl.Step.app.if(z, Nat.is_eq(n, Fl.Val.length(vs)), c, vs, F), Fl.Step.app.if(z, Nat.is_eq(n, Fl.Val.length(vs)), c2, vs, F)), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.app.if(True{}, z2, c, vs, F), Fl.Step.app.if(True{}, z2, c2, vs, F)), e => Inr{(c, (c2, (vs, (F, ((%K.eq.nat(n, Fl.Val.length(vs), e) : Js.Good(c, c2, _); i), ({==}, {==}))))))}, e => Inl{{==}}), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.app.if(False{}, z2, c, vs, F), Fl.Step.app.if(False{}, z2, c2, vs, F)), e => Inl{{==}}, e => Inl{{==}})); \{Fl.Way.run: Inl{{==}}; \{Fl.Way.exp: Inl{{==}}; \{Fl.Way.frame: Inl{{==}}; \{}}}}} : @w3: Fl.Way -> Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w3, n, c}}, d, vs, F), Fl.Step.app.enter(Some{Fl.Block{g, w3, n, c2}}, d, vs, F))}(w2)); \{}}; \{}}; \{}}}; \{}} : @b2: Fl.Block -> @h2: Js.Becomes(b2, y) -> Rn.R(p, Fl.Step.app.enter(Some{b2}, d, vs, F), Fl.Step.app.enter(Some{y}, d, vs, F))}(x, h)
    case Some{_} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)), h)
    case None{} Some{_}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)), h)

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
    case Some{Fl.Two{_, _, _}}:
      Inl{{==}}

def eval.if(z: Bool, v: Fl.Val, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.if(z, Js.Raw(p), v, F), Fl.Step.eval.if(z, Js.Mid(p), v, F)):
  match z v:
    case True{} +v0:
      ret(F, p, ok, v0)
    case False{} Fl.Val.exp{+f, +vs}:
      enter(p, ok, f, Fl.Way.exp{}, vs, F)
    case False{} Fl.Val.lab{+a1}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.rfl{}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.opq{}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.ctor{+a1, +a2}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.nat{+a1}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.u32{+a1}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.word{+a1, +a2}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.odd{+a1}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.fun{+a1, +a2}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.nil{}:
      two(Fl.Val.two(v), p, ok, v, F)
    case False{} Fl.Val.con{+a1, +a2}:
      two(Fl.Val.two(v), p, ok, v, F)

def app(f: Fl.Val, +p: Js.Twin, +ok: Ok(p), +d: Bool, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.app(Js.Raw(p), d, f, x, F), Fl.Step.app(Js.Mid(p), d, f, x, F)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      app.of(Fl.Block.find(Js.Raw(p), g), Fl.Block.find(Js.Mid(p), g), p, d, Fl.Val.con{x, vs}, F, Js.find(Js.Raw(p), Js.Mid(p), g, ok))
    case Fl.Val.lab{_}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{_, _, _}:
      Inl{{==}}
    case Fl.Val.ctor{_, _}:
      Inl{{==}}
    case Fl.Val.nat{_}:
      Inl{{==}}
    case Fl.Val.u32{_}:
      Inl{{==}}
    case Fl.Val.word{_, _}:
      Inl{{==}}
    case Fl.Val.odd{_}:
      Inl{{==}}
    case Fl.Val.exp{_, _}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{_, _}:
      Inl{{==}}

def eval(+p: Js.Twin, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval(Js.Raw(p), v, F), Fl.Step.eval(Js.Mid(p), v, F)):
  eval.if(Fl.Val.is_data(v), v, p, ok, F)

def apply(xs: Fl.Val, +p: Js.Twin, +ok: Ok(p), +t: Bool, +f: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, xs, F), Fl.Step.apply(Js.Mid(p), t, f, xs, F)):
  match xs:
    case Fl.Val.nil{}:
      ret(F, p, ok, f)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      {\{True: +t0 => app(f, p, ok, True{}, x, Fl.Step.apply.rest(t, rest, F)); \{False: \{False: app(f, p, ok, False{}, x, Fl.Step.apply.rest(t, rest, F)); \{True: Inl{{==}}; \{}}}; \{}}} : @z2: Bool -> @t2: Bool -> Rn.R(p, Fl.Step.apply.if(z2, t2, Js.Raw(p), f, x, Fl.Step.apply.rest(t, rest, F)), Fl.Step.apply.if(z2, t2, Js.Mid(p), f, x, Fl.Step.apply.rest(t, rest, F)))}(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t)
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.nat{_}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.word{_, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.lab{_}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.rfl{}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.opq{}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.tup{_, _, _}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.ctor{_, _}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nat{_}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.u32{_}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.word{_, _}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.odd{_}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.fun{_, _}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.exp{_, _}}:
      Inl{{==}}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nil{}}:
      Inl{{==}}
    case Fl.Val.lab{_}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{_, _, _}:
      Inl{{==}}
    case Fl.Val.ctor{_, _}:
      Inl{{==}}
    case Fl.Val.nat{_}:
      Inl{{==}}
    case Fl.Val.u32{_}:
      Inl{{==}}
    case Fl.Val.word{_, _}:
      Inl{{==}}
    case Fl.Val.odd{_}:
      Inl{{==}}
    case Fl.Val.fun{_, _}:
      Inl{{==}}
    case Fl.Val.exp{_, _}:
      Inl{{==}}

def min(a: Fl.Val, b: Fl.Val, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min(a, b, Js.Raw(p), F), Fl.Step.min(a, b, Js.Mid(p), F)):
  match a b:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      {\{Some: \{Bk.Term.Lab: +k => ret(F, p, ok, Fl.Val.lab{k}); \{Bk.Term.Var: _ => Inl{{==}}; \{Bk.Term.Ref: _ => Inl{{==}}; \{Bk.Term.Ann: _ => _ => Inl{{==}}; \{Bk.Term.Let: _ => _ => _ => Inl{{==}}; \{Bk.Term.Typ: _ => Inl{{==}}; \{Bk.Term.Min: _ => _ => Inl{{==}}; \{Bk.Term.All: _ => _ => _ => Inl{{==}}; \{Bk.Term.Lam: _ => _ => Inl{{==}}; \{Bk.Term.App: _ => _ => _ => Inl{{==}}; \{Bk.Term.Sig: _ => _ => _ => Inl{{==}}; \{Bk.Term.Tup: _ => _ => _ => Inl{{==}}; \{Bk.Term.Prj: _ => Inl{{==}}; \{Bk.Term.Enu: _ => Inl{{==}}; \{Bk.Term.Mat: _ => _ => _ => Inl{{==}}; \{Bk.Term.Efq: Inl{{==}}; \{Bk.Term.Eql: _ => _ => _ => Inl{{==}}; \{Bk.Term.Rfl: Inl{{==}}; \{Bk.Term.Rwt: _ => _ => _ => Inl{{==}}; \{}}}}}}}}}}}}}}}}}}}}; \{None: Inl{{==}}; \{}}} : @m2: Maybe<Bk.Term> -> Rn.R(p, Fl.Step.min.of(m2, Js.Raw(p), F), Fl.Step.min.of(m2, Js.Mid(p), F))}(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}))
    case Fl.Val.rfl{} _:
      Inl{{==}}
    case Fl.Val.opq{} _:
      Inl{{==}}
    case Fl.Val.tup{_, _, _} _:
      Inl{{==}}
    case Fl.Val.ctor{_, _} _:
      Inl{{==}}
    case Fl.Val.nat{_} _:
      Inl{{==}}
    case Fl.Val.u32{_} _:
      Inl{{==}}
    case Fl.Val.word{_, _} _:
      Inl{{==}}
    case Fl.Val.odd{_} _:
      Inl{{==}}
    case Fl.Val.fun{_, _} _:
      Inl{{==}}
    case Fl.Val.exp{_, _} _:
      Inl{{==}}
    case Fl.Val.nil{} _:
      Inl{{==}}
    case Fl.Val.con{_, _} _:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      Inl{{==}}
