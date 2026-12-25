# recode: the ends of old blocks and of new blocks
# ================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Link/proofs/fits.bend as Fi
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

def eval.if(z: Bool, v: Fl.Val, +p: Js.Twin, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.if(z, Js.Raw(p), v, F), Fl.Step.eval.if(z, Js.Mid(p), v, F)):
  match z v:
    case True{} +v0:
      ret(F, p, ok, v0)
    case False{} Fl.Val.exp{+f, +vs}:
      enter(p, ok, f, Fl.Way.exp{}, vs, F)
    case False{} Fl.Val.lab{+a1}:
      two(Fl.Val.two(Fl.Val.lab{a1}), p, ok, Fl.Val.lab{a1}, F)
    case False{} Fl.Val.rfl{}:
      two(Fl.Val.two(Fl.Val.rfl{}), p, ok, Fl.Val.rfl{}, F)
    case False{} Fl.Val.opq{}:
      two(Fl.Val.two(Fl.Val.opq{}), p, ok, Fl.Val.opq{}, F)
    case False{} Fl.Val.tup{+a1, +a2, +a3}:
      two(Fl.Val.two(Fl.Val.tup{a1, a2, a3}), p, ok, Fl.Val.tup{a1, a2, a3}, F)
    case False{} Fl.Val.ctor{+a1, +a2}:
      two(Fl.Val.two(Fl.Val.ctor{a1, a2}), p, ok, Fl.Val.ctor{a1, a2}, F)
    case False{} Fl.Val.nat{+a1}:
      two(Fl.Val.two(Fl.Val.nat{a1}), p, ok, Fl.Val.nat{a1}, F)
    case False{} Fl.Val.u32{+a1}:
      two(Fl.Val.two(Fl.Val.u32{a1}), p, ok, Fl.Val.u32{a1}, F)
    case False{} Fl.Val.word{+a1, +a2}:
      two(Fl.Val.two(Fl.Val.word{a1, a2}), p, ok, Fl.Val.word{a1, a2}, F)
    case False{} Fl.Val.odd{+a1}:
      two(Fl.Val.two(Fl.Val.odd{a1}), p, ok, Fl.Val.odd{a1}, F)
    case False{} Fl.Val.fun{+a1, +a2}:
      two(Fl.Val.two(Fl.Val.fun{a1, a2}), p, ok, Fl.Val.fun{a1, a2}, F)
    case False{} Fl.Val.nil{}:
      two(Fl.Val.two(Fl.Val.nil{}), p, ok, Fl.Val.nil{}, F)
    case False{} Fl.Val.con{+a1, +a2}:
      two(Fl.Val.two(Fl.Val.con{a1, a2}), p, ok, Fl.Val.con{a1, a2}, F)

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
    case Some{Bk.Term.Lab{+k}}:
      ret(F, p, ok, Fl.Val.lab{k})
    case None{}:
      Inl{{==}}
    case Some{Bk.Term.Var{_}}:
      Inl{{==}}
    case Some{Bk.Term.Ref{_}}:
      Inl{{==}}
    case Some{Bk.Term.Ann{_, _}}:
      Inl{{==}}
    case Some{Bk.Term.Let{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Typ{_}}:
      Inl{{==}}
    case Some{Bk.Term.Min{_, _}}:
      Inl{{==}}
    case Some{Bk.Term.All{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Lam{_, _}}:
      Inl{{==}}
    case Some{Bk.Term.App{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Sig{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Tup{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Prj{_}}:
      Inl{{==}}
    case Some{Bk.Term.Enu{_}}:
      Inl{{==}}
    case Some{Bk.Term.Mat{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Efq{}}:
      Inl{{==}}
    case Some{Bk.Term.Eql{_, _, _}}:
      Inl{{==}}
    case Some{Bk.Term.Rfl{}}:
      Inl{{==}}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Inl{{==}}

def eval(+p: Js.Twin, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval(Js.Raw(p), v, F), Fl.Step.eval(Js.Mid(p), v, F)):
  eval.if(Fl.Val.is_data(v), v, p, ok, F)

def apply(xs: Fl.Val, +p: Js.Twin, +ok: Ok(p), +t: Bool, +f: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, xs, F), Fl.Step.apply(Js.Mid(p), t, f, xs, F)):
  match xs:
    case Fl.Val.nil{}:
      ret(F, p, ok, f)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, p, ok, f, x, Fl.Step.apply.rest(t, rest, F))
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
      min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), p, ok, F)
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
