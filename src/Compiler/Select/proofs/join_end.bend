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
import ../../../Shared/proofs/split.bend as By

def Mb() -> Data:
  Maybe<&2, Fl.Block>

def Ok(+p: Fs.Prog) -> Data:
  {Fs.Prog.is_ok(p) == True{} : Bool}

def name.of(bs: Rn.Bs(), +f: Nt.Fn, +x: Fl.Block, h: {Fl.Block.find(bs, f) == Some{x} : Mb()}) -> E.T(Fl.Block.is_at(x, f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, E.T(Fl.Block.is_at(x, f)), x, h)
    case Con{+b, +rest}:
      {\{True: e2 => h2 => k2 => (%K.some.inj(Fl.Block, b, x, h2) : E.T(Fl.Block.is_at(_, f)); e2); \{False: e2 => h2 => k2 => k2(h2); \{}}} : @z2: Bool -> @e2: {Fl.Block.is_at(b, f) == z2 : Bool} -> @h2: {Fl.Block.find.if(z2, b, u => Fl.Block.find(rest, f)) == Some{x} : Mb()} -> @k2: (@h2: {Fl.Block.find(rest, f) == Some{x} : Mb()} -> E.T(Fl.Block.is_at(x, f))) -> E.T(Fl.Block.is_at(x, f))}(Fl.Block.is_at(b, f), {==}, h, h1 => name.of(rest, f, x, h1))

def its.name(+bs: Rn.Bs(), +f: Nt.Fn, +g: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{g, w, n, c}} : Mb()}) -> {Fl.Block.find(bs, g) == Some{Fl.Block{g, w, n, c}} : Mb()}:
  %Equal.sym(Nt.Fn, g, f, Sam.fn.eq(g, f, name.of(bs, f, Fl.Block{g, w, n, c}, h))) : {Fl.Block.find(bs, _) == Some{Fl.Block{g, w, n, c}} : Mb()}
  h

def enter.of(a: Mb(), b: Mb(), +p: Fs.Prog, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == a : Mb()}, h: Js.Pairs(p, a, b)) -> Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      {\{Fl.Block: +g => +w2 => +n => +c => +e3 => \{Inl: q => (%q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F)); Inl{{==}}); \{Inr: \{Tuple: +hm => \{Tuple: +all => \{Tuple: i => q => (%q : Rn.R(p, Fl.Step.enter(Some{Fl.Block{g, w2, n, c}}, w, vs, F), Fl.Step.enter(Some{_}, w, vs, F)); By.bool(Fl.Way.is_eq(w2, w), z => Rn.R(p, Fl.Step.start(z && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, F), Fl.Step.start(z && Nat.is_eq(n, Fl.Val.length(vs)), Rn.Block.joined(hm, all, g, w2, n, c), vs, F)), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.start(True{} && z2, c, vs, F), Fl.Step.start(True{} && z2, Rn.Block.joined(hm, all, g, w2, n, c), vs, F)), e2 => Inr{(hm, (all, (Fl.Block{g, w2, n, c}, (vs, (F, (i, (its.name(Js.Raw(p), f, g, w2, n, c, e3), (K.eq.nat(n, Fl.Val.length(vs), e2), ({==}, {==})))))))))}, e2 => Inl{{==}}), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.start(False{} && z2, c, vs, F), Fl.Step.start(False{} && z2, Rn.Block.joined(hm, all, g, w2, n, c), vs, F)), e2 => Inl{{==}}, e2 => Inl{{==}}))); \{}}; \{}}; \{}}; \{}}}; \{}} : @b2: Fl.Block -> @+e3: {Fl.Block.find(Js.Raw(p), f) == Some{b2} : Mb()} -> @h2: Js.Becomes(p, b2, y) -> Rn.R(p, Fl.Step.enter(Some{b2}, w, vs, F), Fl.Step.enter(Some{y}, w, vs, F))}(x, e, h)
    case Some{_} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)), h)
    case None{} Some{_}:
      Empty.absurd(Rn.R(p, Fl.Step.enter(a, w, vs, F), Fl.Step.enter(b, w, vs, F)), h)

def enter(+p: Fs.Prog, +ok: Ok(p), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), w, vs, F), Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), w, vs, F)):
  enter.of(Fl.Block.find(Js.Raw(p), f), Fl.Block.find(Js.Mid(p), f), p, f, w, vs, F, {==}, Js.a_joined_block_is_the_block(p, ok, f))

def app.of(a: Mb(), b: Mb(), +p: Fs.Prog, +f: Nt.Fn, +d: Bool, +vs: Fl.Val, +F: Y.Frs(), +e: {Fl.Block.find(Js.Raw(p), f) == a : Mb()}, h: Js.Pairs(p, a, b)) -> Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)):
  match a b:
    case None{} None{}:
      Inl{{==}}
    case Some{+x} Some{+y}:
      {\{Fl.Block: +g => +w2 => +n => +c => +e3 => \{Inl: q => (%q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F)); Inl{{==}}); \{Inr: \{Tuple: +hm => \{Tuple: +all => \{Tuple: i => q => (%q : Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w2, n, c}}, d, vs, F), Fl.Step.app.enter(Some{_}, d, vs, F)); {\{Fl.Way.fun: +d2 => +f2 => By.bool(Nt.Bool.is_eq(d, d2), z => Rn.R(p, Fl.Step.app.if(z, Nat.is_eq(n, Fl.Val.length(vs)), c, vs, F), Fl.Step.app.if(z, Nat.is_eq(n, Fl.Val.length(vs)), Rn.Block.joined(hm, all, g, Fl.Way.fun{d2}, n, c), vs, F)), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.app.if(True{}, z2, c, vs, F), Fl.Step.app.if(True{}, z2, Rn.Block.joined(hm, all, g, Fl.Way.fun{d2}, n, c), vs, F)), e2 => Inr{(hm, (all, (Fl.Block{g, Fl.Way.fun{d2}, n, c}, (vs, (F, (i, (f2, (K.eq.nat(n, Fl.Val.length(vs), e2), ({==}, {==})))))))))}, e2 => Inl{{==}}), By.bool.of(Nat.is_eq(n, Fl.Val.length(vs)), z2 => Rn.R(p, Fl.Step.app.if(False{}, z2, c, vs, F), Fl.Step.app.if(False{}, z2, Rn.Block.joined(hm, all, g, Fl.Way.fun{d2}, n, c), vs, F)), e2 => Inl{{==}}, e2 => Inl{{==}})); \{Fl.Way.run: +f2 => Inl{{==}}; \{Fl.Way.exp: +f2 => Inl{{==}}; \{Fl.Way.frame: +f2 => Inl{{==}}; \{}}}}} : @+w3: Fl.Way -> @+f2: {Fl.Block.find(Js.Raw(p), g) == Some{Fl.Block{g, w3, n, c}} : Mb()} -> Rn.R(p, Fl.Step.app.enter(Some{Fl.Block{g, w3, n, c}}, d, vs, F), Fl.Step.app.enter(Some{Fl.Block{g, w3, n, Rn.Block.joined(hm, all, g, w3, n, c)}}, d, vs, F))}(w2, its.name(Js.Raw(p), f, g, w2, n, c, e3))); \{}}; \{}}; \{}}; \{}}}; \{}} : @b2: Fl.Block -> @+e3: {Fl.Block.find(Js.Raw(p), f) == Some{b2} : Mb()} -> @h2: Js.Becomes(p, b2, y) -> Rn.R(p, Fl.Step.app.enter(Some{b2}, d, vs, F), Fl.Step.app.enter(Some{y}, d, vs, F))}(x, e, h)
    case Some{_} None{}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)), h)
    case None{} Some{_}:
      Empty.absurd(Rn.R(p, Fl.Step.app.enter(a, d, vs, F), Fl.Step.app.enter(b, d, vs, F)), h)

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
    case Some{Fl.Two{_, _, _}}:
      Inl{{==}}

def eval.if(z: Bool, v: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval.if(z, Js.Raw(p), v, F), Fl.Step.eval.if(z, Js.Mid(p), v, F)):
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

def app(f: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +d: Bool, +x: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.app(Js.Raw(p), d, f, x, F), Fl.Step.app(Js.Mid(p), d, f, x, F)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      app.of(Fl.Block.find(Js.Raw(p), g), Fl.Block.find(Js.Mid(p), g), p, g, d, Fl.Val.con{x, vs}, F, {==}, Js.a_joined_block_is_the_block(p, ok, g))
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

def eval(+p: Fs.Prog, +ok: Ok(p), +v: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.eval(Js.Raw(p), v, F), Fl.Step.eval(Js.Mid(p), v, F)):
  eval.if(Fl.Val.is_data(v), v, p, ok, F)

def apply(xs: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +t: Bool, +f: Fl.Val, +F: Y.Frs()) -> Rn.R(p, Fl.Step.apply(Js.Raw(p), t, f, xs, F), Fl.Step.apply(Js.Mid(p), t, f, xs, F)):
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

def min(a: Fl.Val, b: Fl.Val, +p: Fs.Prog, +ok: Ok(p), +F: Y.Frs()) -> Rn.R(p, Fl.Step.min(a, b, Js.Raw(p), F), Fl.Step.min(a, b, Js.Mid(p), F)):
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
