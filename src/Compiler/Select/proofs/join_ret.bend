# selection: a return to a frame that the code holds
# ================================================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_last.bend as La
import ./join_end.bend as En
import ./join_base.bend as Ba
import ./join_ins.bend as In

def frame(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +ks: La.Ks(), +rest: La.Hs(), +g: Fl.Val, +F: Y.Frs(), +F1: Y.Frs(), +k: List<&2, Word(8n)>, +as: Y.Atms(), +f: Nt.Fn, +bs: Y.Atms(), +vs: Fl.Val, +v: Fl.Val, +g0: Nt.Fn, +n0: Nat, +c: Fl.Code, +hf: {F == Con{Fl.Frame{f, vs}, F1} : Y.Frs()},
  +r: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}} : Maybe<&2, Fl.Block>}, +l: {Nat.is_eq(n0, 1n+Fl.Val.length(vs)) == True{} : Bool},
  +j: La.Inv(n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, Fl.Val.con{v, vs}, g, F1, G), ih: Ba.Ih(~limits, p, z, c, h, all, G)) ->
  Rn.Seg(~limits, p, Fl.Step.ret(Js.Raw(p), v, F), Ba.At(Sl.Code.join(~limits, z, c, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), g, G)):
  +t = Ba.At(Sl.Code.join(~limits, z, c, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), g, G)
  %Equal.sym(Y.Frs(), F, Con{Fl.Frame{f, vs}, F1}, hf) : Rn.Seg(~limits, p, Fl.Step.ret(Js.Raw(p), v, _), t)
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Js.Raw(p), f), Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}}, r) : Rn.Seg(~limits, p, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, F1), t)
  %Equal.sym(Bool, Nat.is_eq(n0, 1n+Fl.Val.length(vs)), True{}, l) : Rn.Seg(~limits, p, Fl.Step.start(_, c, Fl.Val.con{v, vs}, F1), t)
  ih(n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, Fl.Val.con{v, vs}, g, F1, j)

# the frame f, with the atoms bs, has the code c
def goes(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), hs: Y.Helds(Con{Sl.Held{f, bs}, rest}, g, G, F), +g0: Nt.Fn, +n0: Nat, +c: Fl.Code,
  +r: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}} : Maybe<&2, Fl.Block>}, +zq: {Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs)) == True{} : Bool}, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code.if(True{}, c), Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), c1 => Sl.Code.join(~limits, z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match hs:
    case Tuple{+vs, Tuple{+F1, Tuple{+ha, Tuple{+hf, hr}}}}:
      Rn.old.do(~limits, p, Fl.State{Fl.Code.ret{a}, e, F}, Ba.At(Sl.Code.join(~limits, z, c, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), g, G), t =>
        Rn.with.old(~limits, p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, v => Fl.Step.ret(Js.Raw(p), v, F), Ba.At(Sl.Code.join(~limits, z, c, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), g, G),
          +v => +x => frame(~limits, p, z, h, all, G, n, ks, rest, g, F, F1, k, as, f, bs, vs, v, g0, n0, c, hf, r,
            (%Y.atoms.len(bs, g, vs, ha) : {Nat.is_eq(n0, 1n+_) == True{} : Bool}; zq),
            (La.inv.len(n, env, ks, ws, e, g, F, G, i), (((%q : Y.Is(_, g, v); Y.level.is(a, env, e, g, v, La.inv.env(n, env, ks, ws, e, g, F, G, i), x)), Y.envs.atoms(bs, g, vs, ha)), (La.inv.ks(n, env, ks, ws, e, g, F, G, i), hr))),
            ihq(c))))

def held(~limits: Cfg.Limits, +z2: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), +g0: Nt.Fn, +n0: Nat, +c: Fl.Code, +e1: {ws == Con{Sl.Held{f, bs}, rest} : La.Hs()},
  +r: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}} : Maybe<&2, Fl.Block>}, +zq: {Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs)) == z2 : Bool}, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code.if(z2, c), Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), c1 => Sl.Code.join(~limits, z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match z2:
    case False{}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case True{}:
      goes(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, a, k, as, q, f, bs, rest, (%e1 : Y.Helds(_, g, G, F); La.inv.ws(n, env, ks, ws, e, g, F, G, i)), g0, n0, c, r, zq, ihq)

def block(~limits: Cfg.Limits, m: Maybe<&2, Fl.Block>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), +e1: {ws == Con{Sl.Held{f, bs}, rest} : La.Hs()}, +r: {Sl.Block.at(all, f, h) == m : Maybe<&2, Fl.Block>}, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code(m, 1n+List.length(&2, Fl.Atom, bs)), Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), c1 => Sl.Code.join(~limits, z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match m:
    case None{}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{+g0, Fl.Way.frame{}, +n0, +c}}:
      held(~limits, Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs)), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a, k, as, q, f, bs, rest, g0, n0, c, e1, Js.a_block_of_a_home_is_there(p, ok, h, all, home, f, Fl.Block{g0, Fl.Way.frame{}, n0, c}, r), {==}, ihq)

def first(~limits: Cfg.Limits, ws0: La.Hs(), +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +e1: {ws == ws0 : La.Hs()}, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Held.code(ws0, Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, z, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match ws0:
    case Nil{}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Con{Sl.Held{+f, +bs}, +rest}:
      block(~limits, Sl.Block.at(all, f, h), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, k, as, q, f, bs, rest, e1, {==}, ihq)

def sym(~limits: Cfg.Limits, s: Sl.Sym, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +q: {Sl.Env.sym(env, a) == s : Sl.Sym}, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Sym.code(s, k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, z, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}))), g, G)):
  match s:
    case Sl.Sym.atom{_}:
      In.i.ret(~limits, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Sl.Sym.ctor{+k, +as}:
      first(~limits, ws, p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, k, as, q, {==}, ihq)

# LAW: a return, when z is not over
def ret(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, ihq: @+c0: Fl.Code -> Ba.Ih(~limits, p, z, c0, h, all, G)) ->
  Rn.Seg(~limits, p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Sym.code(Sl.Env.sym(env, a), k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, z, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}))), g, G)):
  sym(~limits, Sl.Env.sym(env, a), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, {==}, ihq)
