# selection: a return to a frame that the code holds
# ================================================

import Base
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
import ./terms.bend as Te

# the frame f, with the atoms bs, has the code c
def goes(+p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), hs: Y.Helds(Con{Sl.Held{f, bs}, rest}, g, G, F), +g0: Nt.Fn, +n0: Nat, +c: Fl.Code, 
  +r: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}} : Maybe<&2, Fl.Block>}, +zq: K.Yes(Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs))), ihq: @+c0: Fl.Code -> Ba.Ih(p, z, c0, h, all, G)) ->
  Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code.if(True{}, c), Te.code.of(a, env, n, ws), c1 => Sl.Code.join(z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match hs:
    case Tuple{+vs, Tuple{+F1, Tuple{+ha, Tuple{+hf, hr}}}}:
      +t1 = Ba.At(Sl.Code.join(z, c, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), g, G)
      Rn.old.do(p, Fl.State{Fl.Code.ret{a}, e, F}, t1, t =>
        Rn.with.old(p, Fl.Atom.val(e, a), Fl.Atom.val(e, a), {==}, v => Fl.Step.ret(Js.Raw(p), v, F), t1,
          +v => x => (+t2 = t1; %Equal.sym(Y.Frs(), F, Con{Fl.Frame{f, vs}, F1}, hf) : Rn.Seg(p, Fl.Step.ret(Js.Raw(p), v, _), t2); %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Js.Raw(p), f), Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}}, r) : Rn.Seg(p, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, F1), t2); %Equal.sym(Bool, Nat.is_eq(n0, 1n+Fl.Val.length(vs)), True{}, (%Y.atoms.len(bs, g, vs, ha) : K.Yes(Nat.is_eq(n0, 1n+_)); zq)) : Rn.Seg(p, Fl.Step.start(_, c, Fl.Val.con{v, vs}, F1), t2); ihq(c)(n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, Fl.Val.con{v, vs}, g, F1, (La.inv.len(n, env, ks, ws, e, g, F, G, i), (((%q : Y.Is(_, g, v); (%x : Y.May(_, Sl.Env.sym(env, a), g); Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))), Y.envs.atoms(bs, g, vs, ha)), (La.inv.ks(n, env, ks, ws, e, g, F, G, i), hr)))))))

def held(+z2: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), +g0: Nt.Fn, +n0: Nat, +c: Fl.Code, +e1: {ws == Con{Sl.Held{f, bs}, rest} : La.Hs()},
  +r: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{g0, Fl.Way.frame{}, n0, c}} : Maybe<&2, Fl.Block>}, +zq: {Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs)) == z2 : Bool}, ihq: @+c0: Fl.Code -> Ba.Ih(p, z, c0, h, all, G)) ->
  Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code.if(z2, c), Te.code.of(a, env, n, ws), c1 => Sl.Code.join(z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match z2:
    case False{}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case True{}:
      goes(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, k, as, q, f, bs, rest, (%e1 : Y.Helds(_, g, G, F); La.inv.ws(n, env, ks, ws, e, g, F, G, i)), g0, n0, c, r, zq, ihq)

def block(m: Maybe<&2, Fl.Block>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +f: Nt.Fn, +bs: Y.Atms(), +rest: La.Hs(), +e1: {ws == Con{Sl.Held{f, bs}, rest} : La.Hs()}, +r: {Sl.Block.at(all, f, h) == m : Maybe<&2, Fl.Block>}, ihq: @+c0: Fl.Code -> Ba.Ih(p, z, c0, h, all, G)) ->
  Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Ret.code(Sl.Frame.code(m, 1n+List.length(&2, Fl.Atom, bs)), Te.code.of(a, env, n, ws), c1 => Sl.Code.join(z, c1, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match m:
    case None{}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Some{Fl.Block{+g0, Fl.Way.frame{}, +n0, +c}}:
      held(Nat.is_eq(n0, 1n+List.length(&2, Fl.Atom, bs)), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, k, as, q, f, bs, rest, g0, n0, c, e1, Js.a_block_of_a_home_is_there(p, ok, h, all, home, f, Fl.Block{g0, Fl.Way.frame{}, n0, c}, r), {==}, ihq)

def first(ws0: La.Hs(), +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +ok: En.Ok(p), +home: Js.In(p, h, all), +a: Fl.Atom, +k: List<&2, Word(8n)>, +as: Y.Atms(), +q: {Sl.Env.sym(env, a) == Sl.Sym.ctor{k, as} : Sl.Sym}, +e1: {ws == ws0 : La.Hs()}, ihq: @+c0: Fl.Code -> Ba.Ih(p, z, c0, h, all, G)) ->
  Rn.Seg(p, Ba.At(Fl.Code.ret{a}, e, F), Ba.At(Sl.Held.code(ws0, Te.code.of(a, env, n, ws), h, all, f => bs => rest => Sl.Code.join(z, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), g, G)):
  match ws0:
    case Nil{}:
      In.i.ret(p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case Con{Sl.Held{+f, +bs}, +rest}:
      block(Sl.Block.at(all, f, h), p, z, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, k, as, q, f, bs, rest, e1, {==}, ihq)
