# selection: a step of both codes
# ===============================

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

import ./join_base.bend as Ba
import ../../Flow/proofs/view.bend as Fv

def pick(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +d: Fl.Code, +kc: La.Ks(), hc: @t: E.T(b) -> Y.Knowns(kc, g), ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.pick(b, c, d, e, F), Fl.Step.pick(b, Sl.Code.join(~limits, z, c, n, env, kc, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match b:
    case True{}:
      ihc(n, env, kc, ws, e, g, F, Ba.inv.knows(kc, G, n, env, ks, ws, e, g, F, i, hc({==})))
    case False{}:
      ihd(n, env, ks, ws, e, g, F, i)

def open(~limits: Cfg.Limits, v: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.open(v, c, e, F), Fl.Step.open(v, Sl.Code.join(~limits, z, c, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), g, G)):
  Fv.val.at.f(12n, Data, v, u => Rn.Seg(~limits, p, Fl.Step.open(u, c, e, F), Fl.Step.open(u, Sl.Code.join(~limits, z, c, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), g, G)),
    _ => Rn.Seg(~limits, p, Fl.Step.wrong{}, Fl.Step.wrong{}), _ => r => r, _ => Rn.seg.wrong(~limits, p, Fl.Step.wrong{}), {==},
    x => y => ihc(2n+n, Sl.Syms.more(env, 2n, n), ks, ws, Ba.Snoc2(e, x, y), Ba.Snoc2(g, x, y), F, Ba.inv.two(p, G, x, y, n, env, ks, ws, e, g, F, i)))

def if(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.if(b, Fl.State{c, e, F}), Fl.Step.if(b, Fl.State{Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G})):
  match b:
    case True{}:
      ihc(n, env, ks, ws, e, g, F, i)
    case False{}:
      Rn.seg.stuck(~limits, p)

def split.if(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +x: Fl.Val, +y: Fl.Val, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.if(b, Fl.State{c, Ba.Snoc2(e, x, y), F}), Fl.Step.if(b, Fl.State{Sl.Code.join(~limits, z, c, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), Ba.Snoc2(g, x, y), G})):
  match b:
    case True{}:
      ihc(2n+n, Sl.Syms.more(env, 2n, n), ks, ws, Ba.Snoc2(e, x, y), Ba.Snoc2(g, x, y), F, Ba.inv.two(p, G, x, y, n, env, ks, ws, e, g, F, i))
    case False{}:
      Rn.seg.stuck(~limits, p)

def split(~limits: Cfg.Limits, t: Maybe<&2, Fl.Two>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +q0: Bool, +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.split(q0, t, c, e, F), Fl.Step.split(q0, t, Sl.Code.join(~limits, z, c, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), g, G)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      split.if(~limits, Nt.Bool.is_eq(q0, Cd.Quan.is_dead(q)), p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, x, y, ihc)
    case None{}:
      Rn.seg.stuck(~limits, p)

def unpair(~limits: Cfg.Limits, t: Maybe<&2, Fl.Two>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.unpair(t, c, e, F), Fl.Step.unpair(t, Sl.Code.join(~limits, z, c, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), g, G)):
  match t:
    case Some{Fl.Two{+q, +x, +y}}:
      ihc(3n+n, Sl.Syms.more(env, 3n, n), ks, ws, Ba.Snoc3(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y), Ba.Snoc3(g, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y), F, Ba.inv.three(p, G, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, x, y, n, env, ks, ws, e, g, F, i))
    case None{}:
      Rn.seg.stuck(~limits, p)

def rfl(~limits: Cfg.Limits, v: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.rfl(v, Fl.State{c, e, F}), Fl.Step.rfl(v, Fl.State{Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G})):
  Fv.val.at.f(1n, Data, v, u => Rn.Seg(~limits, p, Fl.Step.rfl(u, Fl.State{c, e, F}), Fl.Step.rfl(u, Fl.State{Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), g, G})),
    _ => Rn.Seg(~limits, p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Rn.seg.stuck(~limits, p), {==}, ihc(n, env, ks, ws, e, g, F, i))

def mat(~limits: Cfg.Limits, v: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +k: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.mat(v, k, c, d, e, F), Fl.Step.mat(v, k, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  Fv.val.at.f(0n, Data, v, u => Rn.Seg(~limits, p, Fl.Step.mat(u, k, c, d, e, F), Fl.Step.mat(u, k, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)),
    _ => Rn.Seg(~limits, p, Fl.Step.stuck{}, Fl.Step.stuck{}), _ => r => r, _ => Rn.seg.stuck(~limits, p), {==},
    j => pick(~limits, Sd.Name.is_eq(j, k), p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, d, ks, t => La.inv.ks(n, env, ks, ws, e, g, F, G, i), ihc, ihd))

def bind(~limits: Cfg.Limits, v: Maybe<&2, Fl.Val>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.bind(v, c, e, F), Fl.Step.bind(v, Sl.Code.join(~limits, z, c, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), g, G)):
  match v:
    case Some{+x}:
      ihc(1n+n, Sl.Syms.more(env, 1n, n), ks, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, Ba.inv.one(p, G, x, n, env, ks, ws, e, g, F, i))
    case None{}:
      Rn.seg.stuck(~limits, p)

def more(~limits: Cfg.Limits, v: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.more(v, c, d, e, F), Fl.Step.more(v, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  Fv.val.at.f2(11n, 12n, Data, v, u => Rn.Seg(~limits, p, Fl.Step.more(u, c, d, e, F), Fl.Step.more(u, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)),
    _ => Rn.Seg(~limits, p, Fl.Step.wrong{}, Fl.Step.wrong{}), _ => r => r, _ => Rn.seg.wrong(~limits, p, Fl.Step.wrong{}), {==},
    ihd(n, env, ks, ws, e, g, F, i), _ => _ => ihc(n, env, ks, ws, e, g, F, i))

def found(~limits: Cfg.Limits, v: Maybe<&2, Fl.Val>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.found(v, c, d, e, F), Fl.Step.found(v, Sl.Code.join(~limits, z, c, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match v:
    case Some{+x}:
      ihc(1n+n, Sl.Syms.more(env, 1n, n), ks, ws, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), F, Ba.inv.one(p, G, x, n, env, ks, ws, e, g, F, i))
    case None{}:
      ihd(n, env, ks, ws, e, g, F, i)

def array(~limits: Cfg.Limits, v: Maybe<&2, Maybe<&2, Fl.Val>>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.array(v, c, d, e, F), Fl.Step.array(v, Sl.Code.join(~limits, z, c, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match v:
    case Some{+x}:
      found(~limits, x, p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, d, ihc, ihd)
    case None{}:
      Rn.seg.wrong(~limits, p, Fl.Step.wrong{})

def test(~limits: Cfg.Limits, v: Maybe<&2, Bool>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +c: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.test(v, c, d, e, F), Fl.Step.test(v, Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match v:
    case Some{+b}:
      pick(~limits, b, p, z, h, all, G, n, env, ks, ws, e, g, F, i, c, d, ks, t => La.inv.ks(n, env, ks, ws, e, g, F, G, i), ihc, ihd)
    case None{}:
      Rn.seg.wrong(~limits, p, Fl.Step.wrong{})

def arm.hit(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +r: Nat, +vs: Fl.Val, +c: Fl.Code, +o: Fl.Code, q: {Nat.is_eq(r, Fl.Val.length(vs)) == b : Bool}, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.arm.hit(b, vs, c, o, e, F), Fl.Step.arm.hit(b, vs, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), g, G)):
  match b:
    case True{}:
      ihc(Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, Fl.Val.append(e, vs), Fl.Val.append(g, vs), F, Ba.inv.app(p, r, vs, G, n, env, ks, ws, e, g, F, i, K.eq.nat(r, Fl.Val.length(vs), q)))
    case False{}:
      iho(n, env, ks, ws, e, g, F, i)

def arm.if(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +r: Nat, +vs: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.arm.if(b, r, vs, c, o, d, e, F), Fl.Step.arm.if(b, r, vs, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match b:
    case True{}:
      arm.hit(~limits, Nat.is_eq(r, Fl.Val.length(vs)), p, z, h, all, G, n, env, ks, ws, e, g, F, i, r, vs, c, o, {==}, ihc, iho)
    case False{}:
      ihd(n, env, ks, ws, e, g, F, i)

def arm.of(~limits: Cfg.Limits, v: Maybe<&2, Fl.View>, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.arm.of(v, k, r, c, o, d, e, F), Fl.Step.arm.of(v, k, r, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  match v:
    case Some{Fl.View{+j, +vs}}:
      arm.if(~limits, Sd.Name.is_eq(j, k), p, z, h, all, G, n, env, ks, ws, e, g, F, i, r, vs, c, o, d, ihc, iho, ihd)
    case None{}:
      Rn.seg.wrong(~limits, p, Fl.Step.wrong{})

def arm(~limits: Cfg.Limits, v: Fl.Val, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +n: Nat, +env: Y.Syms(), +ks: La.Ks(), +ws: La.Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: La.Inv(n, env, ks, ws, e, g, F, G), +k: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, ihc: Ba.Ih(~limits, p, z, c, h, all, G), iho: Ba.Ih(~limits, p, z, o, h, all, G), ihd: Ba.Ih(~limits, p, z, d, h, all, G)) -> Rn.Seg(~limits, p, Fl.Step.arm(v, k, r, c, o, d, e, F), Fl.Step.arm(v, k, r, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)):
  Fv.val.at.f(8n, Data, v, u => Rn.Seg(~limits, p, Fl.Step.arm(u, k, r, c, o, d, e, F), Fl.Step.arm(u, k, r, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)),
    u => Rn.Seg(~limits, p, Fl.Step.arm.of(Fl.Val.view(u), k, r, c, o, d, e, F), Fl.Step.arm.of(Fl.Val.view(u), k, r, Sl.Code.join(~limits, z, c, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), Sl.Code.join(~limits, z, o, n, env, ks, ws, h, all), Sl.Code.join(~limits, z, d, n, env, ks, ws, h, all), g, G)),
    _ => s => Ba.Ih(~limits, p, z, c, h, all, G) -> Ba.Ih(~limits, p, z, o, h, all, G) -> Ba.Ih(~limits, p, z, d, h, all, G) -> s,
    u => ic => io => id => arm.of(~limits, Fl.Val.view(u), p, z, h, all, G, n, env, ks, ws, e, g, F, i, k, r, c, o, d, ic, io, id), {==},
    j => _ => io => id => pick(~limits, Sd.Name.is_eq(j, k), p, z, h, all, G, n, env, ks, ws, e, g, F, i, o, d, ks, t => La.inv.ks(n, env, ks, ws, e, g, F, G, i), io, id))(ihc, iho, ihd)

