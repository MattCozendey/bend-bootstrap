# roles: code that offers calls is valid
# =======================================
#
# Where the main calls a function under a frame that can wait, it may go on with an offer instead, which takes four words more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../codec.bend as Cd
import ../cut.bend as Cu
import ../main.bend as Ma
import ./valid_more.bend as M
import ./valid_need.bend as N
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Join(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

# the program has the offers of fewer than n words
def Offers(n: Nat, +b: Nat, +bs: Nat, +fs: Funs()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+m):
      K.P2(V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, m, bs)}, Nat.add(4n, m))), Offers(m, b, bs, fs))

def offer.if(z: Bool, +n: Nat, +m: Nat, +b: Nat, +bs: Nat, +fs: Funs(), +e: {Nat.is_eq(m, n) == z : Bool}, +l: V.T(Nat.is_lt(m, 1n+n)), here: V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, Nat.add(4n, n))),
  next: V.T(Nat.is_lt(m, n)) -> V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, m, bs)}, Nat.add(4n, m)))) -> V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, m, bs)}, Nat.add(4n, m))):
  match z:
    case True{}:
      %Equal.sym(Nat, m, n, K.eq.nat(m, n, e)) : V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, _, bs)}, Nat.add(4n, _)))
      here
    case False{}:
      next(K.lt.before(m, n, l, e))

def offer.at(n: Nat, +m: Nat, +b: Nat, +bs: Nat, +fs: Funs(), h: Offers(n, b, bs, fs), +l: V.T(Nat.is_lt(m, n))) -> V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, m, bs)}, Nat.add(4n, m))):
  match n h:
    case 0n _:
      K.lt.zero(V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Ma.Code.offer(b, m, bs)}, Nat.add(4n, m))), m, l)
    case 1n+(+p) Tuple{here, rest}:
      offer.if(Nat.is_eq(m, p), p, m, b, bs, fs, {==}, l, here, x => offer.at(p, m, b, bs, fs, rest, x))

# The words of an offer
# ---------------------

def all.app(es: List<&2, Nt.Exp>, +xs: List<&2, Nt.Exp>, +n: Nat, +h: V.T(Nt.Exp.all_valid(es, n)), +g: V.T(Nt.Exp.all_valid(xs, n))) -> V.T(Nt.Exp.all_valid(List.append(&2, Nt.Exp, es, xs), n)):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      +a = Nt.Exp.is_valid(e, n)
      +r = Nt.Exp.all_valid(rest, n)
      K.and.i(a, Nt.Exp.all_valid(List.append(&2, Nt.Exp, rest, xs), n), K.and.l(a, r, h), all.app(rest, xs, n, K.and.r(a, r, h), g))

def len.four(es: List<&2, Nt.Exp>, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Exp, +d: Nt.Exp) -> {Nat.add(4n, List.length(&2, Nt.Exp, es)) == List.length(&2, Nt.Exp, List.append(&2, Nt.Exp, es, [a, b, c, d])) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(4n, List.length(&2, Nt.Exp, rest)), List.length(&2, Nt.Exp, List.append(&2, Nt.Exp, rest, [a, b, c, d])), len.four(rest, a, b, c, d))

def u32.ok(x: U32, +n: Nat) -> V.T(Nt.Exp.is_valid(Cd.Exp.u32(x), n)):
  match x:
    case U32{_}:
      {==}

# the header of the call that waits
def head.ok(+m: Nat, +g: Nt.Fn, +l: V.T(Nat.is_lt(m, Ma.Args.most()))) -> V.T(Nt.Wd.is_const(Nt.Wd.hdr{Nat.add(2n, m), g})):
  %Equal.sym(Bool, Nt.Wd.is_const(Nt.Wd.hdr{2n+m, g}), Nat.is_le(2n+m, Nt.Cell.limit()), Nh.is_const.hdr(2n+m, g)) : V.T(_)
  K.le.trans(2n+m, 26n, Nt.Cell.limit(), K.lt.weak(m, 24n, l), {==})

def offer.ok(+b: Nat, +bs: Nat, +x: U32, +mask: U32, +w: Nt.Fn, +g: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat, +gs: Funs(), +ds: Nats(), +off: Offers(Ma.Args.most(), b, bs, gs), +l: V.T(Nat.is_lt(List.length(&2, Nt.Exp, es), Ma.Args.most())), +he: V.T(Nt.Exp.all_valid(es, n))) ->
  V.T(Nt.Ins.is_valid(Rt.Go(Ma.Code.offer(b, List.length(&2, Nt.Exp, es), bs), List.append(&2, Nt.Exp, es, [Rt.W(Nt.Wd.hdr{Nat.add(2n, List.length(&2, Nt.Exp, es)), g}), Cd.Exp.u32(x), Cd.Exp.u32(mask), Rt.W(Nt.Wd.fun{w})])), n, gs, ds, 14n)):
  +m = List.length(&2, Nt.Exp, es)
  +a = {Rt.W(Nt.Wd.hdr{Nat.add(2n, m), g}) : Nt.Exp}
  +xs = {[a, Cd.Exp.u32(x), Cd.Exp.u32(mask), Rt.W(Nt.Wd.fun{w})] : List<&2, Nt.Exp>}
  +f = {Nt.Fn.rt{Ma.Code.offer(b, m, bs)} : Nt.Fn}
  +all = Nt.Exp.all_valid(List.append(&2, Nt.Exp, es, xs), n)
  +has = Nt.Fun.is_in(gs, f, Nat.add(4n, m))
  %len.four(es, a, Cd.Exp.u32(x), Cd.Exp.u32(mask), Rt.W(Nt.Wd.fun{w})) : V.T(all && Nt.Fun.is_in(gs, f, _) && Nat.is_le(Nt.Fn.depth(f, ds), 14n))
  K.and.i(all && has, Nat.is_le(Nt.Fn.depth(f, ds), 14n), K.and.i(all, has, all.app(es, xs, n, he, K.and.i(Nt.Wd.is_const(Nt.Wd.hdr{Nat.add(2n, m), g}), Nt.Exp.is_valid(Cd.Exp.u32(x), n) && (Nt.Exp.is_valid(Cd.Exp.u32(mask), n) && True{}), head.ok(m, g, l),
      K.and.i(Nt.Exp.is_valid(Cd.Exp.u32(x), n), Nt.Exp.is_valid(Cd.Exp.u32(mask), n) && True{}, u32.ok(x, n), K.and.i(Nt.Exp.is_valid(Cd.Exp.u32(mask), n), True{}, u32.ok(mask, n), {==})))), offer.at(Ma.Args.most(), m, b, bs, gs, off, l)),
    V.min.le(Maybe.default(&2, Nat, List.get(&2, Nat, ds, Ma.Code.offer(b, m, bs)), Nt.Call.limit()), Nt.Call.limit()))

def jump.ok(ok: Bool, w: Maybe<&2, Ma.Waiter>, +b: Nat, +bs: Nat, +g: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat, +gs: Funs(), +ds: Nats(), +off: Offers(Ma.Args.most(), b, bs, gs), +l: {Nat.is_lt(List.length(&2, Nt.Exp, es), Ma.Args.most()) == ok : Bool},
  +h: V.T(Nt.Ins.is_valid(Nt.Ins.jump{g, es}, n, gs, ds, 14n))) -> V.T(Nt.Ins.is_valid(Ma.Site.jump(ok, b, bs, w, g, es, List.length(&2, Nt.Exp, es)), n, gs, ds, 14n)):
  match ok w:
    case True{} Some{Ma.Waiter{_, +x, +mask, +f}}:
      +m = List.length(&2, Nt.Exp, es)
      +has = Nt.Fun.is_in(gs, g, m)
      +dep = Nat.is_le(Nt.Fn.depth(g, ds), 14n)
      +all = Nt.Exp.all_valid(es, n)
      +o = Nt.Ins.is_valid(Rt.Go(Ma.Code.offer(b, m, bs), List.append(&2, Nt.Exp, es, [Rt.W(Nt.Wd.hdr{Nat.add(2n, m), g}), Cd.Exp.u32(x), Cd.Exp.u32(mask), Rt.W(Nt.Wd.fun{f})])), n, gs, ds, 14n)
      K.and.i(o, all && has && dep, offer.ok(b, bs, x, mask, f, g, es, n, gs, ds, off, l, K.and.l(all, has, K.and.l(all && has, dep, h))), h)
    case True{} None{}:
      h
    case False{} None{}:
      h
    case False{} Some{_}:
      h

# Code
# ----

def Code(c: Nt.Ins, n: Nat, +fs: Funs(), +ds: Nats()) -> Data:
  V.T(Nt.Ins.is_valid(c, n, fs, ds, 14n))

def site.ok(c: Nt.Ins, +b: Nat, +bs: Nat, +ws: List<&2, Ma.Waiter>, +n: Nat, +hs: List<&2, Ma.Held>, +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Offers(Ma.Args.most(), b, bs, gs), +h: Code(c, n, fs, ds)) ->
  Code(Ma.Site.ins(c, b, bs, ws, n, hs), n, gs, Join(ds, zs)):
  match c:
    case Nt.Ins.let{+x, +d}:
      M.and.more(Nt.Exp.is_valid(x, n), Nt.Ins.is_valid(d, 1n+n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, 1n+n, hs), 1n+n, gs, Join(ds, zs), 14n), z => site.ok(d, b, bs, ws, 1n+n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.cell{+t, +es, +d}:
      M.and.more(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(d, 1n+n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, 1n+n, Ma.Held.add(n, Maybe.bind(&2, Nt.Fn, Ma.Waiter, Cu.Frame.fn(t, es), f => Ma.Waits.find(ws, f)), hs)), 1n+n, gs, Join(ds, zs), 14n), z => site.ok(d, b, bs, ws, 1n+n, Ma.Held.add(n, Maybe.bind(&2, Nt.Fn, Ma.Waiter, Cu.Frame.fn(t, es), f => Ma.Waits.find(ws, f)), hs), fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.store{+a, +i, +x, +d}:
      M.and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Ins.is_valid(d, n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, n, hs), n, gs, Join(ds, zs), 14n), z => site.ok(d, b, bs, ws, n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.set{+i, +x, +d}:
      M.and.more(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(x, n), Nt.Ins.is_valid(d, n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, n, hs), n, gs, Join(ds, zs), 14n), z => site.ok(d, b, bs, ws, n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.put{+a, +y, +x, +d}:
      S.ins.sub(Nt.Ins.put{a, y, x, d}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.grow{+x, +d}:
      S.ins.sub(Nt.Ins.grow{x, d}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.flat_get{+x, +d}:
      S.ins.sub(Nt.Ins.flat_get{x, d}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.flat_set{+a, +x, +d}:
      S.ins.sub(Nt.Ins.flat_set{a, x, d}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.flat_grow{+x, +d}:
      S.ins.sub(Nt.Ins.flat_grow{x, d}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.call{+u, +es, +d}:
      M.and.both(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), gs, Join(ds, zs), 14n), Nt.Ins.is_valid(d, 1n+n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, 1n+n, hs), 1n+n, gs, Join(ds, zs), 14n),
        z => S.call.sub(u, List.length(&2, Nt.Exp, es), fs, gs, ds, zs, 14n, s, z), z => site.ok(d, b, bs, ws, 1n+n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      M.and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), gs, Join(ds, zs), 14n), Nt.Ins.is_valid(d, 1n+n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, 1n+n, hs), 1n+n, gs, Join(ds, zs), 14n),
        z => S.call.sub(u, List.length(&2, Nt.Exp, es), fs, gs, ds, zs, 14n, s, z), z => site.ok(d, b, bs, ws, 1n+n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.if{+o, +x, +y, +a, +d}:
      M.and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(a, b, bs, ws, n, hs), n, gs, Join(ds, zs), 14n),
        Nt.Ins.is_valid(d, n, fs, ds, 14n), Nt.Ins.is_valid(Ma.Site.ins(d, b, bs, ws, n, hs), n, gs, Join(ds, zs), 14n), z => site.ok(a, b, bs, ws, n, hs, fs, gs, ds, zs, s, off, z), z => site.ok(d, b, bs, ws, n, hs, fs, gs, ds, zs, s, off, z), h)
    case Nt.Ins.jump{+f, +es}:
      jump.ok(Nat.is_lt(List.length(&2, Nt.Exp, es), Ma.Args.most()), Ma.Helds.find(hs, Ma.Exps.last(es)), b, bs, f, es, n, gs, Join(ds, zs), off, {==}, S.ins.sub(Nt.Ins.jump{f, es}, n, fs, gs, ds, zs, 14n, s, h))
    case Nt.Ins.goto{+x, +es}:
      S.ins.sub(Nt.Ins.goto{x, es}, n, fs, gs, ds, zs, 14n, s, h)
    case Nt.Ins.ret{+x}:
      h
    case Nt.Ins.trap{}:
      {==}

def ends(fs: Funs()) -> Nats():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{14n, ends(rest)}

# the functions of a home, with their sites
def sites.ok(as: Funs(), +b: Nat, +bs: Nat, +ws: List<&2, Ma.Waiter>, +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Offers(Ma.Args.most(), b, bs, gs), h: N.Are(as, ends(as), fs, ds)) ->
  N.Are(Ma.Funs.site(as, b, bs, ws), ends(as), gs, Join(ds, zs)):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{_, +n, +c}, +rest} Tuple{Tuple{a, g}, r}:
      ((a, site.ok(c, b, bs, ws, n, Nil{}, fs, gs, ds, zs, s, off, g)), sites.ok(rest, b, bs, ws, fs, gs, ds, zs, s, off, r))
