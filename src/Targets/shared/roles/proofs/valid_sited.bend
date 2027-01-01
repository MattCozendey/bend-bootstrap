# roles: a home with second codes
# ===============================
#
# A function of the main that pushes a frame may get a second code, a function past the last one of its home (Ma.Fun.site). Each has the name
# of its place, and both are valid.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/valid_fun.bend as Vf
import ../main.bend as Ma
import ./valid_grow.bend as G
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_site.bend as Si
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Ws() -> Data:
  List<&2, Ma.Waiter>

def Fst(s: Ma.Sited) -> Funs():
  match s:
    case Ma.Sited{fs, _}:
      fs

def Snd(s: Ma.Sited) -> Funs():
  match s:
    case Ma.Sited{_, gs}:
      gs

# the code of a function, by its form
def cases(c: Nt.Ins, -P: Nt.Ins -> Ma.Sited -> Type, +f: Nt.Fn, +n: Nat, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), plain: @+c: Nt.Ins -> P(c, Ma.Sited{[Nt.Fun{f, n, c}], Nil{}}),
  site: @+m: Nt.Exp -> @+h: Nt.Ins -> @+c: Nt.Ins -> P(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, h, c}, Ma.Fun.site.if(Ma.Site.has(c, ws, n, Nil{}), f, n, m, h, c, k, b, bs, ws))) -> P(c, Ma.Fun.site(Nt.Fun{f, n, c}, k, b, bs, ws)):
  match c:
    case Nt.Ins.let{+x0, +x1}:
      plain(Nt.Ins.let{x0, x1})
    case Nt.Ins.if{Nt.Test.eq{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.eq{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.loc{+e0}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.loc{e0}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.imm{+e0}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.imm{e0}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{0n}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{0n}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, +y, +a, +d}:
      site(y, a, d)
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{2n+(+e0)}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{2n+e0}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.load{+e0, +e1}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.load{e0, e1}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.field{+e0, +e1, +e2}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.field{e0, e1, e2}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.byte{+e0, +e1}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.byte{e0, e1}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.op{+e0, +e1, +e2}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.op{e0, e1, e2}, y, a, d})
    case Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.if{+e0, +e1, +e2, +e3, +e4}, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.if{e0, e1, e2, e3, e4}, y, a, d})
    case Nt.Ins.if{Nt.Test.is_ctor{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.is_ctor{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.ctor{+t0}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.ctor{t0}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.count{+t0, +t1}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.count{t0, t1}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.exact{+t0, +t1}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.exact{t0, t1}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.is_pair{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.is_pair{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.pair{+t0}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.pair{t0}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.live{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.live{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.fun{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.fun{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.exp{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.exp{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.is_lab{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.is_lab{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.lab{+t0}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.lab{t0}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.same{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.same{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.rfl{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.rfl{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.nil{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.nil{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.con{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.con{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.none{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.none{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.small{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.small{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.bits{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.bits{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.num{+t0}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.num{t0}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.rel{+t0}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.rel{t0}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.ptr{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.ptr{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.data{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.data{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.fwd{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.fwd{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.arr{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.arr{}, x, y, a, d})
    case Nt.Ins.if{Nt.Test.unique{}, +x, +y, +a, +d}:
      plain(Nt.Ins.if{Nt.Test.unique{}, x, y, a, d})
    case Nt.Ins.cell{+x0, +x1, +x2}:
      plain(Nt.Ins.cell{x0, x1, x2})
    case Nt.Ins.call{+x0, +x1, +x2}:
      plain(Nt.Ins.call{x0, x1, x2})
    case Nt.Ins.fix{+x0, +x1, +x2, +x3, +x4, +x5, +x6}:
      plain(Nt.Ins.fix{x0, x1, x2, x3, x4, x5, x6})
    case Nt.Ins.store{+x0, +x1, +x2, +x3}:
      plain(Nt.Ins.store{x0, x1, x2, x3})
    case Nt.Ins.set{+x0, +x1, +x2}:
      plain(Nt.Ins.set{x0, x1, x2})
    case Nt.Ins.put{+x0, +x1, +x2, +x3}:
      plain(Nt.Ins.put{x0, x1, x2, x3})
    case Nt.Ins.grow{+x0, +x1}:
      plain(Nt.Ins.grow{x0, x1})
    case Nt.Ins.flat_get{+x0, +x1}:
      plain(Nt.Ins.flat_get{x0, x1})
    case Nt.Ins.flat_set{+x0, +x1, +x2}:
      plain(Nt.Ins.flat_set{x0, x1, x2})
    case Nt.Ins.flat_grow{+x0, +x1}:
      plain(Nt.Ins.flat_grow{x0, x1})
    case Nt.Ins.jump{+x0, +x1}:
      plain(Nt.Ins.jump{x0, x1})
    case Nt.Ins.goto{+x0, +x1}:
      plain(Nt.Ins.goto{x0, x1})
    case Nt.Ins.ret{+x0}:
      plain(Nt.Ins.ret{x0})
    case Nt.Ins.trap{}:
      plain(Nt.Ins.trap{})

# The names
# ---------

def named.app(xs: Funs(), +ys: Funs(), +h: Nt.Home, +u: Nat, +a: G.Named(xs, h, u), +b: G.Named(ys, h, Nat.add(R.Len(xs), u))) -> G.Named(R.Cat(xs, ys), h, u):
  match xs a b:
    case Nil{} _ +b:
      b
    case Con{Nt.Fun{+f, +n, +c}, +r} +a +b:
      +x = Nt.Fn.is_eq(f, Nt.Home.fn(h, u))
      +y = Nt.Fun.are_of(r, h, 1n+u)
      K.and.i(x, Nt.Fun.are_of(R.Cat(r, ys), h, 1n+u), K.and.l(x, y, a), named.app(r, ys, h, 1n+u, K.and.r(x, y, a), (%G.add.succ(R.Len(r), u) : G.Named(ys, h, _); b)))

# r has the functions fs, with other codes, and second codes from the number u on
def Names(+fs: Funs(), +h: Nt.Home, +u: Nat, r: Ma.Sited) -> Data:
  K.P2(V.T(R.are.same(fs, Fst(r))), G.Named(Snd(r), h, u))

def same.one(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +gs: Funs(), h: V.T(R.are.same(fs, gs))) -> V.T(R.are.same(Con{Nt.Fun{f, n, c}, fs}, Con{Nt.Fun{f, n, d}, gs})):
  K.and.i(Nt.Fn.is_eq(f, f) && Nat.is_eq(n, n), R.are.same(fs, gs), K.and.i(Nt.Fn.is_eq(f, f), Nat.is_eq(n, n), Same.fn.refl(f), K.eq.refl(n)), h)

def names.if(ok: Bool, +f: Nt.Fn, +n: Nat, +m: Nt.Exp, +a: Nt.Ins, +c: Nt.Ins, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws()) ->
  Names([Nt.Fun{f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, a, c}}], h, u, Ma.Fun.site.if(ok, f, n, m, a, c, Nt.Home.fn(h, u), b, bs, ws)):
  match ok:
    case True{}:
      (same.one(f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, a, c}, Rt.Lt(Rt.Reg(Nt.Reg.next()), m, Rt.Lt(Rt.Reg(Nt.Reg.lim()), m, a, Nt.Ins.jump{Nt.Home.fn(h, u), Sl.Exp.locs(n, 0n, Nil{})}), c), Nil{}, Nil{}, {==}),
        K.and.i(Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, u)), True{}, Same.fn.refl(Nt.Home.fn(h, u)), {==}))
    case False{}:
      (same.one(f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, a, c}, Rt.Lt(Rt.Reg(Nt.Reg.lim()), m, a, c), Nil{}, Nil{}, {==}), {==})

def names.one(f: Nt.Fun, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws()) -> Names([f], h, u, Ma.Fun.site(f, Nt.Home.fn(h, u), b, bs, ws)):
  match f:
    case Nt.Fun{+f, +n, +c}:
      cases(c, c => r => Names([Nt.Fun{f, n, c}], h, u, r), f, n, Nt.Home.fn(h, u), b, bs, ws, c => (same.one(f, n, c, c, Nil{}, Nil{}, {==}), {==}), m => a => c => names.if(Ma.Site.has(c, ws, n, Nil{}), f, n, m, a, c, h, u, b, bs, ws))

def same.app(xs: Funs(), ys: Funs(), +as: Funs(), +bs: Funs(), +a: V.T(R.are.same(xs, ys)), +b: V.T(R.are.same(as, bs))) -> V.T(R.are.same(R.Cat(xs, as), R.Cat(ys, bs))):
  match xs ys a:
    case Nil{} Nil{} _:
      b
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +a:
      +x = Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m)
      K.and.i(x, R.are.same(R.Cat(r, as), R.Cat(s, bs)), K.and.l(x, R.are.same(r, s), a), same.app(r, s, as, bs, K.and.r(x, R.are.same(r, s), a), b))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} a:
      K.ff(V.T(R.are.same(as, R.Cat(Con{Nt.Fun{g, m, d}, s}, bs))), a)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} a:
      K.ff(V.T(R.are.same(R.Cat(Con{Nt.Fun{f, n, c}, r}, as), bs)), a)

def names.both(+xs: Funs(), +ys: Funs(), +fs: Funs(), +gs: Funs(), r: Ma.Sited, +h: Nt.Home, +u: Nat, a: Names(xs, h, u, Ma.Sited{fs, gs}), b: Names(ys, h, Nat.add(R.Len(gs), u), r)) -> Names(R.Cat(xs, ys), h, u, Ma.Sited.both(Ma.Sited{fs, gs}, r)):
  match r a b:
    case Ma.Sited{+fs2, +gs2} Tuple{+a, +c} Tuple{+b, +d}:
      (same.app(xs, fs, ys, fs2, a, b), named.app(gs, gs2, h, u, c, d))

def names.add(+xs: Funs(), +ys: Funs(), s: Ma.Sited, +h: Nt.Home, +u: Nat, more: Nat -> Ma.Sited, a: Names(xs, h, u, s), b: @+v: Nat -> Names(ys, h, v, more(v))) -> Names(R.Cat(xs, ys), h, u, Ma.Sited.add(s, u, more)):
  match s a:
    case Ma.Sited{+fs, +gs} a:
      +v = Nat.add(R.Len(gs), u)
      names.both(xs, ys, fs, gs, more(v), h, u, a, b(v))

def names(fs: Funs(), +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws()) -> Names(fs, h, u, Ma.Funs.site(fs, h, u, b, bs, ws)):
  match fs:
    case Nil{}:
      ({==}, {==})
    case Con{+f, +rest}:
      names.add([f], rest, Ma.Fun.site(f, Nt.Home.fn(h, u), b, bs, ws), h, u, v => Ma.Funs.site(rest, h, v, b, bs, ws), names.one(f, h, u, b, bs, ws), v => names(rest, h, v, b, bs, ws))

def ext.of(+fs: Funs(), r: Ma.Sited, +h: Nt.Home, a: Names(fs, h, R.Len(fs), r)) -> G.Ext(fs, Ma.Sited.all(r), h, 0n):
  match r a:
    case Ma.Sited{+as, +gs} Tuple{+e, +n}:
      %K.app.nil(Nt.Fun, fs) : G.Ext(_, R.Cat(as, gs), h, 0n)
      R.ext.head(fs, as, Nil{}, gs, h, 0n, e, (%Equal.sym(Nat, Nat.add(R.Len(fs), 0n), R.Len(fs), G.add.zero(R.Len(fs))) : G.Ext(Nil{}, gs, h, _); n))

# FACT: a home has its functions, and those of the second codes with the names of their places
def ext(+fs: Funs(), +h: Nt.Home, +b: Nat, +bs: Nat, +ws: Ws()) -> G.Ext(fs, Ma.Sited.all(Ma.Funs.site(fs, h, R.Len(fs), b, bs, ws)), h, 0n):
  ext.of(fs, Ma.Funs.site(fs, h, R.Len(fs), b, bs, ws), h, names(fs, h, R.Len(fs), b, bs, ws))

# The codes
# ---------

def sub.l(xs: Funs(), +ys: Funs(), +gs: Funs(), h: S.Sub(R.Cat(xs, ys), gs)) -> S.Sub(xs, gs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{_, _, _}, +r} Tuple{x, h}:
      (x, sub.l(r, ys, gs, h))

def sub.r(xs: Funs(), +ys: Funs(), +gs: Funs(), h: S.Sub(R.Cat(xs, ys), gs)) -> S.Sub(ys, gs):
  match xs h:
    case Nil{} h:
      h
    case Con{Nt.Fun{_, _, _}, +r} Tuple{_, h}:
      sub.r(r, ys, gs, h)

def Ok(r: Ma.Sited, +gs: Funs(), +ds: Nats()) -> Data:
  K.P2(N.Are(Fst(r), Si.ends(Fst(r)), gs, ds), N.Are(Snd(r), Si.ends(Snd(r)), gs, ds))

def lt.add(+p: Nat, +i: Nat) -> V.T(Nat.is_lt(i, 1n+Nat.add(p, i))):
  K.le.lt.lt(i, Nat.add(p, i), 1n+Nat.add(p, i), K.le.right(p, i), K.lt.next(Nat.add(p, i)))

def locs.ok(n: Nat, +i: Nat, +m: Nat, +e: {Nat.add(n, i) == m : Nat}) -> V.T(Nt.Exp.all_valid(Sl.Exp.locs(n, i, Nil{}), m)):
  match n e:
    case 0n _:
      {==}
    case 1n+(+p) +e:
      K.and.i(Nat.is_lt(i, m), Nt.Exp.all_valid(Sl.Exp.locs(p, 1n+i, Nil{}), m), (%e : V.T(Nat.is_lt(i, _)); lt.add(p, i)), locs.ok(p, 1n+i, m, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), m, Equal.sym(Nat, 1n+Nat.add(p, i), Nat.add(p, 1n+i), G.add.succ(p, i)), e)))

def deep(f: Nt.Fn, +ds: Nats()) -> V.T(Nat.is_le(Nt.Fn.depth(f, ds), 14n)):
  match f:
    case Nt.Fn.rt{+u}:
      V.min.le(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), Nt.Call.limit()), Nt.Call.limit())
    case Nt.Fn.def{_, _, _}:
      {==}

# the jump to the second code
def jump.ok(+k: Nt.Fn, +n: Nat, +gs: Funs(), +ds: Nats(), +i: S.In(gs, k, n)) -> V.T(Nt.Ins.is_valid(Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}, n, gs, ds, 14n)):
  +es = Sl.Exp.locs(n, 0n, Nil{})
  +all = Nt.Exp.all_valid(es, n)
  +len = {Equal.trans(Nat, List.length(&2, Nt.Exp, es), Nat.add(n, 0n), n, Vf.locs.length(n, 0n, Nil{}), G.add.zero(n)) : {List.length(&2, Nt.Exp, es) == n : Nat}}
  K.and.i(all && Nt.Fun.is_in(gs, k, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(k, ds), 14n), K.and.i(all, Nt.Fun.is_in(gs, k, List.length(&2, Nt.Exp, es)), locs.ok(n, 0n, n, G.add.zero(n)),
    (%Equal.sym(Nat, List.length(&2, Nt.Exp, es), n, len) : V.T(Nt.Fun.is_in(gs, k, _)); i)), deep(k, ds))

def Valid(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: Nats()) -> Data:
  V.T(Nt.Ins.is_valid(c, n, fs, ds, 14n))

def ok.if(ok: Bool, +f: Nt.Fn, +n: Nat, +m: Nt.Exp, +a: Nt.Ins, +c: Nt.Ins, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, bs, gs),
  +few: V.T(Nat.is_lt(n, Nt.Fun.limit())), +h: Valid(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, a, c}, n, fs, ds), i: S.Sub(Snd(Ma.Fun.site.if(ok, f, n, m, a, c, k, b, bs, ws)), gs)) -> Ok(Ma.Fun.site.if(ok, f, n, m, a, c, k, b, bs, ws), gs, R.Join(ds, zs)):
  match ok i:
    case True{} Tuple{+i, _}:
      +es = R.Join(ds, zs)
      +j = {Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})} : Nt.Ins}
      +vm = Nt.Exp.is_valid(m, n)
      +va = Nt.Ins.is_valid(a, n, fs, ds, 14n)
      +vc = Nt.Ins.is_valid(c, n, fs, ds, 14n)
      +wa = Nt.Ins.is_valid(a, n, gs, es, 14n)
      +wc = Nt.Ins.is_valid(c, n, gs, es, 14n)
      +hl = {K.and.l(vm && va, vc, h) : V.T(vm && va)}
      +hc = {K.and.r(vm && va, vc, h) : V.T(vc)}
      +hm = {K.and.l(vm, va, hl) : V.T(vm)}
      +ga = {S.ins.sub(a, n, fs, gs, ds, zs, 14n, s, K.and.r(vm, va, hl)) : V.T(wa)}
      +in = Nt.Ins.is_valid(j, n, gs, es, 14n)
      (((few, K.and.i(vm && (vm && wa && in), wc, K.and.i(vm, vm && wa && in, hm, K.and.i(vm && wa, in, K.and.i(vm, wa, hm, ga), jump.ok(k, n, gs, es, i))), S.ins.sub(c, n, fs, gs, ds, zs, 14n, s, hc))), Unit{}),
        ((few, Si.site.ok(c, b, bs, ws, n, Nil{}, fs, gs, ds, zs, s, off, hc)), Unit{}))
    case False{} _:
      (((few, S.ins.sub(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, a, c}, n, fs, gs, ds, zs, 14n, s, h)), Unit{}), Unit{})

def ok.one(f: Nt.Fun, +k: Nt.Fn, +b: Nat, +bs: Nat, +ws: Ws(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, bs, gs),
  h: N.Is(f, 14n, fs, ds), i: S.Sub(Snd(Ma.Fun.site(f, k, b, bs, ws)), gs)) -> Ok(Ma.Fun.site(f, k, b, bs, ws), gs, R.Join(ds, zs)):
  match f h i:
    case Nt.Fun{+f, +n, +c} Tuple{+few, +h} i:
      cases(c, c => r => (@+h: Valid(c, n, fs, ds) -> S.Sub(Snd(r), gs) -> Ok(r, gs, R.Join(ds, zs))), f, n, k, b, bs, ws, c => h => _ => (((few, S.ins.sub(c, n, fs, gs, ds, zs, 14n, s, h)), Unit{}), Unit{}),
        m => a => c => h => i => ok.if(Ma.Site.has(c, ws, n, Nil{}), f, n, m, a, c, k, b, bs, ws, fs, gs, ds, zs, s, off, few, h, i), h, i)

def ok.join(+fs: Funs(), +gs: Funs(), +fs2: Funs(), +gs2: Funs(), +w: Funs(), +ds: Nats(), a: Ok(Ma.Sited{fs, gs}, w, ds), b: Ok(Ma.Sited{fs2, gs2}, w, ds)) -> Ok(Ma.Sited{R.Cat(fs, fs2), R.Cat(gs, gs2)}, w, ds):
  match a b:
    case Tuple{x, y} Tuple{z, t}:
      (R.are.join(fs, fs2, w, ds, x, z), R.are.join(gs, gs2, w, ds, y, t))

def ok.both(+fs: Funs(), +gs: Funs(), r: Ma.Sited, +w: Funs(), +ds: Nats(), a: S.Sub(gs, w) -> Ok(Ma.Sited{fs, gs}, w, ds), b: S.Sub(Snd(r), w) -> Ok(r, w, ds), i: S.Sub(Snd(Ma.Sited.both(Ma.Sited{fs, gs}, r)), w)) -> Ok(Ma.Sited.both(Ma.Sited{fs, gs}, r), w, ds):
  match r b i:
    case Ma.Sited{+fs2, +gs2} b +i:
      ok.join(fs, gs, fs2, gs2, w, ds, a(sub.l(gs, gs2, w, i)), b(sub.r(gs, gs2, w, i)))

def ok.add(s: Ma.Sited, +u: Nat, more: Nat -> Ma.Sited, +w: Funs(), +ds: Nats(), a: S.Sub(Snd(s), w) -> Ok(s, w, ds), b: @+v: Nat -> S.Sub(Snd(more(v)), w) -> Ok(more(v), w, ds), i: S.Sub(Snd(Ma.Sited.add(s, u, more)), w)) -> Ok(Ma.Sited.add(s, u, more), w, ds):
  match s a i:
    case Ma.Sited{+fs, +gs} a i:
      +v = Nat.add(R.Len(gs), u)
      ok.both(fs, gs, more(v), w, ds, a, b(v), i)

def ok(xs: Funs(), +hm: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, bs, gs),
  h: N.Are(xs, Si.ends(xs), fs, ds), i: S.Sub(Snd(Ma.Funs.site(xs, hm, u, b, bs, ws)), gs)) -> Ok(Ma.Funs.site(xs, hm, u, b, bs, ws), gs, R.Join(ds, zs)):
  match xs h i:
    case Nil{} _ _:
      (Unit{}, Unit{})
    case Con{+f, +rest} Tuple{+x, +r} i:
      ok.add(Ma.Fun.site(f, Nt.Home.fn(hm, u), b, bs, ws), u, v => Ma.Funs.site(rest, hm, v, b, bs, ws), gs, R.Join(ds, zs), z => ok.one(f, Nt.Home.fn(hm, u), b, bs, ws, fs, gs, ds, zs, s, off, x, z),
        v => z => ok(rest, hm, v, b, bs, ws, fs, gs, ds, zs, s, off, r, z), i)

def all.join(+fs: Funs(), +gs: Funs(), +w: Funs(), +ds: Nats(), h: Ok(Ma.Sited{fs, gs}, w, ds)) -> N.Are(R.Cat(fs, gs), Si.ends(R.Cat(fs, gs)), w, ds):
  match h:
    case Tuple{a, b}:
      R.are.join(fs, gs, w, ds, a, b)

def all.of(r: Ma.Sited, +w: Funs(), +ds: Nats(), +i: S.Sub(Ma.Sited.all(r), w), f: S.Sub(Snd(r), w) -> Ok(r, w, ds)) -> N.Are(Ma.Sited.all(r), Si.ends(Ma.Sited.all(r)), w, ds):
  match r i f:
    case Ma.Sited{+fs, +gs} +i f:
      all.join(fs, gs, w, ds, f(sub.r(fs, gs, w, i)))

# FACT: a home with second codes is valid, in a program that has it
def are(+xs: Funs(), +hm: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: Ws(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +zs: Nats(), +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, bs, gs),
  +h: N.Are(xs, Si.ends(xs), fs, ds), +i: S.Sub(Ma.Sited.all(Ma.Funs.site(xs, hm, u, b, bs, ws)), gs)) -> N.Are(Ma.Sited.all(Ma.Funs.site(xs, hm, u, b, bs, ws)), Si.ends(Ma.Sited.all(Ma.Funs.site(xs, hm, u, b, bs, ws))), gs, R.Join(ds, zs)):
  all.of(Ma.Funs.site(xs, hm, u, b, bs, ws), gs, R.Join(ds, zs), i, z => ok(xs, hm, u, b, bs, ws, fs, gs, ds, zs, s, off, h, z))
