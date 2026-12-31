# roles: a program stays valid with more functions
# =================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_spec.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Cat(xs: Funs(), ys: Funs()) -> Funs():
  List.append(&2, Nt.Fun, xs, ys)

def Join(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

def app.assoc(xs: Funs(), +ys: Funs(), +zs: Funs()) -> {Cat(Cat(xs, ys), zs) == Cat(xs, Cat(ys, zs)) : Funs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Funs(), Funs(), r => Con{x, r}, Cat(Cat(rest, ys), zs), Cat(rest, Cat(ys, zs)), app.assoc(rest, ys, zs))

def rt() -> Nt.Home:
  Nt.Home.rt{}

# rs are the functions of the runtime from the number u on, gs come after them, and tl after those
def Named(rs: Funs(), +u: Nat) -> Data:
  V.T(Nt.Fun.are_of(rs, rt(), u))

# no function of tl is one of the runtime
def No.rt(tl: Funs()) -> Data:
  match tl:
    case Nil{}:
      Unit
    case Con{Nt.Fun{Nt.Fn.rt{_}, _, _}, _}:
      Empty
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, rest}:
      No.rt(rest)

# Names
# -----

def no.app(xs: Funs(), +ys: Funs(), h: No.rt(xs), g: No.rt(ys)) -> No.rt(Cat(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{Nt.Fun{Nt.Fn.rt{_}, _, _}, _} h:
      Empty.absurd(No.rt(Cat(xs, ys)), h)
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, +rest} h:
      no.app(rest, ys, h, g)

def no.part(fs: Funs(), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, h: V.T(Nt.Fun.are_of(fs, Nt.Home.def{s, k}, u))) -> No.rt(fs):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.rt{+i}, _, _}, +rest} h:
      K.ff(Empty, h)
    case Con{Nt.Fun{Nt.Fn.def{+t, +j, +i}, _, _}, +rest} h:
      no.part(rest, s, k, 1n+u, K.and.r(Nt.Fn.is_eq(Nt.Fn.def{t, j, i}, Nt.Fn.def{s, k, u}), Nt.Fun.are_of(rest, Nt.Home.def{s, k}, 1n+u), h))

def no.parts(ps: List<&2, Nt.Part>, +no: {Nt.Parts.has(ps, rt()) == False{} : Bool}, +h: V.T(Nt.Parts.are_named(ps))) -> No.rt(Nt.Parts.funs(ps)):
  match ps no h:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Part{Nt.Home.rt{}, _}, _} +no _:
      K.ft(No.rt(Nt.Parts.funs(ps)), no)
    case Con{Nt.Part{Nt.Home.def{+s, +k}, +fs}, +rest} +no +h:
      +hd = {Nt.Home.def{s, k} : Nt.Home}
      +a = Bool.not(Nt.Parts.has(rest, hd))
      +b = Nt.Fun.are_of(fs, hd, 0n)
      no.app(fs, Nt.Parts.funs(rest), no.part(fs, s, k, 0n, K.and.r(a, b, K.and.l(a && b, Nt.Parts.are_named(rest), h))), no.parts(rest, no, K.and.r(a && b, Nt.Parts.are_named(rest), h)))

def named.app(rs: Funs(), +gs: Funs(), +u: Nat, +h: Named(rs, u), g: Named(gs, Nat.add(u, List.length(&2, Nt.Fun, rs)))) -> Named(Cat(rs, gs), u):
  match rs h g:
    case Nil{} _ g:
      %K.add.zero(u) : Named(gs, _)
      g
    case Con{Nt.Fun{+f, _, _}, +rest} +h g:
      +a = Nt.Fn.is_eq(f, Nt.Fn.rt{u})
      +b = Nt.Fun.are_of(rest, rt(), 1n+u)
      K.and.i(a, Nt.Fun.are_of(Cat(rest, gs), rt(), 1n+u), K.and.l(a, b, h),
        named.app(rest, gs, 1n+u, K.and.r(a, b, h), (%K.add.succ(u, List.length(&2, Nt.Fun, rest)) : Named(gs, _); g)))

# Functions that one can find
# ---------------------------

def In(fs: Funs(), f: Nt.Fn, n: Nat) -> Data:
  V.T(Nt.Fun.is_in(fs, f, n))

# a function that is not of the runtime is not in gs
def in.def(gs: Funs(), +tl: Funs(), +u: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +i: Nat, +n: Nat, +g: Named(gs, u), h: In(tl, Nt.Fn.def{s, k, i}, n)) -> In(Cat(gs, tl), Nt.Fn.def{s, k, i}, n):
  match gs g:
    case Nil{} _:
      h
    case Con{Nt.Fun{Nt.Fn.rt{+j}, _, _}, +rest} +g:
      in.def(rest, tl, 1n+u, s, k, i, n, K.and.r(Nt.Fn.is_eq(Nt.Fn.rt{j}, Nt.Fn.rt{u}), Nt.Fun.are_of(rest, rt(), 1n+u), g), h)
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _} +g:
      K.ff(In(Cat(gs, tl), Nt.Fn.def{s, k, i}, n), g)

# and one of the runtime is not in tl
def in.rt(tl: Funs(), +i: Nat, +n: Nat, no: No.rt(tl), h: In(tl, Nt.Fn.rt{i}, n)) -> Empty:
  match tl no h:
    case Nil{} _ h:
      K.ff(Empty, h)
    case Con{Nt.Fun{Nt.Fn.rt{_}, _, _}, _} no _:
      no
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, +rest} no h:
      in.rt(rest, i, n, no, h)

def in.tail(f: Nt.Fn, +gs: Funs(), +tl: Funs(), +u: Nat, +n: Nat, g: Named(gs, u), no: No.rt(tl), h: In(tl, f, n)) -> In(Cat(gs, tl), f, n):
  match f:
    case Nt.Fn.rt{+i}:
      Empty.absurd(In(Cat(gs, tl), Nt.Fn.rt{i}, n), in.rt(tl, i, n, no, h))
    case Nt.Fn.def{+s, +k, +i}:
      in.def(gs, tl, u, s, k, i, n, g, h)

def Look(b: Bool, d: Nt.Fun, fs: Funs(), +f: Nt.Fn, n: Nat) -> Data:
  V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, d, u => Nt.Fun.find(fs, f)), n)))

def look(b: Bool, +d: Nt.Fun, +xs: Funs(), +ys: Funs(), +f: Nt.Fn, +n: Nat, next: In(xs, f, n) -> In(ys, f, n), h: Look(b, d, xs, f, n)) -> Look(b, d, ys, f, n):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def in.more(rs: Funs(), +gs: Funs(), +tl: Funs(), +u: Nat, +f: Nt.Fn, +n: Nat, +g: Named(gs, u), +no: No.rt(tl), h: In(Cat(rs, tl), f, n)) -> In(Cat(rs, Cat(gs, tl)), f, n):
  match rs:
    case Nil{}:
      in.tail(f, gs, tl, u, n, g, no, h)
    case Con{+d, +rest}:
      look(Nt.Fun.is_at(d, f), d, Cat(rest, tl), Cat(rest, Cat(gs, tl)), f, n, x => in.more(rest, gs, tl, u, f, n, g, no, x), h)

def Takes(fs: Funs(), n: Nat) -> Data:
  V.T(Nt.Fun.any_takes(fs, n))

def or.more(a: Bool, -b: Bool, -c: Bool, next: V.T(b) -> V.T(c), h: V.T(Bool.or(a, b))) -> V.T(Bool.or(a, c)):
  match a:
    case True{}:
      h
    case False{}:
      next(h)

def takes.tail(gs: Funs(), +tl: Funs(), +n: Nat, h: Takes(tl, n)) -> Takes(Cat(gs, tl), n):
  match gs:
    case Nil{}:
      h
    case Con{Nt.Fun{_, +m, _}, +rest}:
      %Equal.sym(Bool, Nt.Fun.any_takes(Cat(rest, tl), n), True{}, takes.tail(rest, tl, n, h)) : V.T(Bool.or(Nat.is_le(n, m), _))
      K.or.t(Nat.is_le(n, m))

def takes.more(rs: Funs(), +gs: Funs(), +tl: Funs(), +n: Nat, h: Takes(Cat(rs, tl), n)) -> Takes(Cat(rs, Cat(gs, tl)), n):
  match rs:
    case Nil{}:
      takes.tail(gs, tl, n, h)
    case Con{Nt.Fun{_, +m, _}, +rest}:
      or.more(Nat.is_le(n, m), Nt.Fun.any_takes(Cat(rest, tl), n), Nt.Fun.any_takes(Cat(rest, Cat(gs, tl)), n), x => takes.more(rest, gs, tl, n, x), h)

# Bounds
# ------

def Bound(m: Maybe<&2, Nat>) -> Nat:
  Nat.min(Maybe.default(&2, Nat, m, Nt.Call.limit()), Nt.Call.limit())

# more bounds make none larger
def bound.le(ds: Nats(), +es: Nats(), u: Nat) -> V.Le(Bound(List.get(&2, Nat, Join(ds, es), u)), Bound(List.get(&2, Nat, ds, u))):
  match ds u:
    case Nil{} +u:
      V.min.le(Maybe.default(&2, Nat, List.get(&2, Nat, es, u), Nt.Call.limit()), Nt.Call.limit())
    case Con{+d, _} 0n:
      K.le.refl(Bound(Some{d}))
    case Con{_, +rest} 1n+p:
      bound.le(rest, es, p)

def depth.le(f: Nt.Fn, +ds: Nats(), +es: Nats()) -> V.Le(Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds)):
  match f:
    case Nt.Fn.rt{+u}:
      bound.le(ds, es, u)
    case Nt.Fn.def{_, _, _}:
      {==}

# those of the first functions stay
def get.same(ds: Nats(), +es: Nats(), u: Nat, +n: Nat, h: {List.length(&2, Nat, ds) == Nat.add(u, 1n+n) : Nat}) -> {List.get(&2, Nat, Join(ds, es), u) == List.get(&2, Nat, ds, u) : Maybe<&2, Nat>}:
  match ds u:
    case Nil{} 0n:
      K.zero.succ({List.get(&2, Nat, es, 0n) == None{} : Maybe<&2, Nat>}, n, h)
    case Nil{} 1n++p:
      K.zero.succ({List.get(&2, Nat, es, 1n+p) == None{} : Maybe<&2, Nat>}, Nat.add(p, 1n+n), h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n++p:
      get.same(rest, es, p, n, K.succ.inj(List.length(&2, Nat, rest), Nat.add(p, 1n+n), h))

# Code
# ----

def and.more(p: Bool, -a: Bool, -b: Bool, next: V.T(a) -> V.T(b), h: V.T(p && a)) -> V.T(p && b):
  match p:
    case True{}:
      next(h)
    case False{}:
      h

def and.both(+p: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, f: V.T(a) -> V.T(b), g: V.T(c) -> V.T(d), +h: V.T(p && a && c)) -> V.T(p && b && d):
  K.and.i(p && b, d, and.more(p, a, b, f, K.and.l(p && a, c, h)), g(K.and.r(p && a, c, h)))

# what the code of a function needs: Old before, New with gs and es
def Old(c: Nt.Ins, n: Nat, +rs: Funs(), +tl: Funs(), +ds: Nats(), +d: Nat) -> Data:
  V.T(Nt.Ins.is_valid(c, n, Cat(rs, tl), ds, d))

def New(c: Nt.Ins, n: Nat, +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +d: Nat) -> Data:
  V.T(Nt.Ins.is_valid(c, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d))

def call.more(+v: Nat, +m: Nat, +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +d: Nat, +u: Nat, +g: Named(gs, u), +no: No.rt(tl), +h: V.T(Nt.Call.is_valid(v, m, Cat(rs, tl), ds, d))) ->
  V.T(Nt.Call.is_valid(v, m, Cat(rs, Cat(gs, tl)), Join(ds, es), d)):
  +f = {Nt.Fn.rt{v} : Nt.Fn}
  +i = Nt.Fun.is_in(Cat(rs, tl), f, m)
  +t = Nat.is_lt(Nt.Fn.depth(f, ds), d)
  K.and.i(Nt.Fun.is_in(Cat(rs, Cat(gs, tl)), f, m), Nat.is_lt(Nt.Fn.depth(f, Join(ds, es)), d), in.more(rs, gs, tl, u, f, m, g, no, K.and.l(i, t, h)),
    K.le.lt.lt(Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds), d, depth.le(f, ds, es), K.and.r(i, t, h)))

def ins.more(c: Nt.Ins, +n: Nat, +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +d: Nat, +u: Nat, +g: Named(gs, u), +no: No.rt(tl), +h: Old(c, n, rs, tl, ds, d)) -> New(c, n, rs, gs, tl, ds, es, d):
  match c h:
    case Nt.Ins.let{+e, +c2} +h:
      and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.cell{_, +e, +c2} +h:
      and.more(Nt.Exp.all_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.store{+a, _, +e, +c2} +h:
      and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.set{+i, +e, +c2} +h:
      and.more(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.put{+a, +x, +e, +c2} +h:
      and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.grow{+e, +c2} +h:
      and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.flat_get{+e, +c2} +h:
      and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.flat_set{+a, +e, +c2} +h:
      and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.flat_grow{+e, +c2} +h:
      and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.if{+o, +x, +y, +a, +b} +h:
      and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(a, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d), Nt.Ins.is_valid(b, n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(b, n, Cat(rs, Cat(gs, tl)), Join(ds, es), d),
        z => ins.more(a, n, rs, gs, tl, ds, es, d, u, g, no, z), z => ins.more(b, n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.call{+v, +xs, +c2} +h:
      +m = List.length(&2, Nt.Exp, xs)
      and.both(Nt.Exp.all_valid(xs, n), Nt.Call.is_valid(v, m, Cat(rs, tl), ds, d), Nt.Call.is_valid(v, m, Cat(rs, Cat(gs, tl)), Join(ds, es), d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d),
        z => call.more(v, m, rs, gs, tl, ds, es, d, u, g, no, z), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.fix{+o, +x, +y, +a, +v, +xs, +c2} +h:
      +m = List.length(&2, Nt.Exp, xs)
      and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(xs, n), Nt.Call.is_valid(v, m, Cat(rs, tl), ds, d), Nt.Call.is_valid(v, m, Cat(rs, Cat(gs, tl)), Join(ds, es), d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, tl), ds, d), Nt.Ins.is_valid(c2, 1n+n, Cat(rs, Cat(gs, tl)), Join(ds, es), d),
        z => call.more(v, m, rs, gs, tl, ds, es, d, u, g, no, z), z => ins.more(c2, 1n+n, rs, gs, tl, ds, es, d, u, g, no, z), h)
    case Nt.Ins.jump{+f, +xs} +h:
      +m = List.length(&2, Nt.Exp, xs)
      and.both(Nt.Exp.all_valid(xs, n), Nt.Fun.is_in(Cat(rs, tl), f, m), Nt.Fun.is_in(Cat(rs, Cat(gs, tl)), f, m), Nat.is_le(Nt.Fn.depth(f, ds), d), Nat.is_le(Nt.Fn.depth(f, Join(ds, es)), d),
        z => in.more(rs, gs, tl, u, f, m, g, no, z), z => K.le.trans(Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds), d, depth.le(f, ds, es), z), h)
    case Nt.Ins.goto{+e, +xs} +h:
      +m = List.length(&2, Nt.Exp, xs)
      and.both(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(xs, n), Nt.Fun.any_takes(Cat(rs, tl), m), Nt.Fun.any_takes(Cat(rs, Cat(gs, tl)), m), Nat.is_le(Nt.Call.limit(), d), Nat.is_le(Nt.Call.limit(), d),
        z => takes.more(rs, gs, tl, m, z), z => z, h)
    case Nt.Ins.ret{_} +h:
      h
    case Nt.Ins.trap{} _:
      {==}

# Functions
# ---------

def Valid(cs: Funs(), +fs: Funs(), +ds: Nats()) -> Data:
  V.T(Nt.Fun.all_valid(cs, fs, ds))

def valid.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: Nats(), small: V.T(Nat.is_lt(n, Nt.Fun.limit())), hc: V.T(Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))), hr: Valid(rest, fs, ds)) -> Valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds):
  +a = Nat.is_lt(n, Nt.Fun.limit())
  +b = Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
  %Equal.sym(Bool, Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds), a && b && Nt.Fun.all_valid(rest, fs, ds), Nh.all.con(f, n, c, rest, fs, ds)) : V.T(_)
  K.and.i(a && b, Nt.Fun.all_valid(rest, fs, ds), K.and.i(a, b, small, hc), hr)

def valid.and(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: Nats(), h: Valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds)) -> V.T(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)) && Nt.Fun.all_valid(rest, fs, ds)):
  %Nh.all.con(f, n, c, rest, fs, ds) : V.T(_)
  h

def valid.small(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: Nats(), h: Valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds)) -> V.T(Nat.is_lt(n, Nt.Fun.limit())):
  K.and.l(Nat.is_lt(n, Nt.Fun.limit()), Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), K.and.l(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), valid.and(f, n, c, rest, fs, ds, h)))

def valid.code(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: Nats(), h: Valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds)) -> V.T(Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))):
  K.and.r(Nat.is_lt(n, Nt.Fun.limit()), Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), K.and.l(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), valid.and(f, n, c, rest, fs, ds, h)))

def valid.rest(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: Nats(), h: Valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds)) -> Valid(rest, fs, ds):
  K.and.r(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), valid.and(f, n, c, rest, fs, ds, h))

# one function whose bound stays
def one.more(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +u: Nat, +g: Named(gs, u), +no: No.rt(tl),
  same: {Nt.Fn.depth(f, Join(ds, es)) == Nt.Fn.depth(f, ds) : Nat}, +h: Valid(Con{Nt.Fun{f, n, c}, rest}, Cat(rs, tl), ds), next: Valid(rest, Cat(rs, tl), ds) -> Valid(rest, Cat(rs, Cat(gs, tl)), Join(ds, es))) ->
  Valid(Con{Nt.Fun{f, n, c}, rest}, Cat(rs, Cat(gs, tl)), Join(ds, es)):
  +fs = Cat(rs, tl)
  +hs = Cat(rs, Cat(gs, tl))
  +b = {valid.code(f, n, c, rest, fs, ds, h) : V.T(Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)))}
  valid.con(f, n, c, rest, hs, Join(ds, es), valid.small(f, n, c, rest, fs, ds, h),
    (%Equal.sym(Nat, Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds), same) : V.T(Nt.Ins.is_valid(c, n, hs, Join(ds, es), _)); ins.more(c, n, rs, gs, tl, ds, es, Nt.Fn.depth(f, ds), u, g, no, b)), next(valid.rest(f, n, c, rest, fs, ds, h)))

def tail.more(cs: Funs(), +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +u: Nat, +g: Named(gs, u), +no: No.rt(tl), nc: No.rt(cs), h: Valid(cs, Cat(rs, tl), ds)) -> Valid(cs, Cat(rs, Cat(gs, tl)), Join(ds, es)):
  match cs nc h:
    case Nil{} _ _:
      {==}
    case Con{Nt.Fun{Nt.Fn.rt{_}, _, _}, _} nc _:
      Empty.absurd(Valid(cs, Cat(rs, Cat(gs, tl)), Join(ds, es)), nc)
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +i}, +n, +c}, +rest} nc h:
      one.more(Nt.Fn.def{s, k, i}, n, c, rest, rs, gs, tl, ds, es, u, g, no, {==}, h, x => tail.more(rest, rs, gs, tl, ds, es, u, g, no, nc, x))

def rt.same(f: Nt.Fn, +ds: Nats(), +es: Nats(), +w: Nat, +n: Nat, named: V.T(Nt.Fn.is_eq(f, Nt.Fn.rt{w})), len: {List.length(&2, Nat, ds) == Nat.add(w, 1n+n) : Nat}) -> {Nt.Fn.depth(f, Join(ds, es)) == Nt.Fn.depth(f, ds) : Nat}:
  match f:
    case Nt.Fn.rt{+i}:
      %Equal.sym(Nat, i, w, K.eq.nat(i, w, named)) : {Bound(List.get(&2, Nat, Join(ds, es), _)) == Bound(List.get(&2, Nat, ds, _)) : Nat}
      Equal.cong(Maybe<&2, Nat>, Nat, m => Bound(m), List.get(&2, Nat, Join(ds, es), w), List.get(&2, Nat, ds, w), get.same(ds, es, w, n, len))
    case Nt.Fn.def{+s, +k, +i}:
      K.ff({Nt.Fn.depth(Nt.Fn.def{s, k, i}, Join(ds, es)) == Nt.Fn.depth(Nt.Fn.def{s, k, i}, ds) : Nat}, named)

def first.more(cs: Funs(), +w: Nat, +rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +u: Nat, +g: Named(gs, u), +no: No.rt(tl), +nc: Named(cs, w), +len: {List.length(&2, Nat, ds) == Nat.add(w, List.length(&2, Nt.Fun, cs)) : Nat},
  h: Valid(cs, Cat(rs, tl), ds)) -> Valid(cs, Cat(rs, Cat(gs, tl)), Join(ds, es)):
  match cs nc len h:
    case Nil{} _ _ _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} +nc +len h:
      +a = Nt.Fn.is_eq(f, Nt.Fn.rt{w})
      +b = Nt.Fun.are_of(rest, rt(), 1n+w)
      +l = List.length(&2, Nt.Fun, rest)
      one.more(f, n, c, rest, rs, gs, tl, ds, es, u, g, no, rt.same(f, ds, es, w, l, K.and.l(a, b, nc), len), h,
        x => first.more(rest, 1n+w, rs, gs, tl, ds, es, u, g, no, K.and.r(a, b, nc), Equal.trans(Nat, List.length(&2, Nat, ds), Nat.add(w, 1n+l), 1n+Nat.add(w, l), len, K.add.succ(w, l)), x))

def valid.app(as: Funs(), +bs: Funs(), +fs: Funs(), +ds: Nats(), +h: Valid(as, fs, ds), g: Valid(bs, fs, ds)) -> Valid(Cat(as, bs), fs, ds):
  match as h:
    case Nil{} _:
      g
    case Con{Nt.Fun{+f, +n, +c}, +rest} +h:
      valid.con(f, n, c, Cat(rest, bs), fs, ds, valid.small(f, n, c, rest, fs, ds, h), valid.code(f, n, c, rest, fs, ds, h), valid.app(rest, bs, fs, ds, valid.rest(f, n, c, rest, fs, ds, h), g))

def split.l(as: Funs(), +bs: Funs(), +fs: Funs(), +ds: Nats(), +h: Valid(Cat(as, bs), fs, ds)) -> Valid(as, fs, ds):
  match as h:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} +h:
      +r = Cat(rest, bs)
      valid.con(f, n, c, rest, fs, ds, valid.small(f, n, c, r, fs, ds, h), valid.code(f, n, c, r, fs, ds, h), split.l(rest, bs, fs, ds, valid.rest(f, n, c, r, fs, ds, h)))

def split.r(as: Funs(), +bs: Funs(), +fs: Funs(), +ds: Nats(), h: Valid(Cat(as, bs), fs, ds)) -> Valid(bs, fs, ds):
  match as h:
    case Nil{} h:
      h
    case Con{Nt.Fun{+f, +n, +c}, +rest} h:
      split.r(rest, bs, fs, ds, valid.rest(f, n, c, Cat(rest, bs), fs, ds, h))

def funs.more(+rs: Funs(), +gs: Funs(), +tl: Funs(), +ds: Nats(), +es: Nats(), +nr: Named(rs, 0n), +g: Named(gs, List.length(&2, Nt.Fun, rs)), +no: No.rt(tl), len: {List.length(&2, Nat, ds) == List.length(&2, Nt.Fun, rs) : Nat},
  +old: Valid(Cat(rs, tl), Cat(rs, tl), ds), new: Valid(gs, Cat(rs, Cat(gs, tl)), Join(ds, es))) -> Valid(Cat(rs, Cat(gs, tl)), Cat(rs, Cat(gs, tl)), Join(ds, es)):
  +hs = Cat(rs, Cat(gs, tl))
  +ks = Join(ds, es)
  +u = List.length(&2, Nt.Fun, rs)
  valid.app(rs, Cat(gs, tl), hs, ks, first.more(rs, 0n, rs, gs, tl, ds, es, u, g, no, nr, len, split.l(rs, tl, Cat(rs, tl), ds, old)), valid.app(gs, tl, hs, ks, new, tail.more(tl, rs, gs, tl, ds, es, u, g, no, no, split.r(rs, tl, Cat(rs, tl), ds, old))))

# The program
# -----------

def whole(+rs: Funs(), +ps: List<&2, Nt.Part>, +alloc: Nat, +run: Nat, +ds: Nats(), +all: {List.length(&2, Nat, ds) == List.length(&2, Nt.Fun, rs) : Nat}, +gs: Funs(), +es: Nats(), +g: Named(gs, List.length(&2, Nt.Fun, rs)),
  +new: Valid(gs, Cat(Cat(rs, gs), Nt.Parts.funs(ps)), Join(ds, es)),
  +old: V.T(Nt.Parts.are_named(Con{Nt.Part{rt(), rs}, ps}) && Nt.Fun.is_in(Cat(rs, Nt.Parts.funs(ps)), Nt.Fn.rt{alloc}, 1n) && Nt.Fun.is_in(Cat(rs, Nt.Parts.funs(ps)), Nt.Fn.rt{run}, 2n) &&
    Nt.Fun.all_valid(Cat(rs, Nt.Parts.funs(ps)), Cat(rs, Nt.Parts.funs(ps)), ds))) ->
  V.T(Nt.Parts.are_named(Con{Nt.Part{rt(), Cat(rs, gs)}, ps}) && Nt.Fun.is_in(Cat(Cat(rs, gs), Nt.Parts.funs(ps)), Nt.Fn.rt{alloc}, 1n) && Nt.Fun.is_in(Cat(Cat(rs, gs), Nt.Parts.funs(ps)), Nt.Fn.rt{run}, 2n) &&
    Nt.Fun.all_valid(Cat(Cat(rs, gs), Nt.Parts.funs(ps)), Cat(Cat(rs, gs), Nt.Parts.funs(ps)), Join(ds, es))):
  +tl = Nt.Parts.funs(ps)
  +fs = Cat(rs, tl)
  +hs = Cat(rs, Cat(gs, tl))
  +u = List.length(&2, Nt.Fun, rs)
  +fa = {Nt.Fn.rt{alloc} : Nt.Fn}
  +fr = {Nt.Fn.rt{run} : Nt.Fn}
  +n1 = Bool.not(Nt.Parts.has(ps, rt()))
  +n2 = Nt.Fun.are_of(rs, rt(), 0n)
  +n3 = Nt.Parts.are_named(ps)
  +ia = Nt.Fun.is_in(fs, fa, 1n)
  +ir = Nt.Fun.is_in(fs, fr, 2n)
  +av = Nt.Fun.all_valid(fs, fs, ds)
  +h1 = {K.and.l(n1 && n2 && n3 && ia && ir, av, old) : V.T(n1 && n2 && n3 && ia && ir)}
  +h2 = {K.and.l(n1 && n2 && n3 && ia, ir, h1) : V.T(n1 && n2 && n3 && ia)}
  +h3 = {K.and.l(n1 && n2 && n3, ia, h2) : V.T(n1 && n2 && n3)}
  +h4 = {K.and.l(n1 && n2, n3, h3) : V.T(n1 && n2)}
  +hn = {K.and.l(n1, n2, h4) : V.T(n1)}
  +hr = {K.and.r(n1, n2, h4) : V.T(n2)}
  +hp = {K.and.r(n1 && n2, n3, h3) : V.T(n3)}
  +no = {no.parts(ps, K.not.t(Nt.Parts.has(ps, rt()), hn), hp) : No.rt(tl)}
  +e = {app.assoc(rs, gs, tl) : {Cat(Cat(rs, gs), tl) == hs : Funs()}}
  +m2 = Nt.Fun.are_of(Cat(rs, gs), rt(), 0n)
  %Equal.sym(Funs(), Cat(Cat(rs, gs), tl), hs, e) : V.T(n1 && m2 && n3 && Nt.Fun.is_in(_, fa, 1n) && Nt.Fun.is_in(_, fr, 2n) && Nt.Fun.all_valid(_, _, Join(ds, es)))
  +ja = Nt.Fun.is_in(hs, fa, 1n)
  +jr = Nt.Fun.is_in(hs, fr, 2n)
  K.and.i(n1 && m2 && n3 && ja && jr, Nt.Fun.all_valid(hs, hs, Join(ds, es)),
    K.and.i(n1 && m2 && n3 && ja, jr,
      K.and.i(n1 && m2 && n3, ja, K.and.i(n1 && m2, n3, K.and.i(n1, m2, hn, named.app(rs, gs, 0n, hr, g)), hp),
        in.more(rs, gs, tl, u, fa, 1n, g, no, K.and.r(n1 && n2 && n3, ia, h2))),
      in.more(rs, gs, tl, u, fr, 2n, g, no, K.and.r(n1 && n2 && n3 && ia, ir, h1))),
    funs.more(rs, gs, tl, ds, es, hr, g, no, all, K.and.r(n1 && n2 && n3 && ia && ir, av, old), (%e : Valid(gs, _, Join(ds, es)); new)))

def S.more.valid(rs, ps, alloc, run, ws, pages, ds, all, old, gs, es, named, new):
  whole(rs, ps, alloc, run, ds, all, gs, es, named, new, old)
