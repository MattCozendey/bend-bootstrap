# roles: a program whose homes have more functions
# ================================================
#
# Each home of the new program has the functions of the old one, with the same names and as many words, and then some more. So the
# new program has each function of the old one, and each one has the name of its place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Parts() -> Data:
  List<&2, Nt.Part>

def Cat(xs: Funs(), ys: Funs()) -> Funs():
  List.append(&2, Nt.Fun, xs, ys)

def Named(fs: Funs(), +h: Nt.Home, +u: Nat) -> Data:
  V.T(Nt.Fun.are_of(fs, h, u))

def Ext(fs: Funs(), gs: Funs(), +h: Nt.Home, +u: Nat) -> Data:
  match fs gs:
    case Nil{} gs:
      Named(gs, h, u)
    case Con{Nt.Fun{f, n, _}, r} Con{Nt.Fun{g, m, _}, s}:
      K.P2(K.P2({f == g : Nt.Fn}, {n == m : Nat}), Ext(r, s, h, 1n+u))
    case Con{_, _} Nil{}:
      Empty

def Grown(ps: Parts(), qs: Parts()) -> Data:
  match ps qs:
    case Nil{} Nil{}:
      Unit
    case Con{Nt.Part{+h, fs}, r} Con{Nt.Part{i, gs}, s}:
      K.P2(K.P2({h == i : Nt.Home}, Ext(fs, gs, h, 0n)), Grown(r, s))
    case _ _:
      Empty

# Names
# -----

def clash(-G: Type, -x: Bool, a: {x == False{} : Bool}, b: {x == True{} : Bool}) -> G:
  K.ff(G, (%a : {_ == True{} : Bool}; b))

def no.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def no.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      clash({b == False{} : Bool}, True{}, h, {==})
    case False{}:
      h

def home.fn(h: Nt.Home, +u: Nat) -> {h == S.Fn.home(Nt.Home.fn(h, u)) : Nt.Home}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, _}:
      {==}

def Away(+f: Nt.Fn, +h: Nt.Home) -> Data:
  {Nt.Home.is_eq(S.Fn.home(f), h) == False{} : Bool}

def away.of(+f: Nt.Fn, +i: Nt.Home, +u: Nat, +h: Nt.Home, nm: V.T(Nt.Fn.is_eq(f, Nt.Home.fn(i, u))), ne: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> Away(f, h):
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(i, u), Same.fn.eq(f, Nt.Home.fn(i, u), nm)) : {Nt.Home.is_eq(S.Fn.home(_), h) == False{} : Bool}
  %home.fn(i, u) : {Nt.Home.is_eq(_, h) == False{} : Bool}
  ne

def near(+f: Nt.Fn, +h: Nt.Home, +u: Nat, nm: V.T(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)))) -> V.T(Nt.Home.is_eq(S.Fn.home(f), h)):
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Same.fn.eq(f, Nt.Home.fn(h, u), nm)) : V.T(Nt.Home.is_eq(S.Fn.home(_), h))
  %home.fn(h, u) : V.T(Nt.Home.is_eq(_, h))
  Same.home.refl(h)

def off.app(xs: Funs(), +ys: Funs(), +h: Nt.Home, a: S.Off(xs, h), b: S.Off(ys, h)) -> S.Off(Cat(xs, ys), h):
  match xs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{_, _, _}, +rest} Tuple{x, r}:
      (x, off.app(rest, ys, h, r, b))

def off.home(fs: Funs(), +i: Nt.Home, +u: Nat, +h: Nt.Home, +n: Named(fs, i, u), +ne: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> S.Off(fs, h):
  match fs n:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, _, _}, +rest} +n:
      +a = Nt.Fn.is_eq(f, Nt.Home.fn(i, u))
      +b = Nt.Fun.are_of(rest, i, 1n+u)
      (away.of(f, i, u, h, K.and.l(a, b, n), ne), off.home(rest, i, 1n+u, h, K.and.r(a, b, n), ne))

def Are(ps: Parts()) -> Data:
  V.T(Nt.Parts.are_named(ps))

def part.new(+h: Nt.Home, +fs: Funs(), +r: Parts(), +n: Are(Con{Nt.Part{h, fs}, r})) -> {Nt.Parts.has(r, h) == False{} : Bool}:
  +a = Bool.not(Nt.Parts.has(r, h))
  +b = Nt.Fun.are_of(fs, h, 0n)
  K.not.t(Nt.Parts.has(r, h), K.and.l(a, b, K.and.l(a && b, Nt.Parts.are_named(r), n)))

def part.named(+h: Nt.Home, +fs: Funs(), +r: Parts(), +n: Are(Con{Nt.Part{h, fs}, r})) -> Named(fs, h, 0n):
  +a = Bool.not(Nt.Parts.has(r, h))
  +b = Nt.Fun.are_of(fs, h, 0n)
  K.and.r(a, b, K.and.l(a && b, Nt.Parts.are_named(r), n))

def part.rest(+h: Nt.Home, +fs: Funs(), +r: Parts(), +n: Are(Con{Nt.Part{h, fs}, r})) -> Are(r):
  K.and.r(Bool.not(Nt.Parts.has(r, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(r), n)

def off.parts(ps: Parts(), +h: Nt.Home, +no: {Nt.Parts.has(ps, h) == False{} : Bool}, +n: Are(ps)) -> S.Off(Nt.Parts.funs(ps), h):
  match ps no n:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Part{+i, +fs}, +r} +no +n:
      +a = Nt.Home.is_eq(i, h)
      +b = Nt.Parts.has(r, h)
      off.app(fs, Nt.Parts.funs(r), h, off.home(fs, i, 0n, h, part.named(i, fs, r, n), no.l(a, b, no)), off.parts(r, h, no.r(a, b, no), part.rest(i, fs, r, n)))

# Finding
# -------

def add.succ(p: Nat, +u: Nat) -> {1n+Nat.add(p, u) == Nat.add(p, 1n+u) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(q, u), Nat.add(q, 1n+u), add.succ(q, u))

def add.zero(k: Nat) -> {Nat.add(k, 0n) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add.zero(p))

def nat.apart(u: Nat, +p: Nat) -> {Nat.is_eq(u, 1n+Nat.add(p, u)) == False{} : Bool}:
  match u:
    case 0n:
      {==}
    case 1n+(+v):
      %add.succ(p, v) : {Nat.is_eq(v, _) == False{} : Bool}
      nat.apart(v, p)

def fn.apart(h: Nt.Home, +u: Nat, +p: Nat) -> {Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, 1n+Nat.add(p, u))) == False{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      nat.apart(u, p)
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nat.is_eq(u, 1n+Nat.add(p, u)), False{}, nat.apart(u, p)) : {Nt.Side.is_eq(s, s) && Sd.Name.is_eq(k, k) && _ == False{} : Bool}
      K.and.f(Nt.Side.is_eq(s, s) && Sd.Name.is_eq(k, k))

def Drop(k: Nat, xs: Funs()) -> Funs():
  match k xs:
    case 0n xs:
      xs
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      Drop(p, rest)

def Rest(xs: Funs()) -> Funs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop.next(k: Nat, xs: Funs()) -> {Rest(Drop(k, xs)) == Drop(1n+k, xs) : Funs()}:
  match k xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      drop.next(p, rest)

def drop.tail(k: Nat, +w: Funs(), +x: Nt.Fun, +s: Funs(), e: {Drop(k, w) == Con{x, s} : Funs()}) -> {Drop(1n+k, w) == s : Funs()}:
  %drop.next(k, w) : {_ == s : Funs()}
  Equal.cong(Funs(), Funs(), r => Rest(r), Drop(k, w), Con{x, s}, e)

def none.con(-G: Type, +x: Nt.Fun, +s: Funs(), e: {Nil{} == Con{x, s} : Funs()}) -> G:
  K.ff(G, Equal.cong(Funs(), Bool, r => List.is_empty(&2, Nt.Fun, r), Con{x, s}, Nil{}, Equal.sym(Funs(), Nil{}, Con{x, s}, e)))

def First(xs: Funs(), d: Nt.Fun) -> Nt.Fun:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

# the function at the place k of a home, in all functions
def find.nth(w: Funs(), +k: Nat, +t: Funs(), +h: Nt.Home, +u: Nat, +x: Nt.Fun, +s: Funs(), +n: Named(w, h, u), +e: {Drop(k, w) == Con{x, s} : Funs()}) -> {Nt.Fun.find(Cat(w, t), Nt.Home.fn(h, Nat.add(k, u))) == Some{x} : Maybe<&2, Nt.Fun>}:
  match w k e:
    case Nil{} 0n e:
      none.con({Nt.Fun.find(t, Nt.Home.fn(h, u)) == Some{x} : Maybe<&2, Nt.Fun>}, x, s, e)
    case Nil{} 1n+(+p) e:
      none.con({Nt.Fun.find(t, Nt.Home.fn(h, 1n+Nat.add(p, u))) == Some{x} : Maybe<&2, Nt.Fun>}, x, s, e)
    case Con{Nt.Fun{+g, +m, +c}, +rest} 0n +e:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), True{}, K.and.l(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), n)) :
        {Nt.Fun.find.if(_, Nt.Fun{g, m, c}, z => Nt.Fun.find(Cat(rest, t), Nt.Home.fn(h, u))) == Some{x} : Maybe<&2, Nt.Fun>}
      Equal.cong(Funs(), Maybe<&2, Nt.Fun>, r => Some{First(r, x)}, Con{Nt.Fun{g, m, c}, rest}, Con{x, s}, e)
    case Con{Nt.Fun{+g, +m, +c}, +rest} 1n+(+p) +e:
      %Equal.sym(Nt.Fn, g, Nt.Home.fn(h, u), Same.fn.eq(g, Nt.Home.fn(h, u), K.and.l(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), n))) :
        {Nt.Fun.find.if(Nt.Fn.is_eq(_, Nt.Home.fn(h, 1n+Nat.add(p, u))), Nt.Fun{g, m, c}, z => Nt.Fun.find(Cat(rest, t), Nt.Home.fn(h, 1n+Nat.add(p, u)))) == Some{x} : Maybe<&2, Nt.Fun>}
      %Equal.sym(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, 1n+Nat.add(p, u))), False{}, fn.apart(h, u, p)) :
        {Nt.Fun.find.if(_, Nt.Fun{g, m, c}, z => Nt.Fun.find(Cat(rest, t), Nt.Home.fn(h, 1n+Nat.add(p, u)))) == Some{x} : Maybe<&2, Nt.Fun>}
      %Equal.sym(Nat, 1n+Nat.add(p, u), Nat.add(p, 1n+u), add.succ(p, u)) : {Nt.Fun.find(Cat(rest, t), Nt.Home.fn(h, _)) == Some{x} : Maybe<&2, Nt.Fun>}
      find.nth(rest, p, t, h, 1n+u, x, s, K.and.r(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), n), e)

# from the first one of the home on
def find.at(+w: Funs(), +k: Nat, +t: Funs(), +h: Nt.Home, +x: Nt.Fun, +s: Funs(), +n: Named(w, h, 0n), +e: {Drop(k, w) == Con{x, s} : Funs()}) -> {Nt.Fun.find(Cat(w, t), Nt.Home.fn(h, k)) == Some{x} : Maybe<&2, Nt.Fun>}:
  %add.zero(k) : {Nt.Fun.find(Cat(w, t), Nt.Home.fn(h, _)) == Some{x} : Maybe<&2, Nt.Fun>}
  find.nth(w, k, t, h, 0n, x, s, n, e)

def is.found(+fs: Funs(), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, e: {Nt.Fun.find(fs, f) == Some{Nt.Fun{g, n, c}} : Maybe<&2, Nt.Fun>}) -> S.In(fs, f, n):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{g, n, c}}, e) : V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, n)))
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(_, c)))
  {==}

# The new program has the old one
# -------------------------------

def ext.named(fs: Funs(), gs: Funs(), +h: Nt.Home, +u: Nat, e: Ext(fs, gs, h, u), +n: Named(fs, h, u)) -> Named(gs, h, u):
  match fs gs e:
    case Nil{} gs e:
      e
    case Con{Nt.Fun{+f, +n0, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} Tuple{Tuple{+ef, _}, er}:
      +a = Nt.Fn.is_eq(f, Nt.Home.fn(h, u))
      +b = Nt.Fun.are_of(r, h, 1n+u)
      K.and.i(Nt.Fn.is_eq(g, Nt.Home.fn(h, u)), Nt.Fun.are_of(s, h, 1n+u), (%ef : V.T(Nt.Fn.is_eq(_, Nt.Home.fn(h, u))); K.and.l(a, b, n)), ext.named(r, s, h, 1n+u, er, K.and.r(a, b, n)))
    case Con{Nt.Fun{_, _, _}, +r} Nil{} e:
      Empty.absurd(Named(Nil{}, h, u), e)

# gs: the functions of w from the place k on
def sub.home(fs: Funs(), gs: Funs(), +k: Nat, +w: Funs(), +t: Funs(), +h: Nt.Home, +nw: Named(w, h, 0n), +n: Named(gs, h, k), +d: {Drop(k, w) == gs : Funs()}, e: Ext(fs, gs, h, k)) -> S.Sub(fs, Cat(w, t)):
  match fs gs n d e:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{Nt.Fun{+f, +m0, +c0}, +r} Con{Nt.Fun{+g, +m, +c}, +s} +n +d Tuple{Tuple{+ef, +em}, er}:
      +a = Nt.Fn.is_eq(g, Nt.Home.fn(h, k))
      +b = Nt.Fun.are_of(s, h, 1n+k)
      ((%Equal.sym(Nt.Fn, f, g, ef) : S.In(Cat(w, t), _, m0); %Equal.sym(Nat, m0, m, em) : S.In(Cat(w, t), g, _);
        %Equal.sym(Nt.Fn, g, Nt.Home.fn(h, k), Same.fn.eq(g, Nt.Home.fn(h, k), K.and.l(a, b, n))) : S.In(Cat(w, t), _, m); is.found(Cat(w, t), Nt.Home.fn(h, k), g, m, c, find.at(w, k, t, h, Nt.Fun{g, m, c}, s, nw, d))),
        sub.home(r, s, 1n+k, w, t, h, nw, K.and.r(a, b, n), drop.tail(k, w, Nt.Fun{g, m, c}, s, d), er))
    case Con{Nt.Fun{_, _, _}, _} Nil{} _ _ e:
      Empty.absurd(S.Sub(fs, Cat(w, t)), e)

def skip.if(b: Bool, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +ys: Funs(), +f: Nt.Fn, +n: Nat, +h: Nt.Home, +u: Nat, +e: {Nt.Fn.is_eq(g, f) == b : Bool}, +nm: V.T(Nt.Fn.is_eq(g, Nt.Home.fn(h, u))), +away: Away(f, h), +next: S.In(ys, f, n)) ->
  V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, m, c}, z => Nt.Fun.find(ys, f)), n))):
  match b:
    case True{}:
      clash(V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(True{}, Nt.Fun{g, m, c}, z => Nt.Fun.find(ys, f)), n))), Nt.Home.is_eq(S.Fn.home(f), h), away,
        (%Same.fn.eq(g, f, e) : V.T(Nt.Home.is_eq(S.Fn.home(_), h)); near(g, h, u, nm)))
    case False{}:
      next

def skip(gs: Funs(), +t: Funs(), +f: Nt.Fn, +n: Nat, +h: Nt.Home, +u: Nat, +a: Named(gs, h, u), +away: Away(f, h), +i: S.In(t, f, n)) -> S.In(Cat(gs, t), f, n):
  match gs a:
    case Nil{} _:
      i
    case Con{Nt.Fun{+g, +m, +c}, +rest} +a:
      +x = Nt.Fn.is_eq(g, Nt.Home.fn(h, u))
      +y = Nt.Fun.are_of(rest, h, 1n+u)
      skip.if(Nt.Fn.is_eq(g, f), g, m, c, Cat(rest, t), f, n, h, u, {==}, K.and.l(x, y, a), away, skip(rest, t, f, n, h, 1n+u, K.and.r(x, y, a), away, i))

def sub.skip(xs: Funs(), +gs: Funs(), +t: Funs(), +h: Nt.Home, +a: Named(gs, h, 0n), off: S.Off(xs, h), s: S.Sub(xs, t)) -> S.Sub(xs, Cat(gs, t)):
  match xs off s:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Fun{+f, +n, _}, +rest} Tuple{o, off} Tuple{i, s}:
      (skip(gs, t, f, n, h, 0n, a, o, i), sub.skip(rest, gs, t, h, a, off, s))

def sub.app(xs: Funs(), +ys: Funs(), +gs: Funs(), a: S.Sub(xs, gs), b: S.Sub(ys, gs)) -> S.Sub(Cat(xs, ys), gs):
  match xs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{_, _, _}, +rest} Tuple{x, r}:
      (x, sub.app(rest, ys, gs, r, b))

def grown.sub(ps: Parts(), qs: Parts(), +n: Are(ps), g: Grown(ps, qs)) -> S.Sub(Nt.Parts.funs(ps), Nt.Parts.funs(qs)):
  match ps qs n g:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +r} Con{Nt.Part{_, +gs}, +s} +n Tuple{Tuple{_, +e}, g}:
      +a = {ext.named(fs, gs, h, 0n, e, part.named(h, fs, r, n)) : Named(gs, h, 0n)}
      sub.app(fs, Nt.Parts.funs(r), Cat(gs, Nt.Parts.funs(s)), sub.home(fs, gs, 0n, gs, Nt.Parts.funs(s), h, a, a, {==}, e),
        sub.skip(Nt.Parts.funs(r), gs, Nt.Parts.funs(s), h, a, off.parts(r, h, part.new(h, fs, r, n), part.rest(h, fs, r, n)), grown.sub(r, s, part.rest(h, fs, r, n), g)))
    case Nil{} Con{_, _} _ g:
      Empty.absurd(S.Sub(Nt.Parts.funs(ps), Nt.Parts.funs(qs)), g)
    case Con{Nt.Part{_, _}, _} Nil{} _ g:
      Empty.absurd(S.Sub(Nt.Parts.funs(ps), Nt.Parts.funs(qs)), g)

# The names of the new program
# ----------------------------

def grown.has(ps: Parts(), qs: Parts(), +h: Nt.Home, g: Grown(ps, qs)) -> {Nt.Parts.has(ps, h) == Nt.Parts.has(qs, h) : Bool}:
  match ps qs g:
    case Nil{} Nil{} _:
      {==}
    case Con{Nt.Part{+i, _}, +r} Con{Nt.Part{+j, _}, +s} Tuple{Tuple{+e, _}, g}:
      %e : {Bool.or(Nt.Home.is_eq(i, h), Nt.Parts.has(r, h)) == Bool.or(Nt.Home.is_eq(_, h), Nt.Parts.has(s, h)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Nt.Home.is_eq(i, h), x), Nt.Parts.has(r, h), Nt.Parts.has(s, h), grown.has(r, s, h, g))
    case Nil{} Con{Nt.Part{_, _}, _} g:
      Empty.absurd({Nt.Parts.has(ps, h) == Nt.Parts.has(qs, h) : Bool}, g)
    case Con{Nt.Part{_, _}, _} Nil{} g:
      Empty.absurd({Nt.Parts.has(ps, h) == Nt.Parts.has(qs, h) : Bool}, g)

def grown.named(ps: Parts(), qs: Parts(), +n: Are(ps), g: Grown(ps, qs)) -> Are(qs):
  match ps qs n g:
    case Nil{} Nil{} _ _:
      {==}
    case Con{Nt.Part{+h, +fs}, +r} Con{Nt.Part{+i, +gs}, +s} +n Tuple{Tuple{+e, +x}, +g}:
      %e : Are(Con{Nt.Part{_, gs}, s})
      K.and.i(Bool.not(Nt.Parts.has(s, h)) && Nt.Fun.are_of(gs, h, 0n), Nt.Parts.are_named(s),
        K.and.i(Bool.not(Nt.Parts.has(s, h)), Nt.Fun.are_of(gs, h, 0n),
          (%grown.has(r, s, h, g) : V.T(Bool.not(_)); %Equal.sym(Bool, Nt.Parts.has(r, h), False{}, part.new(h, fs, r, n)) : V.T(Bool.not(_)); {==}), ext.named(fs, gs, h, 0n, x, part.named(h, fs, r, n))),
        grown.named(r, s, part.rest(h, fs, r, n), g))
    case Nil{} Con{_, _} _ g:
      Empty.absurd(Are(qs), g)
    case Con{Nt.Part{_, _}, _} Nil{} _ g:
      Empty.absurd(Are(qs), g)

# How a home grows
# ----------------

def ext.end(fs: Funs(), +gs: Funs(), +h: Nt.Home, +u: Nat, n: Named(gs, h, Nat.add(List.length(&2, Nt.Fun, fs), u))) -> Ext(fs, Cat(fs, gs), h, u):
  match fs:
    case Nil{}:
      n
    case Con{Nt.Fun{_, _, _}, +r}:
      (({==}, {==}), ext.end(r, gs, h, 1n+u, (%add.succ(List.length(&2, Nt.Fun, r), u) : Named(gs, h, _); n)))
