# The offers of the cuts of a program
# ===================================
#
# FACT placed: for each cut of a well formed program and each list vs of values, the run beside of its frame gets stuck or wrong before the push, or the
# frame has as many values as the cut says and its offer is there: it is what the mask of the cut lets go over. FACT has.in: what state.bend
# has of a cut (Cuts.has) is about one of these cuts. FACT sent: a row with the same levels, but for lists of one value, is Offer.same as it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ./call_spec.bend as C
import ./cut_offer.bend as O
import ./home_found.bend as Hf
import ./more_run.bend as M
import ./state.bend as St

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Cuts() -> Data:
  List<&2, Cu.Cut>

# One frame
# ---------

def Frame.place(f: Nt.Fn, vs: Fl.Val) -> Pa.Place:
  Pa.Place{Fl.Frame{f, vs}, [0n]}

# F with the values vs is offered: there are n values with the one that it waits for, and m is the mask
def Offered(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32) -> Data:
  K.P2({n == 1n+Fl.Val.length(vs) : Nat}, A.Ex(Nat, k => {Pa.Place.offer(k, bs, Frame.place(f, vs)) == Some{O.Row.offer(f, vs, m)} : Maybe<&2, Pa.Offer>}))

# or it gets stuck or wrong before the push
def Placed(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32) -> Data:
  Either<&2, &2, O.Fails(bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}])), Offered(bs, f, vs, n, m)>

# the block of f has the code c with n values, and it has the cut r with the mask m
def Site(+bs: M.Bs(), +f: Nt.Fn, +n: Nat, +m: U32, +c: Fl.Code, +r: Fl.Code) -> Data:
  K.P2({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>},
    K.P2({Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{r} : Maybe<&2, Fl.Code>}, K.P2(T(Nat.is_le(n, 31n)), {m == Cu.End.mask(Cu.End.value{}, c, n) : U32})))

def sub.one(+n: Nat) -> {Nat.sub(1n+n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the start of the code, and the run from there
def go.placed(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +c: Fl.Code, +r: Fl.Code, +few: T(Nat.is_lt(Fl.Val.length(vs), 32n)), +e: {Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]) == Wa.St(c, O.Env(vs), Nil{}) : Fl.Step},
  +q: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{r} : Maybe<&2, Fl.Code>}, w: O.Way(bs, c, O.Env(vs), Nil{})) -> Placed(bs, f, vs, 1n+Fl.Val.length(vs), Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{})):
  match w:
    case Inl{a}:
      Inl{(%Equal.sym(Fl.Step, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), Wa.St(c, O.Env(vs), Nil{}), e) : O.Fails(bs, _); a)}
    case Inr{+b}:
      Inr{({==}, (O.depth(c), O.offer(O.At{bs, f, vs, c}, ((e, b), (few, (r, q))))))}

# ok: the frame has as many values as its block takes
def start.placed(ok: Bool, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +n: Nat, +c: Fl.Code, +r: Fl.Code, +i: {Nat.is_eq(n, 1n+Fl.Val.length(vs)) == ok : Bool}, +e: {Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]) == Fl.Step.start(ok, c, O.Env(vs), Nil{}) : Fl.Step},
  +few: T(Nat.is_le(n, 31n)), +q: {Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{r} : Maybe<&2, Fl.Code>}) -> Placed(bs, f, vs, n, Cu.End.mask(Cu.End.value{}, c, n)):
  match ok:
    case False{}:
      Inl{(0n, (%Equal.sym(Fl.Step, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), Fl.Step.wrong{}, e) : T(O.Step.fails(Fl.State.run(0n, bs, _))); {==}))}
    case True{}:
      +l = Fl.Val.length(vs)
      +en = {K.eq.nat(n, 1n+l, i) : {n == 1n+l : Nat}}
      %Equal.sym(Nat, n, 1n+l, en) : Placed(bs, f, vs, _, Cu.End.mask(Cu.End.value{}, c, _))
      %Equal.sym(Nat, Nat.sub(1n+l, 1n), l, sub.one(l)) : Placed(bs, f, vs, 1n+l, Cu.Mask.of(_, c, 1n+l, Cu.End.value{}))
      +q2 = {(%en : {Cu.Code.cut(c, _, [0n], Cu.End.value{}) == Some{r} : Maybe<&2, Fl.Code>}; q) : {Cu.Code.cut(c, 1n+l, [0n], Cu.End.value{}) == Some{r} : Maybe<&2, Fl.Code>}}
      go.placed(bs, f, vs, c, r, K.lt.succ(l, 31n, K.le.lt(l, 31n, (%en : T(Nat.is_le(_, 31n)); few))), e, q2, O.way(c, bs, [0n], O.Env(vs), Nil{}, 1n+l, Cu.End.value{}, r, q2))

def ret.start(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +n: Nat, +c: Fl.Code, h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}) ->
  {Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]) == Fl.Step.start(Nat.is_eq(n, 1n+Fl.Val.length(vs)), c, O.Env(vs), Nil{}) : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, h) : {Fl.Step.enter(_, Fl.Way.frame{}, O.Env(vs), Nil{}) == Fl.Step.start(Nat.is_eq(n, 1n+Fl.Val.length(vs)), c, O.Env(vs), Nil{}) : Fl.Step}
  {==}

# FACT: a site is offered, or it fails before
def site(+bs: M.Bs(), +f: Nt.Fn, +n: Nat, +m: U32, +c: Fl.Code, +r: Fl.Code, +vs: Fl.Val, s: Site(bs, f, n, m, c, r)) -> Placed(bs, f, vs, n, m):
  (h, (+q, (+few, e))) = s
  %Equal.sym(U32, m, Cu.End.mask(Cu.End.value{}, c, n), e) : Placed(bs, f, vs, n, _)
  start.placed(Nat.is_eq(n, 1n+Fl.Val.length(vs)), bs, f, vs, n, c, r, {==}, ret.start(bs, f, vs, n, c, h), few, q)

# The cuts of a program
# ---------------------

# x is one of cs
def Is.in(cs: Cuts(), +x: Cu.Cut) -> Data:
  match cs:
    case Nil{}:
      Empty
    case Con{+y, rest}:
      Gc.Alt({y == x : Cu.Cut}, Is.in(rest, x))

# where the cut x comes from
def From(+bs: M.Bs(), x: Cu.Cut) -> Data:
  match x:
    case Cu.Cut{+f, +n, +m, _}:
      A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => Site(bs, f, n, m, c, r)))

def Maybe.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs()) -> Data:
  match z:
    case Some{x}:
      From(bs, x)
    case None{}:
      Unit

def when.from(z: Maybe<&2, Fl.Code>, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +few: T(Nat.is_le(n, 31n)), +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +q: {Cu.Code.cut(c, n, [0n], Cu.End.value{}) == z : Maybe<&2, Fl.Code>}) ->
  Maybe.from(Cu.Cut.when(z, f, n, c, g, Cu.End.value{}), bs):
  match z:
    case Some{+r}:
      (c, (r, (h, (q, (few, {==})))))
    case None{}:
      Unit{}

def of.from(few: Bool, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +i: {Nat.is_le(n, 31n) == few : Bool}, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}) -> Maybe.from(Cu.Cut.of(few, f, n, c, g, Cu.End.value{}), bs):
  match few:
    case True{}:
      when.from(Cu.Code.cut(c, n, [0n], Cu.End.value{}), bs, f, n, c, g, i, h, {==})
    case False{}:
      Unit{}

def block.from(b: Fl.Block, +bs: M.Bs(), +g: Nt.Fn, h: Hf.Found(bs, b)) -> Maybe.from(Cu.Block.cut(b, g, Cu.End.value{}), bs):
  match b h:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c} +h:
      of.from(Nat.is_le(n, 31n), bs, f, n, c, g, {==}, h)
    case Fl.Block{_, Fl.Way.run{}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _} _:
      Unit{}

def add.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs(), +x: Cu.Cut, +u: Nat, more: Nat -> Cuts(), a: Maybe.from(z, bs), h: Is.in(Cu.Cuts.add(z, u, more), x), ih: @+v: Nat -> Is.in(more(v), x) -> From(bs, x)) -> From(bs, x):
  match z h:
    case None{} h:
      ih(u)(h)
    case Some{+y} Inl{e}:
      %e : From(bs, _)
      a
    case Some{+y} Inr{h}:
      ih(1n+u)(h)

def blocks.from(cs: List<&2, Fl.Block>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Hf.Founds(cs, bs), h: Is.in(Cu.Blocks.cuts(cs, u, Cu.End.value{}), x)) -> From(bs, x):
  match cs f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{+b, +rest} Tuple{a, +g}:
      add.from(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), Cu.End.value{}), bs, x, u, v => Cu.Blocks.cuts(rest, v, Cu.End.value{}), block.from(b, bs, Nt.Home.fn(Cu.Home.cuts(), u), a), h, +v => i => blocks.from(rest, bs, v, x, g, i))

def in.up(+y: Cu.Cut, +rest: Cuts(), +ds: Cuts(), +x: Cu.Cut, h: Gc.Alt(Is.in(rest, x), Is.in(ds, x))) -> Gc.Alt(Is.in(Con{y, rest}, x), Is.in(ds, x)):
  match h:
    case Inl{a}:
      Inl{Inr{a}}
    case Inr{b}:
      Inr{b}

def in.app(cs: Cuts(), +ds: Cuts(), +x: Cu.Cut, h: Is.in(List.append(&2, Cu.Cut, cs, ds), x)) -> Gc.Alt(Is.in(cs, x), Is.in(ds, x)):
  match cs h:
    case Nil{} h:
      Inr{h}
    case Con{+y, +rest} Inl{e}:
      Inl{Inl{e}}
    case Con{+y, +rest} Inr{h}:
      in.up(y, rest, ds, x, in.app(rest, ds, x, h))

# the blocks of each home are found
def Parts.found(ps: List<&2, Fs.Part>, +bs: M.Bs()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Fs.Part{_, cs}, rest}:
      K.P2(Hf.Founds(cs, bs), Parts.found(rest, bs))

def parts.found(ps: List<&2, Fs.Part>, +qs: List<&2, Fs.Part>, +st: M.Bs(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, List.append(&2, Fs.Part, qs, ps)}))) -> Parts.found(ps, J.Raw(Fs.Prog{st, List.append(&2, Fs.Part, qs, ps)})):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +cs}, +rest}:
      +p = {Fs.Part{h, cs} : Fs.Part}
      (Hf.home.found(Fs.Prog{st, List.append(&2, Fs.Part, qs, Con{p, rest})}, ok, h, cs, Hf.among.r(qs, Con{p, rest}, h, cs, Inl{({==}, {==})})),
        (%K.app.assoc(Fs.Part, qs, [p], rest) : Parts.found(rest, J.Raw(Fs.Prog{st, _}));
          parts.found(rest, List.append(&2, Fs.Part, qs, [p]), st, (%Equal.sym(List<&2, Fs.Part>, List.append(&2, Fs.Part, List.append(&2, Fs.Part, qs, [p]), rest), List.append(&2, Fs.Part, qs, Con{p, rest}), K.app.assoc(Fs.Part, qs, [p], rest)) : T(Fs.Prog.is_ok(Fs.Prog{st, _})); ok))))

def alt(-X: Data, -Y: Data, -G: Data, h: Gc.Alt(X, Y), f: X -> G, g: Y -> G) -> G:
  match h:
    case Inl{x}:
      f(x)
    case Inr{y}:
      g(y)

def parts.from(ps: List<&2, Fs.Part>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Parts.found(ps, bs), h: Is.in(Cu.Parts.cuts(ps, u, Cu.End.value{}), x)) -> From(bs, x):
  match ps f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{Fs.Part{+g, +cs}, +rest} Tuple{+a, +b}:
      +ds = {Cu.Blocks.cuts(cs, u, Cu.End.value{}) : Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, ds), u)
      alt(Is.in(ds, x), Is.in(Cu.Parts.cuts(rest, w, Cu.End.value{}), x), From(bs, x), in.app(ds, Cu.Parts.cuts(rest, w, Cu.End.value{}), x, h), i => blocks.from(cs, bs, u, x, a, i), i => parts.from(rest, bs, w, x, b, i))

def Prog.cuts(q: Fs.Prog) -> Cuts():
  match q:
    case Fs.Prog{_, ps}:
      Cu.Parts.cuts(ps, 0n, Cu.End.value{})

# FACT: each cut of a program comes from a block of it
def from(q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +x: Cu.Cut, h: Is.in(Prog.cuts(q), x)) -> From(Fs.Prog.blocks(q), x):
  match q:
    case Fs.Prog{+st, +ps}:
      parts.from(ps, J.Raw(Fs.Prog{st, ps}), 0n, x, parts.found(ps, Nil{}, st, ok), h)

def placed.of(+q: Fs.Prog, +f: Nt.Fn, +n: Nat, +m: U32, +vs: Fl.Val, h: A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => Site(Fs.Prog.blocks(q), f, n, m, c, r)))) -> Placed(Fs.Prog.blocks(q), f, vs, n, m):
  (+c, (+r, s)) = h
  site(Fs.Prog.blocks(q), f, n, m, c, r, vs, s)

# FACT: the frame of a cut is offered with the mask of the cut, or it fails before
def placed(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +n: Nat, +m: U32, +b: Fl.Block, +vs: Fl.Val, h: Is.in(Prog.cuts(q), Cu.Cut{f, n, m, b})) -> Placed(Fs.Prog.blocks(q), f, vs, n, m):
  placed.of(q, f, n, m, vs, from(q, ok, Cu.Cut{f, n, m, b}, h))

# the frame function f, the name g of the cut, and k values besides the one that f waits for
def Names(x: Cu.Cut, +f: Nt.Fn, +g: Nt.Fn, +k: Nat) -> Data:
  match x:
    case Cu.Cut{h, n, _, Fl.Block{u, _, _, _}}:
      Gc.And({h == f : Nt.Fn}, Gc.And({u == g : Nt.Fn}, {Nat.sub(n, 1n) == k : Nat}))

def has.up(+y: Cu.Cut, +rest: Cuts(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, h: A.Ex(Cu.Cut, x => K.P2(Is.in(rest, x), Names(x, f, g, k)))) -> A.Ex(Cu.Cut, x => K.P2(Is.in(Con{y, rest}, x), Names(x, f, g, k))):
  (+x, (a, b)) = h
  (x, (Inr{a}, b))

# FACT: the cut that state.bend speaks of is one of them
def has.in(cs: Cuts(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, h: C.Cuts.has(cs, f, g, k)) -> A.Ex(Cu.Cut, x => K.P2(Is.in(cs, x), Names(x, f, g, k))):
  match cs h:
    case Nil{} h:
      Empty.absurd(A.Ex(Cu.Cut, x => K.P2(Is.in(Nil{}, x), Names(x, f, g, k))), h)
    case Con{Cu.Cut{+u, +n, +m, Fl.Block{+v, +w, +l, +c}}, +rest} Inl{e}:
      (Cu.Cut{u, n, m, Fl.Block{v, w, l, c}}, (Inl{{==}}, e))
    case Con{Cu.Cut{+u, +n, +m, Fl.Block{+v, +w, +l, +c}}, +rest} Inr{h}:
      has.up(Cu.Cut{u, n, m, Fl.Block{v, w, l, c}}, rest, f, g, k, has.in(rest, f, g, k, h))

# The row
# -------

# FACT: a call with the levels of the offer, but for lists of one value, is Offer.same as it
def sent(+f: Nt.Fn, +vs: Fl.Val, +m: U32, +us: Fl.Val, h: St.Levels.same(us, O.Row.values(vs, m, 1n))) -> St.Offer.same(Pa.Offer{f, us, Con{0n, O.Row.holes(vs, m, 1n)}}, O.Row.offer(f, vs, m)):
  ({==}, ({==}, h))
