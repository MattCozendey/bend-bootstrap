# The homes of a main have the functions of its blocks
# ====================================================
#
# FACT homes: f is a function that Select makes for a block of a home of the program (not one of a cut). Then the homes of the main have it there, with its
# second code when it has a site (There of site_home.bend). The frames that wait in it are those of the cuts cs of this home, a part of all cuts (Mid).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ./mark.bend as Mk
import ./site_home.bend as H
import ./valid_grow.bend as G
import ./valid_hook.bend as Vh
import ./valid_main_homes.bend as Mh
import ./valid_role.bend as R
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Cat(+xs: Cuts(), +ys: Cuts()) -> Cuts():
  List.append(&2, Cu.Cut, xs, ys)

# cs is a part of all
def Mid(+cs: Cuts(), +all: Cuts()) -> Data:
  Hp.Ex(Cuts(), l => Hp.Ex(Cuts(), r => {all == Cat(l, Cat(cs, r)) : Cuts()}))

def mid.up(+cs: Cuts(), +all: Cuts(), +ds: Cuts(), h: Mid(cs, all)) -> Mid(cs, Cat(ds, all)):
  (+l, (+r, e)) = h
  (Cat(ds, l), (r, (%Equal.sym(Cuts(), Cat(Cat(ds, l), Cat(cs, r)), Cat(ds, Cat(l, Cat(cs, r))), K.app.assoc(Cu.Cut, ds, l, Cat(cs, r))) : {Cat(ds, all) == _ : Cuts()}; Equal.cong(Cuts(), Cuts(), x => Cat(ds, x), all, Cat(l, Cat(cs, r)), e))))

# A name of a home
# ----------------

def At(+f: Nt.Fn, +h: Nt.Home) -> Data:
  Hp.Ex(Nat, i => {f == Nt.Home.fn(h, i) : Nt.Fn})

def name.if(z: Bool, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +f: Nt.Fn, +x: Nt.Fun, +h: Nt.Home, +u: Nat, +q: {Nt.Fn.is_eq(g, f) == z : Bool}, +nm: V.T(Nt.Fn.is_eq(g, Nt.Home.fn(h, u))), +e: {Nt.Fun.find.if(z, Nt.Fun{g, n, c}, _ => Nt.Fun.find(rest, f)) == Some{x} : Maybe<&2, Nt.Fun>}, more: H.Is(rest, f, x) -> At(f, h)) -> At(f, h):
  match z:
    case True{}:
      (u, (%Same.fn.eq(g, f, q) : {_ == Nt.Home.fn(h, u) : Nt.Fn}; Same.fn.eq(g, Nt.Home.fn(h, u), nm)))
    case False{}:
      more(e)

def name(xs: Funs(), +f: Nt.Fn, +x: Nt.Fun, +h: Nt.Home, +u: Nat, +nm: G.Named(xs, h, u), +e: H.Is(xs, f, x)) -> At(f, h):
  match xs:
    case Nil{}:
      K.none.some(Nt.Fun, At(f, h), x, e)
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      +a = Nt.Fn.is_eq(g, Nt.Home.fn(h, u))
      +b = Nt.Fun.are_of(rest, h, 1n+u)
      name.if(Nt.Fn.is_eq(g, f), g, n, c, rest, f, x, h, u, {==}, K.and.l(a, b, nm), e, i => name(rest, f, x, h, 1n+u, K.and.r(a, b, nm), i))

def none.if(z: Bool, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +f: Nt.Fn, +h: Nt.Home, +u: Nat, +q: {Nt.Fn.is_eq(g, f) == z : Bool}, +nm: V.T(Nt.Fn.is_eq(g, Nt.Home.fn(h, u))), +away: G.Away(f, h), more: {Nt.Fun.find(rest, f) == None{} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find.if(z, Nt.Fun{g, n, c}, _ => Nt.Fun.find(rest, f)) == None{} : Maybe<&2, Nt.Fun>}:
  match z:
    case True{}:
      G.clash({Some{Nt.Fun{g, n, c}} == None{} : Maybe<&2, Nt.Fun>}, Nt.Home.is_eq(S.Fn.home(f), h), away, (%Same.fn.eq(g, f, q) : V.T(Nt.Home.is_eq(S.Fn.home(_), h)); G.near(g, h, u, nm)))
    case False{}:
      more

# a function of another home is not among those of h
def none(xs: Funs(), +f: Nt.Fn, +h: Nt.Home, +u: Nat, +nm: G.Named(xs, h, u), +away: G.Away(f, h)) -> {Nt.Fun.find(xs, f) == None{} : Maybe<&2, Nt.Fun>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      +a = Nt.Fn.is_eq(g, Nt.Home.fn(h, u))
      +b = Nt.Fun.are_of(rest, h, 1n+u)
      none.if(Nt.Fn.is_eq(g, f), g, n, c, rest, f, h, u, {==}, K.and.l(a, b, nm), away, none(rest, f, h, 1n+u, K.and.r(a, b, nm), away))

def away.fn(+h: Nt.Home, +i: Nt.Home, +v: Nat, +ne: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> G.Away(Nt.Home.fn(i, v), h):
  %G.home.fn(i, v) : {Nt.Home.is_eq(_, h) == False{} : Bool}
  ne

def away.at(+f: Nt.Fn, +h: Nt.Home, +i: Nt.Home, a: At(f, i), +ne: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> G.Away(f, h):
  (+v, e) = a
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(i, v), e) : G.Away(_, h)
  away.fn(h, i, v, ne)

# past another home
def past(+ys: Funs(), +gs: Funs(), +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +i: Nt.Home, +b: Nat, +bs: Nat, +ws: H.Ws(), +h: Nt.Home, +nm: G.Named(ys, h, 0n), +ne: {Nt.Home.is_eq(i, h) == False{} : Bool}, +at: At(f, i), t: H.There(gs, f, a, n, c, i, b, bs, ws)) -> H.There(R.Cat(ys, gs), f, a, n, c, i, b, bs, ws):
  match t:
    case Inl{e}:
      Inl{H.skip.find(ys, gs, f, Sl.Fun.of(a, f, n, c), none(ys, f, h, 0n, nm, away.at(f, h, i, at, ne)), e)}
    case Inr{Tuple{+a0, Tuple{+v, Tuple{ea, Tuple{e, d}}}}}:
      +k = Nt.Home.fn(i, v)
      Inr{(a0, (v, (ea, (H.skip.find(ys, gs, f, Nt.Fun{f, n, Mk.First(a0, f, n, k, c)}, none(ys, f, h, 0n, nm, away.at(f, h, i, at, ne)), e),
        H.skip.find(ys, gs, k, Nt.Fun{k, n, Ma.Site.ins(c, b, bs, ws, n, Nil{})}, none(ys, k, h, 0n, nm, away.fn(h, i, v, ne)), d)))))}

# The homes
# ---------

def Has(+qs: List<&2, Nt.Part>, +h: Nt.Home) -> Data:
  {Nt.Parts.has(qs, h) == True{} : Bool}

# the homes qs of a main have the function f of the code c
def Res(+all: Cuts(), +qs: List<&2, Nt.Part>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names) -> Data:
  Hp.Ex(Nt.Home, h => Hp.Ex(Cuts(), cs => Gc.And(Mid(cs, all), Gc.And(Has(qs, h), Gc.And(At(f, h), H.There(Nt.Parts.funs(qs), f, a, n, c, h, b, bs, Ma.Cuts.waits(cs, ns)))))))

def other.if(z: Bool, +i: Nt.Home, +h: Nt.Home, +qs: List<&2, Nt.Part>, +q: {Nt.Home.is_eq(i, h) == z : Bool}, +no: {Nt.Parts.has(qs, h) == False{} : Bool}, +has: Has(qs, i)) -> {z == False{} : Bool}:
  match z:
    case True{}:
      G.clash({True{} == False{} : Bool}, Nt.Parts.has(qs, h), no, (%Same.home.eq(i, h, q) : Has(qs, _); has))
    case False{}:
      {==}

def next(+all: Cuts(), +ds: Cuts(), +h: Nt.Home, +ys: Funs(), +qs: List<&2, Nt.Part>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names, +nm: G.Named(ys, h, 0n), +new: {Nt.Parts.has(qs, h) == False{} : Bool}, r: Res(all, qs, f, a, n, c, b, bs, ns)) -> Res(Cat(ds, all), Con{Nt.Part{h, ys}, qs}, f, a, n, c, b, bs, ns):
  match r:
    case Tuple{+i, Tuple{+cs, Tuple{mid, Tuple{+has, Tuple{+at, t}}}}}:
      +ne = {other.if(Nt.Home.is_eq(i, h), i, h, qs, {==}, new, has) : {Nt.Home.is_eq(i, h) == False{} : Bool}}
      (i, (cs, (mid.up(cs, all, ds, mid), ((%Equal.sym(Bool, Nt.Parts.has(qs, i), True{}, has) : {Bool.or(Nt.Home.is_eq(h, i), _) == True{} : Bool}; K.or.t(Nt.Home.is_eq(h, i))), (at, past(ys, Nt.Parts.funs(qs), f, a, n, c, i, b, bs, Ma.Cuts.waits(cs, ns), h, nm, ne, at, t))))))

def there.at(+gs: Funs(), +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +i: Nt.Home, +b: Nat, +bs: Nat, +ws: H.Ws(), +h: Nt.Home, +nm: G.Named(gs, h, 0n), t: H.There(gs, f, a, n, c, i, b, bs, ws)) -> At(f, h):
  match t:
    case Inl{+e}:
      name(gs, f, Sl.Fun.of(a, f, n, c), h, 0n, nm, e)
    case Inr{Tuple{+a0, Tuple{+v, Tuple{_, Tuple{+e, _}}}}}:
      name(gs, f, Nt.Fun{f, n, Mk.First(a0, f, n, Nt.Home.fn(i, v), c)}, h, 0n, nm, e)

def here(+xs: Funs(), +ds: Cuts(), +all: Cuts(), +h: Nt.Home, +qs: List<&2, Nt.Part>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names, +no: H.No.lim(c), +nm: G.Named(Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns)), h, 0n), +e: H.Is(xs, f, Sl.Fun.of(a, f, n, c))) ->
  Res(Cat(ds, all), Con{Nt.Part{h, Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns))}, qs}, f, a, n, c, b, bs, ns):
  +ws = Ma.Cuts.waits(ds, ns)
  +ys = Mh.Sited(h, xs, b, bs, ws)
  +one = {H.home(xs, Nil{}, a, f, n, c, h, b, bs, ws, no, nm, e) : H.There(R.Cat(ys, Nil{}), f, a, n, c, h, b, bs, ws)}
  +one2 = {(%K.app.nil(Nt.Fun, ys) : H.There(_, f, a, n, c, h, b, bs, ws); one) : H.There(ys, f, a, n, c, h, b, bs, ws)}
  (h, (ds, ((Nil{}, (all, {==})), ((%Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, Same.home.refl(h)) : {Bool.or(_, Nt.Parts.has(qs, h)) == True{} : Bool}; {==}), (there.at(ys, f, a, n, c, h, b, bs, ws, h, nm, one2), H.home(xs, Nt.Parts.funs(qs), a, f, n, c, h, b, bs, ws, no, nm, e))))))

def con.if(z: Maybe<&2, Nt.Fun>, +xs: Funs(), +tl: Funs(), +ds: Cuts(), +all: Cuts(), +h: Nt.Home, +qs: List<&2, Nt.Part>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names, +no: H.No.lim(c), +nm: G.Named(Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns)), h, 0n), +new: {Nt.Parts.has(qs, h) == False{} : Bool},
  +q: {Nt.Fun.find(xs, f) == z : Maybe<&2, Nt.Fun>}, +e: {Maybe.or(&2, Nt.Fun, z, Nt.Fun.find(tl, f)) == Some{Sl.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}, more: H.Is(tl, f, Sl.Fun.of(a, f, n, c)) -> Res(all, qs, f, a, n, c, b, bs, ns)) -> Res(Cat(ds, all), Con{Nt.Part{h, Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns))}, qs}, f, a, n, c, b, bs, ns):
  match z:
    case Some{+g}:
      here(xs, ds, all, h, qs, f, a, n, c, b, bs, ns, no, nm, Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(xs, f), Some{g}, Some{Sl.Fun.of(a, f, n, c)}, q, e))
    case None{}:
      next(all, ds, h, Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns)), qs, f, a, n, c, b, bs, ns, nm, new, more(e))

# FACT homes: cf: the functions of the cuts, hk: that of the hook
def homes(~limits: Cfg.Limits, ps: List<&2, Fs.Part>, +u: Nat, +cf: Funs(), +hk: Funs(), +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names, +no: H.No.lim(c), +nm: G.Are(Vh.With(Mh.Sites(~limits, ps, u, b, bs, ns), cf, hk)), +e: H.Is(Nt.Parts.funs(Cu.Parts.funs(~limits, ps)), f, Sl.Fun.of(a, f, n, c))) ->
  Res(Cu.Parts.cuts(ps, u, Cu.End.value{}), Vh.With(Mh.Sites(~limits, ps, u, b, bs, ns), cf, hk), f, a, n, c, b, bs, ns):
  match ps:
    case Nil{}:
      K.none.some(Nt.Fun, Res(Nil{}, Vh.With(Nil{}, cf, hk), f, a, n, c, b, bs, ns), Sl.Fun.of(a, f, n, c), e)
    case Con{Fs.Part{+h, +cs}, +rest}:
      +ds = {Cu.Blocks.cuts(cs, u, Cu.End.value{}) : Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, ds), u)
      +xs = Sl.Home.funs(~limits, cs)
      +tl = Nt.Parts.funs(Cu.Parts.funs(~limits, rest))
      +qs = Vh.With(Mh.Sites(~limits, rest, w, b, bs, ns), cf, hk)
      +ys = Mh.Sited(h, xs, b, bs, Ma.Cuts.waits(ds, ns))
      con.if(Nt.Fun.find(xs, f), xs, tl, ds, Cu.Parts.cuts(rest, w, Cu.End.value{}), h, qs, f, a, n, c, b, bs, ns, no, G.part.named(h, ys, qs, nm), G.part.new(h, ys, qs, nm), {==},
        (%F.fun.app(xs, tl, f) : {_ == Some{Sl.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}; e), i => homes(~limits, rest, w, cf, hk, f, a, n, c, b, bs, ns, no, G.part.rest(h, ys, qs, nm), i))
