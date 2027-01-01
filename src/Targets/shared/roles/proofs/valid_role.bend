# roles: from the ordinary program to that of a role
# ==================================================
#
# The program Fs.Prog{st, ps}, already joined, is valid by the ordinary law. A role has other functions rs in place of the runtime, which
# have the same names, adds the functions gl to those that start the program, and has the homes hs, which have the same names too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/valid_rt.bend as R
import ../../../../Compiler/Select/proofs/valid_all.bend as A
import ./valid_block_spec.bend as Bs
import ./valid_deep.bend as D
import ./valid_grow.bend as G
import ./valid_more.bend as M
import ./valid_need.bend as N
import ./valid_site.bend as Si
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Parts() -> Data:
  List<&2, Nt.Part>

def Cat(xs: Funs(), ys: Funs()) -> Funs():
  List.append(&2, Nt.Fun, xs, ys)

def Join(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

def Len(xs: Funs()) -> Nat:
  List.length(&2, Nt.Fun, xs)

# Bounds
# ------

# the functions of the runtime that have no bound in V.Depths
def Pad() -> Nats():
  [14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n]

def First() -> Nats():
  Join(V.Depths(), Pad())

# those after the ones of the runtime
def More(+ss: Funs(), +es: Nats()) -> Nats():
  Join(Pad(), Join(Si.ends(ss), es))

def Deep(+ss: Funs(), +es: Nats()) -> Nats():
  Join(V.Depths(), More(ss, es))

# The program of the ordinary law
# -------------------------------

def Homes(rs: Funs(), hs: Parts()) -> Parts():
  Con{Nt.Part{Nt.Home.rt{}, rs}, hs}

def Whole(rs: Funs(), hs: Parts()) -> Funs():
  Nt.Parts.funs(Homes(rs, hs))

def Good(+rs: Funs(), +hs: Parts()) -> Data:
  K.P2(G.Are(Homes(rs, hs)), M.Valid(Whole(rs, hs), Whole(rs, hs), V.Depths()))

def Was(+z: Rt.Layout, st: List<&2, Fl.Block>) -> Funs():
  Cat(Rt.Runtime.funs.of(z), Sl.Blocks.sel(st))

def Flows(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  V.T(Fs.Prog.is_ok(Fs.Prog{st, ps}))

# with any functions r of the runtime, so that Bend does not unfold them
def good.whole(+r: Funs(), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, n: G.Are(Homes(Cat(r, Sl.Blocks.sel(st)), Raw.Parts.sel(ps))),
  h: V.T(Nt.Fun.all_valid(Fi.Prog.whole(r, st, ps), Fi.Prog.whole(r, st, ps), V.Depths()))) -> Good(Cat(r, Sl.Blocks.sel(st)), Raw.Parts.sel(ps)):
  (n, h)

def was(+z: Rt.Layout, +st: List<&2, Fl.Block>) -> {Cat(Rt.Runtime.funs.of(z), Sl.Blocks.sel(st)) == Was(z, st) : Funs()}:
  {==}

def good(+z: Rt.Layout, +fits: V.T(Lm.Layout.fits(z)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Flows(st, ps)) -> Good(Was(z, st), Raw.Parts.sel(ps)):
  +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
  +t1 = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
  +t2 = Fs.Parts.are_named(ps)
  +t3 = Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  +t4 = Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), bs)
  +h4 = {ok : V.T(t1 && t2 && t3 && t4)}
  +h3 = {K.and.l(t1 && t2 && t3, t4, h4) : V.T(t1 && t2 && t3)}
  +h2 = {K.and.l(t1 && t2, t3, h3) : V.T(t1 && t2)}
  +n1 = {K.and.l(t1, t2, h2) : V.T(t1)}
  +n2 = {K.and.r(t1, t2, h2) : V.T(t2)}
  %was(z, st) : Good(_, Raw.Parts.sel(ps))
  good.whole(Rt.Runtime.funs.of(z), st, ps, A.all.named(z, st, ps, n1, n2), A.whole.all(z, st, ps, A.all.valid(z, fits, st, ps, (n1, n2), K.and.r(t1 && t2, t3, h3), K.and.r(t1 && t2 && t3, t4, h4))))

# The new program has the old one
# -------------------------------

# the functions fs and gs have the same names, and take as many words
def are.same(fs: Funs(), gs: Funs()) -> Bool:
  match fs gs:
    case Nil{} Nil{}:
      True{}
    case Con{Nt.Fun{f, n, _}, r} Con{Nt.Fun{g, m, _}, s}:
      (Nt.Fn.is_eq(f, g) && Nat.is_eq(n, m)) && are.same(r, s)
    case _ _:
      False{}

def ext.head(fs: Funs(), gs: Funs(), +xs: Funs(), +ys: Funs(), +h: Nt.Home, +u: Nat, +e: V.T(are.same(fs, gs)), x: G.Ext(xs, ys, h, Nat.add(Len(fs), u))) -> G.Ext(Cat(fs, xs), Cat(gs, ys), h, u):
  match fs gs e:
    case Nil{} Nil{} _:
      x
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +e:
      +a = Nt.Fn.is_eq(f, g)
      +b = Nat.is_eq(n, m)
      +ab = {K.and.l(a && b, are.same(r, s), e) : V.T(a && b)}
      ((Same.fn.eq(f, g, K.and.l(a, b, ab)), K.eq.nat(n, m, K.and.r(a, b, ab))),
        ext.head(r, s, xs, ys, h, 1n+u, K.and.r(a && b, are.same(r, s), e), (%G.add.succ(Len(r), u) : G.Ext(xs, ys, h, _); x)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} e:
      K.ff(G.Ext(Cat(Nil{}, xs), Cat(Con{Nt.Fun{g, m, d}, s}, ys), h, u), e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} e:
      K.ff(G.Ext(Cat(Con{Nt.Fun{f, n, c}, r}, xs), Cat(Nil{}, ys), h, u), e)

# r: the runtime before; rs: that of the role
def grown(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: Parts(), +hs: Parts(), +same: V.T(are.same(r, rs)), +ng: G.Named(gl, Nt.Home.rt{}, Nat.add(Len(r), Len(ss))), gh: G.Grown(ps, hs)) ->
  G.Grown(Homes(Cat(r, ss), ps), Homes(Cat(rs, Cat(ss, gl)), hs)):
  (({==}, ext.head(r, rs, ss, Cat(ss, gl), Nt.Home.rt{}, 0n, same, (%Equal.sym(Nat, Nat.add(Len(r), 0n), Len(r), G.add.zero(Len(r))) : G.Ext(ss, Cat(ss, gl), Nt.Home.rt{}, _);
    G.ext.end(ss, gl, Nt.Home.rt{}, Len(r), (%K.add.comm(Len(r), Len(ss)) : G.Named(gl, Nt.Home.rt{}, _); ng))))), gh)

# The functions that stay
# -----------------------

def New(rs: Funs(), +ss: Funs(), gl: Funs()) -> Funs():
  Cat(rs, Cat(ss, gl))

# those of the program, which are no functions of the runtime. b: the test for a home
def Defs(ps: Parts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{Nt.Home.rt{}, _}, _}:
      Empty
    case Con{Nt.Part{Nt.Home.def{_, _}, _}, rest}:
      Defs(rest)

def defs.of(ps: Parts(), +no: {Nt.Parts.has(ps, Nt.Home.rt{}) == False{} : Bool}) -> Defs(ps):
  match ps no:
    case Nil{} _:
      Unit{}
    case Con{Nt.Part{Nt.Home.rt{}, _}, _} no:
      K.ft(Empty, no)
    case Con{Nt.Part{Nt.Home.def{_, _}, _}, +rest} no:
      defs.of(rest, no)

def ends.app(xs: Funs(), +ys: Funs()) -> {Si.ends(Cat(xs, ys)) == Join(Si.ends(xs), Si.ends(ys)) : Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nats(), Nats(), r => Con{14n, r}, Si.ends(Cat(rest, ys)), Join(Si.ends(rest), Si.ends(ys)), ends.app(rest, ys))

# the functions of homes that are not the one of the runtime have the largest bound
def homes.ends(ps: Parts(), +ds: Nats(), +n: G.Are(ps), d: Defs(ps)) -> N.Bounds(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), ds):
  match ps n d:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Part{Nt.Home.rt{}, _}, _} _ d:
      Empty.absurd(N.Bounds(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), ds), d)
    case Con{Nt.Part{Nt.Home.def{+s, +k}, +fs}, +rest} +n d:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +tl = Nt.Parts.funs(rest)
      %Equal.sym(Nats(), Si.ends(Cat(fs, tl)), Join(Si.ends(fs), Si.ends(tl)), ends.app(fs, tl)) : N.Bounds(Cat(fs, tl), _, ds)
      D.bounds.app(fs, Si.ends(fs), tl, Si.ends(tl), ds, D.ends.def(fs, s, k, 0n, ds, G.part.named(h, fs, rest, n)), homes.ends(rest, ds, G.part.rest(h, fs, rest, n), d))

def named.tail(xs: Funs(), +ys: Funs(), +u: Nat, +n: G.Named(Cat(xs, ys), Nt.Home.rt{}, u)) -> G.Named(ys, Nt.Home.rt{}, Nat.add(Len(xs), u)):
  match xs n:
    case Nil{} n:
      n
    case Con{Nt.Fun{+f, +m, +c}, +rest} +n:
      %Equal.sym(Nat, 1n+Nat.add(Len(rest), u), Nat.add(Len(rest), 1n+u), G.add.succ(Len(rest), u)) : G.Named(ys, Nt.Home.rt{}, _)
      named.tail(rest, ys, 1n+u, K.and.r(Nt.Fn.is_eq(f, Nt.Fn.rt{u}), Nt.Fun.are_of(Cat(rest, ys), Nt.Home.rt{}, 1n+u), n))

# r: the runtime before, whose bounds are First
def stay.first(+r: Funs(), +ss: Funs(), +ps: Parts(), +fs: Funs(), +xs: Nats(), +sub: S.Sub(Whole(Cat(r, ss), ps), fs), +b: V.T(D.are.these(r, First(), V.Depths())), g: Good(Cat(r, ss), ps)) -> N.Are(r, First(), fs, Join(V.Depths(), xs)):
  match g:
    case Tuple{_, +h}:
      +w = Whole(Cat(r, ss), ps)
      D.moved(r, First(), w, fs, V.Depths(), xs, sub, D.these.bounds(r, First(), V.Depths(), b), M.split.l(r, ss, w, V.Depths(), M.split.l(Cat(r, ss), Nt.Parts.funs(ps), w, V.Depths(), h)))

# and those that start the program, which come after n of the runtime
def stay.start(+r: Funs(), +ss: Funs(), +ps: Parts(), +fs: Funs(), +xs: Nats(), +sub: S.Sub(Whole(Cat(r, ss), ps), fs), +past: {D.Drop(Len(r), V.Depths()) == Nil{} : Nats()}, g: Good(Cat(r, ss), ps)) -> N.Are(ss, Si.ends(ss), fs, Join(V.Depths(), xs)):
  match g:
    case Tuple{+n, +h}:
      +w = Whole(Cat(r, ss), ps)
      +nm = {G.part.named(Nt.Home.rt{}, Cat(r, ss), ps, n) : G.Named(Cat(r, ss), Nt.Home.rt{}, 0n)}
      D.moved(ss, Si.ends(ss), w, fs, V.Depths(), xs, sub, D.ends.past(ss, Len(r), V.Depths(), (%G.add.zero(Len(r)) : G.Named(ss, Nt.Home.rt{}, _); named.tail(r, ss, 0n, nm)), past),
        M.split.r(r, ss, w, V.Depths(), M.split.l(Cat(r, ss), Nt.Parts.funs(ps), w, V.Depths(), h)))

# and those of the homes
def stay.homes(+r: Funs(), +ss: Funs(), +ps: Parts(), g: Good(Cat(r, ss), ps)) ->
  N.Are(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), Whole(Cat(r, ss), ps), V.Depths()):
  match g:
    case Tuple{+n, +h}:
      +w = Whole(Cat(r, ss), ps)
      +hd = {Nt.Home.rt{} : Nt.Home}
      D.are.of(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), w, V.Depths(), homes.ends(ps, V.Depths(), G.part.rest(hd, Cat(r, ss), ps, n), defs.of(ps, G.part.new(hd, Cat(r, ss), ps, n))), M.split.r(Cat(r, ss), Nt.Parts.funs(ps), w, V.Depths(), h))

# The functions of the role
# -------------------------

def first.at(xs: Funs(), +ys: Funs()) -> {G.Drop(Len(xs), Cat(xs, ys)) == ys : Funs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      first.at(rest, ys)

def start.at(+rs: Funs(), +ss: Funs(), +gl: Funs(), +j: Nat) -> {G.Drop(Nat.add(j, Nat.add(Len(rs), Len(ss))), New(rs, ss, gl)) == G.Drop(j, gl) : Funs()}:
  +b = Nat.add(Len(rs), Len(ss))
  +w = New(rs, ss, gl)
  %D.fun.add(j, b, w) : {_ == G.Drop(j, gl) : Funs()}
  Equal.cong(Funs(), Funs(), r => G.Drop(j, r), G.Drop(b, w), gl, Equal.trans(Funs(), G.Drop(b, w), G.Drop(Len(ss), Cat(ss, gl)), gl, D.fun.app(rs, Cat(ss, gl), Len(ss)), first.at(ss, gl)))

# the function at the place j of gl has the name of its place
def role.in(+rs: Funs(), +ss: Funs(), +gl: Funs(), +tl: Funs(), +j: Nat, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +s: Funs(), +n: G.Named(New(rs, ss, gl), Nt.Home.rt{}, 0n), +e: {G.Drop(j, gl) == Con{Nt.Fun{g, m, c}, s} : Funs()}) ->
  S.In(Cat(New(rs, ss, gl), tl), Nt.Fn.rt{Nat.add(j, Nat.add(Len(rs), Len(ss)))}, m):
  +k = Nat.add(j, Nat.add(Len(rs), Len(ss)))
  +w = New(rs, ss, gl)
  G.is.found(Cat(w, tl), Nt.Fn.rt{k}, g, m, c, G.find.at(w, k, tl, Nt.Home.rt{}, Nt.Fun{g, m, c}, s, n, Equal.trans(Funs(), G.Drop(k, w), G.Drop(j, gl), Con{Nt.Fun{g, m, c}, s}, start.at(rs, ss, gl, j), e)))

def none.some(-G: Type, +x: Nat, e: {None{} == Some{x} : Maybe<&2, Nat>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Nat>, Bool, r => Maybe.is_none(&2, Nat, r), Some{x}, None{}, Equal.sym(Maybe<&2, Nat>, None{}, Some{x}, e)))

def first.nats(xs: Nats(), +ys: Nats()) -> {D.Drop(List.length(&2, Nat, xs), Join(xs, ys)) == ys : Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      first.nats(rest, ys)

# Names
# -----

# the functions gs have the numbers from u on
def Numbers(gs: Funs(), +u: Nat) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, _, _}, rest}:
      K.P2({f == Nt.Fn.rt{u} : Nt.Fn}, Numbers(rest, 1n+u))

def numbers.app(xs: Funs(), +ys: Funs(), +u: Nat, a: Numbers(xs, u), b: Numbers(ys, Nat.add(Len(xs), u))) -> Numbers(Cat(xs, ys), u):
  match xs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{+f, +m, +c}, +rest} Tuple{h, a}:
      (h, numbers.app(rest, ys, 1n+u, a, (%G.add.succ(Len(rest), u) : Numbers(ys, _); b)))

def numbers.named(gs: Funs(), +u: Nat, h: Numbers(gs, u)) -> G.Named(gs, Nt.Home.rt{}, u):
  match gs h:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, _, _}, +rest} Tuple{e, r}:
      K.and.i(Nt.Fn.is_eq(f, Nt.Fn.rt{u}), Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), (%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, e) : V.T(Nt.Fn.is_eq(_, Nt.Fn.rt{u})); K.eq.refl(u)), numbers.named(rest, 1n+u, r))

# the functions gs of the home w, from the place u on
def seg.in(gs: Funs(), +more: Funs(), +u: Nat, +w: Funs(), +tl: Funs(), +nw: G.Named(w, Nt.Home.rt{}, 0n), +e: {G.Drop(u, w) == Cat(gs, more) : Funs()}, h: Numbers(gs, u)) -> Gc.Funs.in(gs, Cat(w, tl)):
  match gs e h:
    case Nil{} _ _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} +e Tuple{+ef, h}:
      ((%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, ef) : {Nt.Fun.find(Cat(w, tl), _) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}; G.find.at(w, u, tl, Nt.Home.rt{}, Nt.Fun{f, n, c}, Cat(rest, more), nw, e)),
        seg.in(rest, more, 1n+u, w, tl, nw, G.drop.tail(u, w, Nt.Fun{f, n, c}, Cat(rest, more), e), h))

# the functions gs of gl, after those of xs
def role.seg(+rs: Funs(), +ss: Funs(), +gl: Funs(), +tl: Funs(), +j: Nat, +gs: Funs(), +more: Funs(), +n: G.Named(New(rs, ss, gl), Nt.Home.rt{}, 0n), +e: {G.Drop(j, gl) == Cat(gs, more) : Funs()},
  h: Numbers(gs, Nat.add(j, Nat.add(Len(rs), Len(ss))))) -> Gc.Funs.in(gs, Cat(New(rs, ss, gl), tl)):
  +b = Nat.add(Len(rs), Len(ss))
  +w = New(rs, ss, gl)
  seg.in(gs, more, Nat.add(j, b), w, tl, n, Equal.trans(Funs(), G.Drop(Nat.add(j, b), w), G.Drop(j, gl), Cat(gs, more), start.at(rs, ss, gl, j), e), h)

# the bounds es of the functions from u on
def nth(es: Nats(), +u: Nat, +ds: Nats(), j: Nat, +x: Nat, h: Bs.Depths.at(es, u, ds), +e: {List.get(&2, Nat, es, j) == Some{x} : Maybe<&2, Nat>}) -> {Nt.Fn.depth(Nt.Fn.rt{Nat.add(j, u)}, ds) == x : Nat}:
  match es j h:
    case Nil{} 0n _:
      none.some({Nt.Fn.depth(Nt.Fn.rt{u}, ds) == x : Nat}, x, e)
    case Nil{} 1n+(+p) _:
      none.some({Nt.Fn.depth(Nt.Fn.rt{1n+Nat.add(p, u)}, ds) == x : Nat}, x, e)
    case Con{+y, +rest} 0n Tuple{d, _}:
      Equal.trans(Nat, Nt.Fn.depth(Nt.Fn.rt{u}, ds), y, x, d, Equal.cong(Maybe<&2, Nat>, Nat, r => Maybe.default(&2, Nat, r, 0n), Some{y}, Some{x}, e))
    case Con{_, +rest} 1n+(+p) Tuple{_, h}:
      %Equal.sym(Nat, 1n+Nat.add(p, u), Nat.add(p, 1n+u), G.add.succ(p, u)) : {Nt.Fn.depth(Nt.Fn.rt{_}, ds) == x : Nat}
      nth(rest, 1n+u, ds, p, x, h, e)

# those after xs
def after(xs: Nats(), +ys: Nats(), +u: Nat, +ds: Nats(), h: Bs.Depths.at(Join(xs, ys), u, ds)) -> Bs.Depths.at(ys, Nat.add(List.length(&2, Nat, xs), u), ds):
  match xs h:
    case Nil{} h:
      h
    case Con{_, +rest} Tuple{_, h}:
      %Equal.sym(Nat, 1n+Nat.add(List.length(&2, Nat, rest), u), Nat.add(List.length(&2, Nat, rest), 1n+u), G.add.succ(List.length(&2, Nat, rest), u)) : Bs.Depths.at(ys, _, ds)
      after(rest, ys, 1n+u, ds, h)

# and xs
def before(xs: Nats(), +ys: Nats(), +u: Nat, +ds: Nats(), h: Bs.Depths.at(Join(xs, ys), u, ds)) -> Bs.Depths.at(xs, u, ds):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{d, h}:
      (d, before(rest, ys, 1n+u, ds, h))

# those of the role, in Deep
def bounds.at(+ss: Funs(), +es: Nats(), +small: D.Smalls(es)) -> Bs.Depths.at(es, Nat.add(127n, Len(ss)), Deep(ss, es)):
  +xs = Si.ends(ss)
  +u = Nat.add(127n, Len(ss))
  +e = {(%D.ends.len(ss) : {D.Drop(_, Join(xs, es)) == es : Nats()}; first.nats(xs, es)) : {D.Drop(Len(ss), Join(xs, es)) == es : Nats()}}
  D.depths.at(es, Nil{}, u, Deep(ss, es), (%Equal.sym(Nats(), Join(es, Nil{}), es, K.app.nil(Nat, es)) : {D.Drop(u, Deep(ss, es)) == _ : Nats()}; e), small)

# and those of the functions that start the program
def bounds.start(+ss: Funs(), +es: Nats()) -> Bs.Depths.at(Si.ends(ss), 127n, Deep(ss, es)):
  D.depths.at(Si.ends(ss), es, 127n, Deep(ss, es), {==}, D.ends.small(ss))

# the first function of xs takes m words
def Starts(xs: Funs(), m: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Nt.Fun{_, n, _}, _}:
      Nat.is_eq(n, m)

def role.starts(+rs: Funs(), +ss: Funs(), +gl: Funs(), +tl: Funs(), +j: Nat, +m: Nat, xs: Funs(), +n: G.Named(New(rs, ss, gl), Nt.Home.rt{}, 0n), +e: {G.Drop(j, gl) == xs : Funs()}, h: V.T(Starts(xs, m))) ->
  S.In(Cat(New(rs, ss, gl), tl), Nt.Fn.rt{Nat.add(j, Nat.add(Len(rs), Len(ss)))}, m):
  match xs e h:
    case Nil{} _ h:
      K.ff(S.In(Cat(New(rs, ss, gl), tl), Nt.Fn.rt{Nat.add(j, Nat.add(Len(rs), Len(ss)))}, m), h)
    case Con{Nt.Fun{+g, +k, +c}, +rest} +e h:
      %K.eq.nat(k, m, h) : S.In(Cat(New(rs, ss, gl), tl), Nt.Fn.rt{Nat.add(j, Nat.add(Len(rs), Len(ss)))}, _)
      role.in(rs, ss, gl, tl, j, g, k, c, rest, n, e)

# the function at the place j of gl takes m words
def role.has(+rs: Funs(), +ss: Funs(), +gl: Funs(), +tl: Funs(), +j: Nat, +m: Nat, +n: G.Named(New(rs, ss, gl), Nt.Home.rt{}, 0n), h: V.T(Starts(G.Drop(j, gl), m))) ->
  S.In(Cat(New(rs, ss, gl), tl), Nt.Fn.rt{Nat.add(j, Nat.add(Len(rs), Len(ss)))}, m):
  role.starts(rs, ss, gl, tl, j, m, G.Drop(j, gl), n, {==}, h)

# Homes
# -----

def are.with(+x: Nt.Fun, +xs: Funs(), +ys: Funs(), +fs: Funs(), +ds: Nats(), a: N.Is(x, 14n, fs, ds), h: K.P2(N.Are(xs, Si.ends(xs), fs, ds), N.Are(ys, Si.ends(ys), fs, ds))) ->
  K.P2(N.Are(Con{x, xs}, Si.ends(Con{x, xs}), fs, ds), N.Are(ys, Si.ends(ys), fs, ds)):
  match h:
    case Tuple{b, c}:
      ((a, b), c)

def are.split(xs: Funs(), +ys: Funs(), +fs: Funs(), +ds: Nats(), h: N.Are(Cat(xs, ys), Si.ends(Cat(xs, ys)), fs, ds)) -> K.P2(N.Are(xs, Si.ends(xs), fs, ds), N.Are(ys, Si.ends(ys), fs, ds)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{+x, +rest} Tuple{a, h}:
      are.with(x, rest, ys, fs, ds, a, are.split(rest, ys, fs, ds, h))

def are.join(xs: Funs(), +ys: Funs(), +fs: Funs(), +ds: Nats(), a: N.Are(xs, Si.ends(xs), fs, ds), b: N.Are(ys, Si.ends(ys), fs, ds)) -> N.Are(Cat(xs, ys), Si.ends(Cat(xs, ys)), fs, ds):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, a}:
      (h, are.join(rest, ys, fs, ds, a, b))

# the functions of each home are valid
def Each(ps: Parts(), +fs: Funs(), +ds: Nats()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{_, +gs}, rest}:
      K.P2(N.Are(gs, Si.ends(gs), fs, ds), Each(rest, fs, ds))

def each.with(+gs: Funs(), +rest: Parts(), +fs: Funs(), +ds: Nats(), h: K.P2(N.Are(gs, Si.ends(gs), fs, ds), N.Are(Nt.Parts.funs(rest), Si.ends(Nt.Parts.funs(rest)), fs, ds)),
  f: N.Are(Nt.Parts.funs(rest), Si.ends(Nt.Parts.funs(rest)), fs, ds) -> Each(rest, fs, ds)) -> K.P2(N.Are(gs, Si.ends(gs), fs, ds), Each(rest, fs, ds)):
  match h:
    case Tuple{a, b}:
      (a, f(b))

def each.of(ps: Parts(), +fs: Funs(), +ds: Nats(), h: N.Are(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), fs, ds)) -> Each(ps, fs, ds):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, +gs}, +rest}:
      each.with(gs, rest, fs, ds, are.split(gs, Nt.Parts.funs(rest), fs, ds, h), x => each.of(rest, fs, ds, x))

def each.all(ps: Parts(), +fs: Funs(), +ds: Nats(), h: Each(ps, fs, ds)) -> N.Are(Nt.Parts.funs(ps), Si.ends(Nt.Parts.funs(ps)), fs, ds):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Part{+i, +gs}, +rest} Tuple{a, h}:
      are.join(gs, Nt.Parts.funs(rest), fs, ds, a, each.all(rest, fs, ds, h))

def More.parts(ps: Parts(), qs: Parts()) -> Parts():
  List.append(&2, Nt.Part, ps, qs)

def each.app(ps: Parts(), +qs: Parts(), +fs: Funs(), +ds: Nats(), a: Each(ps, fs, ds), b: Each(qs, fs, ds)) -> Each(More.parts(ps, qs), fs, ds):
  match ps a:
    case Nil{} _:
      b
    case Con{Nt.Part{_, +gs}, +rest} Tuple{h, a}:
      (h, each.app(rest, qs, fs, ds, a, b))

def each.fst(ps: Parts(), +qs: Parts(), +fs: Funs(), +ds: Nats(), h: Each(More.parts(ps, qs), fs, ds)) -> Each(ps, fs, ds):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Part{_, +gs}, +rest} Tuple{a, h}:
      (a, each.fst(rest, qs, fs, ds, h))

def each.snd(ps: Parts(), +qs: Parts(), +fs: Funs(), +ds: Nats(), h: Each(More.parts(ps, qs), fs, ds)) -> Each(qs, fs, ds):
  match ps h:
    case Nil{} h:
      h
    case Con{Nt.Part{_, +gs}, +rest} Tuple{_, h}:
      each.snd(rest, qs, fs, ds, h)

def each.sub(ps: Parts(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +xs: Nats(), +s: S.Sub(fs, gs), h: Each(ps, fs, ds)) -> Each(ps, gs, Join(ds, xs)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Part{_, +as}, +rest} Tuple{a, h}:
      (S.are.sub(as, Si.ends(as), fs, gs, ds, xs, s, a), each.sub(rest, fs, gs, ds, xs, s, h))

def grown.app(ps: Parts(), qs: Parts(), +ks: Parts(), +ls: Parts(), a: G.Grown(ps, qs), b: G.Grown(ks, ls)) -> G.Grown(More.parts(ps, ks), More.parts(qs, ls)):
  match ps qs a:
    case Nil{} Nil{} _:
      b
    case Con{Nt.Part{_, _}, +r} Con{Nt.Part{_, _}, +s} Tuple{h, a}:
      (h, grown.app(r, s, ks, ls, a, b))
    case Nil{} Con{Nt.Part{_, _}, _} a:
      Empty.absurd(G.Grown(More.parts(ps, ks), More.parts(qs, ls)), a)
    case Con{Nt.Part{_, _}, _} Nil{} a:
      Empty.absurd(G.Grown(More.parts(ps, ks), More.parts(qs, ls)), a)

# a home whose functions are the same but for their codes
def ext.same(fs: Funs(), gs: Funs(), +h: Nt.Home, +u: Nat, +e: V.T(are.same(fs, gs))) -> G.Ext(fs, gs, h, u):
  match fs gs e:
    case Nil{} Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{Nt.Fun{+g, +m, +d}, +s} +e:
      +a = Nt.Fn.is_eq(f, g)
      +b = Nat.is_eq(n, m)
      +ab = {K.and.l(a && b, are.same(r, s), e) : V.T(a && b)}
      ((Same.fn.eq(f, g, K.and.l(a, b, ab)), K.eq.nat(n, m, K.and.r(a, b, ab))), ext.same(r, s, h, 1n+u, K.and.r(a && b, are.same(r, s), e)))
    case Nil{} Con{Nt.Fun{+g, +m, +d}, +s} e:
      K.ff(G.Ext(Nil{}, Con{Nt.Fun{g, m, d}, s}, h, u), e)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} e:
      K.ff(G.Ext(Con{Nt.Fun{f, n, c}, r}, Nil{}, h, u), e)

def ext.refl(fs: Funs(), +h: Nt.Home, +u: Nat) -> G.Ext(fs, fs, h, u):
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{_, _, _}, +r}:
      (({==}, {==}), ext.refl(r, h, 1n+u))

def grown.refl(ps: Parts()) -> G.Grown(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +rest}:
      (({==}, ext.refl(fs, h, 0n)), grown.refl(rest))

# The test
# --------

def valid(~memory: Rt.Layout, +rs: Funs(), +sg: Funs(), +hs: Parts(), +xs: Nats(), +ds: Nats(), +n: G.Are(Homes(Cat(rs, sg), hs)), +a: S.In(Whole(Cat(rs, sg), hs), Nt.Fn.rt{Rt.Rt.alloc()}, 1n), +r: S.In(Whole(Cat(rs, sg), hs), Nt.Fn.rt{Rt.Rt.run()}, 2n),
  b: N.Bounds(Cat(rs, sg), xs, ds), are: N.Are(Cat(rs, sg), xs, Whole(Cat(rs, sg), hs), ds), ah: N.Are(Nt.Parts.funs(hs), Si.ends(Nt.Parts.funs(hs)), Whole(Cat(rs, sg), hs), ds)) ->
  {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{rs, sg, hs}), ds) == True{} : Bool}:
  +hd = {Nt.Home.rt{} : Nt.Home}
  +w = Whole(Cat(rs, sg), hs)
  +tl = Nt.Parts.funs(hs)
  A.program.of(~memory, rs, sg, hs, ds, n, a, r, M.valid.app(Cat(rs, sg), tl, w, ds, N.all.valid(Cat(rs, sg), xs, w, ds, b, are),
    N.all.valid(tl, Si.ends(tl), w, ds, homes.ends(hs, ds, G.part.rest(hd, Cat(rs, sg), hs, n), defs.of(hs, G.part.new(hd, Cat(rs, sg), hs, n))), ah)))
