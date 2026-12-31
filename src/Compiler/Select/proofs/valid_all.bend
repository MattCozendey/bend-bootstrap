# selection: the whole program is valid
# =====================================
#
# For any layout y of the memory whose sums have 32 bits.

import Base
import ./layout.bend as Lm
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Sp
import ./find.bend as F
import ./valid.bend as V
import ./valid_fun.bend as U
import ./valid_rt.bend as R
import ./valid_fast.bend as Vf
import ./walks.bend as Ws
import ./found.bend as Fo
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/nums.bend as Nu

# The program's own blocks
# ------------------------

def own.depth.of(+j: Nat) -> {Nt.Fn.depth(Nt.Fn.rt{Nat.add(Nu.n127(), j)}, V.Depths()) == Nt.Call.limit() : Nat}:
  {==}

# one of these may be in as many calls as the stack holds
def own.depth(f: Nt.Fn, h: V.T(F.Fn.is_own(f))) -> {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(Nu.n127(), u, h) : {Nt.Fn.depth(Nt.Fn.rt{_}, V.Depths()) == Nt.Call.limit() : Nat}
      own.depth.of(Nat.sub(u, Nu.n127()))

# the function g of the block b
def made.valid(+w: Nt.Home, +us: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun, m: Ws.Made(w, us, b, g), +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Block.fits(b, Fs.Room.most())), +jumps: V.T(Fs.Block.jumps(b, Fs.Prog.blocks(Fs.Prog{st, ps}))), +depth: {Nt.Fn.depth(F.Name.of(b), V.Depths()) == Nt.Call.limit() : Nat}) -> V.T(U.Fun.is_valid(g, fs)):
  match m:
    case Inl{e}:
      %Equal.sym(Nt.Fun, g, Sl.Block.fun(b), e) : V.T(U.Fun.is_valid(_, fs))
      U.block.ok(b, Fs.Room.most(), y, st, ps, fs, fe, named, fits, jumps, depth)
    case Inr{Tuple{Tuple{+fn, Tuple{+a, Tuple{+z, Tuple{_, +q}}}}, e}}:
      +t = {Ws.New{w, fn, a, z} : Ws.New}
      %Equal.sym(Nt.Fun, g, Sl.Fun.fast(b), e) : V.T(U.Fun.is_valid(_, fs))
      %Equal.sym(Fl.Block, b, Ws.Start(t), q) : V.T(U.Fun.is_valid(Sl.Fun.fast(_), fs))
      Vf.valid(t, Fs.Room.most(), y, st, ps, fs, fe, named, (%q : V.T(Fl.Block.fits(_, Fs.Room.most())); fits), (%q : V.T(Fs.Block.jumps(_, Fs.Prog.blocks(Fs.Prog{st, ps}))); jumps),
        (%q : {Nt.Fn.depth(F.Name.of(_), V.Depths()) == Nt.Call.limit() : Nat}; depth))

# the functions gs of the blocks bs, which are those of h from the number u on
def each.valid(bs: List<&2, Fl.Block>, gs: List<&2, Nt.Fun>, +w: Nt.Home, +us: List<&2, Fl.Block>, each: Ws.Each(w, us, bs, gs), +h: Nt.Home, +u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: V.T(Fs.Blocks.are_of(bs, h, u)), +l: V.T(F.Fn.is_own(Nt.Home.fn(h, u))), +ok: V.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) -> V.T(Nt.Fun.all_valid(gs, fs, V.Depths())):
  match bs gs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+g, +r}:
      Empty.absurd(V.T(Nt.Fun.all_valid(Con{g, r}, fs, V.Depths())), each)
    case Con{_, _} Nil{}:
      {==}
    case Con{+b, +rest} Con{+g, +r}:
      (m, next) = each
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)
      +is_ok = K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)
      U.all.con(g, r, fs,
        made.valid(w, us, b, g, m, y, st, ps, fs, fe, named, K.and.l(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), is_ok), K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), is_ok),
          (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, u), F.at.name(b, Nt.Home.fn(h, u), at)) : {Nt.Fn.depth(_, V.Depths()) == Nt.Call.limit() : Nat}; own.depth(Nt.Home.fn(h, u), l))),
        each.valid(rest, r, w, us, next, h, 1n+u, y, st, ps, fs, fe, named, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n), F.own.next(h, u, l),
          K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)))

# the blocks bs, which are those of h from the number u on
def blocks.valid(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: V.T(Fs.Blocks.are_of(bs, h, u)), +l: V.T(F.Fn.is_own(Nt.Home.fn(h, u))), +ok: V.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(Sl.Blocks.sel(bs), fs, V.Depths())):
  each.valid(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, Ws.funs.are(bs), h, u, y, st, ps, fs, fe, named, n, l, ok)

def ok.app.l(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), all))) -> V.T(Fs.Blocks.are_ok(as, all)):
  match as:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +r = Fs.Blocks.are_ok(List.append(&2, Fl.Block, rest, bs), all)
      V.both(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), K.and.l(Fs.Block.is_ok(b, all), r, h), ok.app.l(rest, bs, all, K.and.r(Fs.Block.is_ok(b, all), r, h)))

def ok.app.r(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), all))) -> V.T(Fs.Blocks.are_ok(bs, all)):
  match as:
    case Nil{}:
      h
    case Con{+b, +rest}:
      ok.app.r(rest, bs, all, K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(List.append(&2, Fl.Block, rest, bs), all), h))

def parts.valid(qs: List<&2, Fs.Part>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: V.T(Fs.Parts.are_named(qs)), +ok: V.T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(Nt.Parts.funs(Raw.Parts.sel(qs)), fs, V.Depths())):
  match qs:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      U.all.app(Sl.Blocks.sel(bs), Nt.Parts.funs(Raw.Parts.sel(rest)), fs,
        blocks.valid(bs, h, 0n, y, st, ps, fs, fe, named, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2),
          F.home.own(h, K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
          ok.app.l(bs, Fs.Parts.blocks(rest), all, ok)),
        parts.valid(rest, y, st, ps, fs, fe, named, K.and.r(t2, Fs.Parts.are_named(rest), n), ok.app.r(bs, Fs.Parts.blocks(rest), all, ok)))

# with any functions r of the runtime, so that Bend does not unfold them
def whole.valid(+r: List<&2, Nt.Fun>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +a: V.T(Nt.Fun.all_valid(r, fs, V.Depths())),
  +b: V.T(Nt.Fun.all_valid(Sl.Blocks.sel(st), fs, V.Depths())), c: V.T(Nt.Fun.all_valid(Nt.Parts.funs(Raw.Parts.sel(ps)), fs, V.Depths()))) -> V.T(Nt.Fun.all_valid(F.Prog.whole(r, st, ps), fs, V.Depths())):
  U.all.app(List.append(&2, Nt.Fun, r, Sl.Blocks.sel(st)), Nt.Parts.funs(Raw.Parts.sel(ps)), fs, U.all.app(r, Sl.Blocks.sel(st), fs, a, b), c)

# all functions of the program
def all.valid(+y: Rt.Layout, +fits: V.T(Lm.Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), start: R.Start(st, ps),
  +ok: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(F.Prog.funs(y, st, ps), F.Prog.funs(y, st, ps), V.Depths())):
  +all = Fs.Prog.blocks(Fs.Prog{st, ps})
  +fs = F.Prog.funs(y, st, ps)
  +n1 = K.p2.fst(F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), F.T(Fs.Parts.are_named(ps)), named)
  +n2 = K.p2.snd(F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), F.T(Fs.Parts.are_named(ps)), named)
  %Fo.whole.eq(y, st, ps) : V.T(Nt.Fun.all_valid(_, fs, V.Depths()))
  whole.valid(Rt.Runtime.funs.of(y), st, ps, fs, R.funs.valid(Rt.Runtime.funs.of(y), fs, R.rt.ok(y, fits, st, ps, named, start)),
    blocks.valid(st, Nt.Home.rt{}, Fs.Prog.start(), y, st, ps, fs, {==}, named, n1, {==}, ok.app.l(st, Fs.Parts.blocks(ps), all, ok)),
    parts.valid(ps, y, st, ps, fs, {==}, named, n2, ok.app.r(st, Fs.Parts.blocks(ps), all, ok)))

# Names
# -----

def are.con(d: Nt.Fun, +rest: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, a: V.T(Nt.Fun.is_at(d, Nt.Home.fn(h, u))), b: V.T(Nt.Fun.are_of(rest, h, 1n+u))) -> V.T(Nt.Fun.are_of(Con{d, rest}, h, u)):
  match d:
    case Nt.Fun{+f, _, _}:
      V.both(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), a, b)

def are.each(bs: List<&2, Fl.Block>, gs: List<&2, Nt.Fun>, +w: Nt.Home, +us: List<&2, Fl.Block>, each: Ws.Each(w, us, bs, gs), +h: Nt.Home, +u: Nat, +n: V.T(Fs.Blocks.are_of(bs, h, u))) -> V.T(Nt.Fun.are_of(gs, h, u)):
  match bs gs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+g, +r}:
      Empty.absurd(V.T(Nt.Fun.are_of(Con{g, r}, h, u)), each)
    case Con{_, _} Nil{}:
      {==}
    case Con{+b, +rest} Con{+g, +r}:
      (m, next) = each
      are.con(g, r, h, u,
        (%Equal.sym(Bool, Nt.Fun.is_at(g, Nt.Home.fn(h, u)), Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fo.made.at(w, us, b, g, Nt.Home.fn(h, u), m)) : V.T(_);
         K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)),
        are.each(rest, r, w, us, next, h, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)))

def are.of(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +n: V.T(Fs.Blocks.are_of(bs, h, u))) -> V.T(Nt.Fun.are_of(Sl.Blocks.sel(bs), h, u)):
  are.each(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, Ws.funs.are(bs), h, u, n)

def has.native(ps: List<&2, Fs.Part>, +h: Nt.Home) -> {Nt.Parts.has(Raw.Parts.sel(ps), h) == Fs.Parts.has(ps, h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, _}, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Nt.Home.is_eq(g, h), b), Nt.Parts.has(Raw.Parts.sel(rest), h), Fs.Parts.has(rest, h), has.native(rest, h))

# no part of the program is the runtime
def has.rt(ps: List<&2, Fs.Part>, +n: V.T(Fs.Parts.are_named(ps))) -> {Nt.Parts.has(Raw.Parts.sel(ps), Nt.Home.rt{}) == False{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t0 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t1 = t0 && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      %Equal.sym(Bool, Nt.Home.is_eq(h, Nt.Home.rt{}), False{}, K.not.t(Nt.Home.is_eq(h, Nt.Home.rt{}),
        K.and.l(t0, Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), K.and.l(t2, Fs.Parts.are_named(rest), n))))) :
        {Bool.or(_, Nt.Parts.has(Raw.Parts.sel(rest), Nt.Home.rt{})) == False{} : Bool}
      has.rt(rest, K.and.r(t2, Fs.Parts.are_named(rest), n))

def native.named(ps: List<&2, Fs.Part>, +n: V.T(Fs.Parts.are_named(ps))) -> V.T(Nt.Parts.are_named(Raw.Parts.sel(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t0 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t1 = t0 && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      +new = Bool.not(Nt.Parts.has(Raw.Parts.sel(rest), h))
      V.both(new && Nt.Fun.are_of(Sl.Blocks.sel(bs), h, 0n), Nt.Parts.are_named(Raw.Parts.sel(rest)),
        V.both(new, Nt.Fun.are_of(Sl.Blocks.sel(bs), h, 0n),
          (%Equal.sym(Bool, Nt.Parts.has(Raw.Parts.sel(rest), h), Fs.Parts.has(rest, h), has.native(rest, h)) : V.T(Bool.not(_)); K.and.r(t0, Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
          are.of(bs, h, 0n, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
        native.named(rest, K.and.r(t2, Fs.Parts.are_named(rest), n)))

# the functions of the runtime have the numbers that come first
def rt.names(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, h: V.T(Nt.Fun.are_of(fs, Nt.Home.rt{}, Nu.n127()))) -> V.T(Nt.Fun.are_of(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), fs), Nt.Home.rt{}, 0n)):
  h

def all.named(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n1: V.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Nu.n127())), +n2: V.T(Fs.Parts.are_named(ps))) ->
  V.T(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)})):
  +new = Bool.not(Nt.Parts.has(Raw.Parts.sel(ps), Nt.Home.rt{}))
  +own = Nt.Fun.are_of(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st)), Nt.Home.rt{}, 0n)
  V.both(new && own, Nt.Parts.are_named(Raw.Parts.sel(ps)),
    V.both(new, own, (%Equal.sym(Bool, Nt.Parts.has(Raw.Parts.sel(ps), Nt.Home.rt{}), False{}, has.rt(ps, n2)) : V.T(Bool.not(_)); {==}), rt.names(y, Sl.Blocks.sel(st), are.of(st, Nt.Home.rt{}, Nu.n127(), n1))),
    native.named(ps, n2))

# Programs
# --------

# the parts of the test, for any functions rs of a runtime
def program.of(~memory: Rt.Layout, +rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>,
  a: V.T(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})),
  b: V.T(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)),
  c: V.T(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.run()}, 2n)),
  d: V.T(Nt.Fun.all_valid(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), ds))) ->
  {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{rs, ss, ps}), ds) == True{} : Bool}:
  +fs = List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))
  +t1 = Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})
  +t2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +t3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  V.both(t1 && t2 && t3, Nt.Fun.all_valid(fs, fs, ds), V.both(t1 && t2, t3, V.both(t1, t2, a, b), c), d)

# the same, as the functions of a program of Flow
def program.whole(~memory: Rt.Layout, +r: List<&2, Nt.Fun>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ds: List<&2, Nat>,
  a: V.T(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, r, Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)})),
  b: V.T(Nt.Fun.is_in(F.Prog.whole(r, st, ps), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)), c: V.T(Nt.Fun.is_in(F.Prog.whole(r, st, ps), Nt.Fn.rt{Rt.Rt.run()}, 2n)),
  d: V.T(Nt.Fun.all_valid(F.Prog.whole(r, st, ps), F.Prog.whole(r, st, ps), ds))) -> {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{r, Sl.Blocks.sel(st), Raw.Parts.sel(ps)}), ds) == True{} : Bool}:
  program.of(~memory, r, Sl.Blocks.sel(st), Raw.Parts.sel(ps), ds, a, b, c, d)

def whole.all(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, h: V.T(Nt.Fun.all_valid(F.Prog.funs(y, st, ps), F.Prog.funs(y, st, ps), V.Depths()))) ->
  V.T(Nt.Fun.all_valid(F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), V.Depths())):
  %Equal.sym(List<&2, Nt.Fun>, F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.funs(y, st, ps), Fo.whole.eq(y, st, ps)) : V.T(Nt.Fun.all_valid(_, _, V.Depths()))
  h
