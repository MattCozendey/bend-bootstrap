# selection: the whole program is valid
# =====================================
#
# For any layout y of the memory whose sums have 32 bits.

import Base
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
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# The program's own blocks
# ------------------------

# the function g of the block b
def made.valid(+w: Nt.Home, +us: List<&2, Fl.Block>, +b: Fl.Block, +g: Nt.Fun, m: Ws.Made(w, us, b, g), +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: K.Yes(Te2.fits.most(b)), +jumps: K.Yes(Fs.Block.jumps(b, Fs.Prog.blocks(Fs.Prog{st, ps}))), +depth: {Nt.Fn.depth(F.Name.of(b), V.Depths()) == Nt.Call.limit() : Nat}) -> K.Yes(U.Fun.is_valid(g, fs)):
  match m:
    case Inl{e}:
      %Equal.sym(Nt.Fun, g, Sl.Block.fun(b), e) : K.Yes(U.Fun.is_valid(_, fs))
      U.block.ok(b, Fs.Room.most(), y, st, ps, fs, fe, named, fits, jumps, depth)
    case Inr{Tuple{Tuple{+fn, Tuple{+a, Tuple{+z, Tuple{_, +q}}}}, e}}:
      +t = {Ws.New{w, fn, a, z} : Ws.New}
      %Equal.sym(Nt.Fun, g, Sl.Fun.fast(b), e) : K.Yes(U.Fun.is_valid(_, fs))
      %Equal.sym(Fl.Block, b, Ws.Start(t), q) : K.Yes(U.Fun.is_valid(Sl.Fun.fast(_), fs))
      Vf.valid(t, Fs.Room.most(), y, st, ps, fs, fe, named, (%q : K.Yes(Fl.Block.fits(_, Fs.Room.most())); fits), (%q : K.Yes(Fs.Block.jumps(_, Fs.Prog.blocks(Fs.Prog{st, ps}))); jumps),
        (%q : {Nt.Fn.depth(F.Name.of(_), V.Depths()) == Nt.Call.limit() : Nat}; depth))

# the functions gs of the blocks bs, which are those of h from the number u on
def each.valid(bs: List<&2, Fl.Block>, gs: List<&2, Nt.Fun>, +w: Nt.Home, +us: List<&2, Fl.Block>, each: Ws.Each(w, us, bs, gs), +h: Nt.Home, +u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: K.Yes(Fs.Blocks.are_of(bs, h, u)), +l: K.Yes(F.Fn.is_own(Nt.Home.fn(h, u))), +ok: K.Yes(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) -> K.Yes(Nt.Fun.all_valid(gs, fs, V.Depths())):
  match bs gs:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd(K.Yes(Nt.Fun.all_valid(gs, fs, V.Depths())), each)
    case Con{+b, +rest} Con{+g, +r}:
      (m, next) = each
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +at = K.and.l(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n)
      +is_ok = K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)
      U.all.con(g, r, fs,
        made.valid(w, us, b, g, m, y, st, ps, fs, fe, named, K.and.l(Te2.fits.most(b), Fs.Block.jumps(b, all), is_ok), K.and.r(Te2.fits.most(b), Fs.Block.jumps(b, all), is_ok),
          (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, u), F.at.name(b, Nt.Home.fn(h, u), at)) : {Nt.Fn.depth(_, V.Depths()) == Nt.Call.limit() : Nat}; {\{Nt.Fn.def: _ => _ => _ => h2 => {==}; \{Nt.Fn.rt: u2 => h2 => (%K.le.sub(127n, u2, h2) : {Nt.Fn.depth(Nt.Fn.rt{_}, V.Depths()) == Nt.Call.limit() : Nat}; {==}); \{}}} : @f2: Nt.Fn -> @h2: K.Yes(F.Fn.is_own(f2)) -> {Nt.Fn.depth(f2, V.Depths()) == Nt.Call.limit() : Nat}}(Nt.Home.fn(h, u), l))),
        each.valid(rest, r, w, us, next, h, 1n+u, y, st, ps, fs, fe, named, K.and.r(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n), F.own.next(h, u, l),
          K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)))

# the blocks bs, which are those of h from the number u on
def blocks.valid(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: K.Yes(Fs.Blocks.are_of(bs, h, u)), +l: K.Yes(F.Fn.is_own(Nt.Home.fn(h, u))), +ok: K.Yes(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  K.Yes(Nt.Fun.all_valid(Sl.Blocks.sel(bs), fs, V.Depths())):
  each.valid(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, Ws.funs.are(bs), h, u, y, st, ps, fs, fe, named, n, l, ok)

def ok.app.l(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: K.Yes(Fs.Blocks.are_ok(Te.append.of2(as, bs), all))) -> K.Yes(Fs.Blocks.are_ok(as, all)):
  match as:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +r = Fs.Blocks.are_ok(Te.append.of2(rest, bs), all)
      K.and.i(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), K.and.l(Fs.Block.is_ok(b, all), r, h), ok.app.l(rest, bs, all, K.and.r(Fs.Block.is_ok(b, all), r, h)))

def ok.app.r(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +h: K.Yes(Fs.Blocks.are_ok(Te.append.of2(as, bs), all))) -> K.Yes(Fs.Blocks.are_ok(bs, all)):
  match as:
    case Nil{}:
      h
    case Con{+b, +rest}:
      ok.app.r(rest, bs, all, K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(Te.append.of2(rest, bs), all), h))

def parts.valid(qs: List<&2, Fs.Part>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +n: K.Yes(Fs.Parts.are_named(qs)), +ok: K.Yes(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  K.Yes(Nt.Fun.all_valid(Raw.funs.sel(qs), fs, V.Depths())):
  match qs:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t3 = Fs.Blocks.are_of(bs, h, 0n)
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Te2.not.rt(h) && Te2.not.of2(rest, h)
      +t2 = t1 && t3
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      U.all.app(Sl.Blocks.sel(bs), Raw.funs.sel(rest), fs,
        blocks.valid(bs, h, 0n, y, st, ps, fs, fe, named, K.and.r(t1, t3, n2),
          F.home.own(h, K.and.l(Te2.not.rt(h), Te2.not.of2(rest, h), K.and.l(t1, t3, n2))),
          ok.app.l(bs, Fs.Parts.blocks(rest), all, ok)),
        parts.valid(rest, y, st, ps, fs, fe, named, K.and.r(t2, Fs.Parts.are_named(rest), n), ok.app.r(bs, Fs.Parts.blocks(rest), all, ok)))

def are.each(bs: List<&2, Fl.Block>, gs: List<&2, Nt.Fun>, +w: Nt.Home, +us: List<&2, Fl.Block>, each: Ws.Each(w, us, bs, gs), +h: Nt.Home, +u: Nat, +n: K.Yes(Fs.Blocks.are_of(bs, h, u))) -> K.Yes(Nt.Fun.are_of(gs, h, u)):
  match bs gs:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd(K.Yes(Nt.Fun.are_of(gs, h, u)), each)
    case Con{+b, +rest} Con{+g, +r}:
      (m, next) = each
      +t1 = Nt.Home.fn(h, u)
      {\{Nt.Fun: f => _ => _ => a2 => K.and.i(Nt.Fn.is_eq(f, t1), Nt.Fun.are_of(r, h, 1n+u), a2, are.each(rest, r, w, us, next, h, 1n+u, K.and.r(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n))); \{}} : @d2: Nt.Fun -> @a2: K.Yes(Nt.Fun.is_at(d2, t1)) -> K.Yes(Nt.Fun.are_of(Con{d2, r}, h, u))}(g, (%Equal.sym(Bool, Nt.Fun.is_at(g, t1), Te.is_at.fn(b, h, u), Fo.made.at(w, us, b, g, t1, m)) : K.Yes(_); K.and.l(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n)))

def are.of(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +n: K.Yes(Fs.Blocks.are_of(bs, h, u))) -> K.Yes(Nt.Fun.are_of(Sl.Blocks.sel(bs), h, u)):
  are.each(bs, Sl.Blocks.sel(bs), Sl.Blocks.home(bs), bs, Ws.funs.are(bs), h, u, n)

def has.native(ps: List<&2, Fs.Part>, +h: Nt.Home) -> {Nt.Parts.has(Raw.Parts.sel(ps), h) == Fs.Parts.has(ps, h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, _}, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Nt.Home.is_eq(g, h), b), Nt.Parts.has(Raw.Parts.sel(rest), h), Fs.Parts.has(rest, h), has.native(rest, h))

# no part of the program is the runtime
def has.rt(ps: List<&2, Fs.Part>, +n: K.Yes(Fs.Parts.are_named(ps))) -> K.No(Nt.Parts.has(Raw.Parts.sel(ps), Nt.Home.rt{})):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t0 = Te2.not.rt(h)
      +t1 = t0 && Te2.not.of2(rest, h)
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      %Equal.sym(Bool, Nt.Home.is_eq(h, Nt.Home.rt{}), False{}, K.not.t(Nt.Home.is_eq(h, Nt.Home.rt{}),
        K.and.l(t0, Te2.not.of2(rest, h), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), K.and.l(t2, Fs.Parts.are_named(rest), n))))) :
        K.No(Bool.or(_, Nt.Parts.has(Raw.Parts.sel(rest), Nt.Home.rt{})))
      has.rt(rest, K.and.r(t2, Fs.Parts.are_named(rest), n))

def native.named(ps: List<&2, Fs.Part>, +n: K.Yes(Fs.Parts.are_named(ps))) -> K.Yes(Nt.Parts.are_named(Raw.Parts.sel(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t3 = Fs.Blocks.are_of(bs, h, 0n)
      +t0 = Te2.not.rt(h)
      +t1 = t0 && Te2.not.of2(rest, h)
      +t2 = t1 && t3
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      +new = Bool.not(Nt.Parts.has(Raw.Parts.sel(rest), h))
      K.and.i(new && Nt.Fun.are_of(Sl.Blocks.sel(bs), h, 0n), Nt.Parts.are_named(Raw.Parts.sel(rest)), K.and.i(new, Nt.Fun.are_of(Sl.Blocks.sel(bs), h, 0n), (%Equal.sym(Bool, Nt.Parts.has(Raw.Parts.sel(rest), h), Fs.Parts.has(rest, h), has.native(rest, h)) : K.Yes(Bool.not(_)); K.and.r(t0, Te2.not.of2(rest, h), K.and.l(t1, t3, n2))), are.of(bs, h, 0n, K.and.r(t1, t3, n2))), native.named(rest, K.and.r(t2, Fs.Parts.are_named(rest), n)))

# Programs
# --------

# the parts of the test, for any functions rs of a runtime
def program.of(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>,
  a: K.Yes(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})),
  b: K.Yes(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)),
  c: K.Yes(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.run()}, 2n)),
  d: K.Yes(Nt.Fun.all_valid(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), ds))) ->
  K.Yes(Nt.Program.is_valid(Rup.Source.program(Rup.Source{rs, ss, ps}), ds)):
  +fs = List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))
  +t1 = Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})
  +t2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +t3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  K.and.i(t1 && t2 && t3, Nt.Fun.all_valid(fs, fs, ds), K.and.i(t1 && t2, t3, K.and.i(t1, t2, a, b), c), d)
