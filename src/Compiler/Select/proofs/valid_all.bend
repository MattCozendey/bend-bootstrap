# selection: the whole program is valid
# =====================================
#
# For any layout y of the memory whose sums have 32 bits.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ./spec.bend as Sp
import ./find.bend as F
import ./valid.bend as V
import ./valid_fun.bend as U
import ./valid_rt.bend as R

# The program's own blocks
# ------------------------

def own.depth.of(+j: Nat) -> {Nt.Fn.depth(Nt.Fn.rt{Nat.add(72n, j)}, V.Depths()) == Nt.Call.limit() : Nat}:
  {==}

# one of these may be in as many calls as the stack holds
def own.depth(f: Nt.Fn, h: V.T(F.Fn.is_own(f))) -> {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(72n, u, h) : {Nt.Fn.depth(Nt.Fn.rt{_}, V.Depths()) == Nt.Call.limit() : Nat}
      own.depth.of(Nat.sub(u, 72n))

# the blocks bs, which are those of h from the number u on
def blocks.valid(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps),
  +n: V.T(Fs.Blocks.are_of(bs, h, u)), +l: V.T(F.Fn.is_own(Nt.Home.fn(h, u))), +ok: V.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(Sl.Blocks.funs(bs), F.Prog.funs(y, st, ps), V.Depths())):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +at = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)
      +is_ok = K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)
      U.all.con(Sl.Block.fun(b), Sl.Blocks.funs(rest), F.Prog.funs(y, st, ps),
        U.block.ok(b, Fs.Room.most(), y, st, ps, named, K.and.l(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), is_ok), K.and.r(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), is_ok),
          (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, u), F.at.name(b, Nt.Home.fn(h, u), at)) : {Nt.Fn.depth(_, V.Depths()) == Nt.Call.limit() : Nat}; own.depth(Nt.Home.fn(h, u), l))),
        blocks.valid(rest, h, 1n+u, y, st, ps, named, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n), F.own.next(h, u, l),
          K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)))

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

def parts.valid(qs: List<&2, Fs.Part>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps),
  +n: V.T(Fs.Parts.are_named(qs)), +ok: V.T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(Nt.Parts.funs(Sp.Parts.native(qs)), F.Prog.funs(y, st, ps), V.Depths())):
  match qs:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      U.all.app(Sl.Blocks.funs(bs), Nt.Parts.funs(Sp.Parts.native(rest)), F.Prog.funs(y, st, ps),
        blocks.valid(bs, h, 0n, y, st, ps, named, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2),
          F.home.own(h, K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
          ok.app.l(bs, Fs.Parts.blocks(rest), all, ok)),
        parts.valid(rest, y, st, ps, named, K.and.r(t2, Fs.Parts.are_named(rest), n), ok.app.r(bs, Fs.Parts.blocks(rest), all, ok)))

# all functions of the program
def all.valid(+y: Rt.Layout, +fits: V.T(R.Layout.fits(y)), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), start: R.Start(st, ps),
  +ok: V.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  V.T(Nt.Fun.all_valid(F.Prog.funs(y, st, ps), F.Prog.funs(y, st, ps), V.Depths())):
  +all = Fs.Prog.blocks(Fs.Prog{st, ps})
  +fs = F.Prog.funs(y, st, ps)
  +n1 = K.p2.fst(F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), F.T(Fs.Parts.are_named(ps)), named)
  +n2 = K.p2.snd(F.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), F.T(Fs.Parts.are_named(ps)), named)
  U.all.app(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(st)), Nt.Parts.funs(Sp.Parts.native(ps)), fs,
    U.all.app(Rt.Runtime.funs.of(y), Sl.Blocks.funs(st), fs, R.funs.valid(Rt.Runtime.funs.of(y), fs, R.rt.ok(y, fits, st, ps, named, start)),
      blocks.valid(st, Nt.Home.rt{}, Fs.Prog.start(), y, st, ps, named, n1, {==}, ok.app.l(st, Fs.Parts.blocks(ps), all, ok))),
    parts.valid(ps, y, st, ps, named, n2, ok.app.r(st, Fs.Parts.blocks(ps), all, ok)))

# Names
# -----

def are.con(d: Nt.Fun, +rest: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, a: V.T(Nt.Fun.is_at(d, Nt.Home.fn(h, u))), b: V.T(Nt.Fun.are_of(rest, h, 1n+u))) -> V.T(Nt.Fun.are_of(Con{d, rest}, h, u)):
  match d:
    case Nt.Fun{+f, _, _}:
      V.both(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), a, b)

def are.of(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +n: V.T(Fs.Blocks.are_of(bs, h, u))) -> V.T(Nt.Fun.are_of(Sl.Blocks.funs(bs), h, u)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      are.con(Sl.Block.fun(b), Sl.Blocks.funs(rest), h, u,
        (%Equal.sym(Bool, Nt.Fun.is_at(Sl.Block.fun(b), Nt.Home.fn(h, u)), Fl.Block.is_at(b, Nt.Home.fn(h, u)), F.block.at(b, Nt.Home.fn(h, u))) : V.T(_);
         K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)),
        are.of(rest, h, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n)))

def has.native(ps: List<&2, Fs.Part>, +h: Nt.Home) -> {Nt.Parts.has(Sp.Parts.native(ps), h) == Fs.Parts.has(ps, h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, _}, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Nt.Home.is_eq(g, h), b), Nt.Parts.has(Sp.Parts.native(rest), h), Fs.Parts.has(rest, h), has.native(rest, h))

# no part of the program is the runtime
def has.rt(ps: List<&2, Fs.Part>, +n: V.T(Fs.Parts.are_named(ps))) -> {Nt.Parts.has(Sp.Parts.native(ps), Nt.Home.rt{}) == False{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t0 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t1 = t0 && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      %Equal.sym(Bool, Nt.Home.is_eq(h, Nt.Home.rt{}), False{}, K.not.t(Nt.Home.is_eq(h, Nt.Home.rt{}),
        K.and.l(t0, Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), K.and.l(t2, Fs.Parts.are_named(rest), n))))) :
        {Bool.or(_, Nt.Parts.has(Sp.Parts.native(rest), Nt.Home.rt{})) == False{} : Bool}
      has.rt(rest, K.and.r(t2, Fs.Parts.are_named(rest), n))

def native.named(ps: List<&2, Fs.Part>, +n: V.T(Fs.Parts.are_named(ps))) -> V.T(Nt.Parts.are_named(Sp.Parts.native(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t0 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t1 = t0 && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      +new = Bool.not(Nt.Parts.has(Sp.Parts.native(rest), h))
      V.both(new && Nt.Fun.are_of(Sl.Blocks.funs(bs), h, 0n), Nt.Parts.are_named(Sp.Parts.native(rest)),
        V.both(new, Nt.Fun.are_of(Sl.Blocks.funs(bs), h, 0n),
          (%Equal.sym(Bool, Nt.Parts.has(Sp.Parts.native(rest), h), Fs.Parts.has(rest, h), has.native(rest, h)) : V.T(Bool.not(_)); K.and.r(t0, Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
          are.of(bs, h, 0n, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2))),
        native.named(rest, K.and.r(t2, Fs.Parts.are_named(rest), n)))

# the functions of the runtime have the numbers from 0 to 71
def rt.names(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, h: V.T(Nt.Fun.are_of(fs, Nt.Home.rt{}, 72n))) -> V.T(Nt.Fun.are_of(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), fs), Nt.Home.rt{}, 0n)):
  h

def all.named(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n1: V.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, 72n)), +n2: V.T(Fs.Parts.are_named(ps))) ->
  V.T(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(st))}, Sp.Parts.native(ps)})):
  +new = Bool.not(Nt.Parts.has(Sp.Parts.native(ps), Nt.Home.rt{}))
  +own = Nt.Fun.are_of(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(st)), Nt.Home.rt{}, 0n)
  V.both(new && own, Nt.Parts.are_named(Sp.Parts.native(ps)),
    V.both(new, own, (%Equal.sym(Bool, Nt.Parts.has(Sp.Parts.native(ps), Nt.Home.rt{}), False{}, has.rt(ps, n2)) : V.T(Bool.not(_)); {==}), rt.names(y, Sl.Blocks.funs(st), are.of(st, Nt.Home.rt{}, 72n, n1))),
    native.named(ps, n2))

# Programs
# --------

# the parts of the test, for any functions rs of a runtime
def program.of(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>,
  a: V.T(Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})),
  b: V.T(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)),
  c: V.T(Nt.Fun.is_in(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), Nt.Fn.rt{Rt.Rt.run()}, 2n)),
  d: V.T(Nt.Fun.all_valid(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)), ds))) ->
  {Nt.Program.is_valid(Ls.Source.program(Ls.Source{rs, ss, ps}), ds) == True{} : Bool}:
  +fs = List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))
  +t1 = Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps})
  +t2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +t3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  V.both(t1 && t2 && t3, Nt.Fun.all_valid(fs, fs, ds), V.both(t1 && t2, t3, V.both(t1, t2, a, b), c), d)
