# The source of a program for lanes is valid
# =========================================
#
# Program.is_valid of ../../Link/proofs/valid.bend, for the runtime of a lane, the start, and each home with its new blocks. Select's own proof (../../../../Compiler/Select/proofs/valid_all.bend) speaks of the program without
# new blocks and with the plain runtime. A new block jumps only to old ones, so its function is valid there too, and what is valid there is valid here (../../Link/proofs/valid_up.bend): each old function is
# found here with as many words, since the linker takes no name twice (../../Link/proofs/valid_names.bend).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/valid_fun.bend as U
import ../../../../Compiler/Select/proofs/valid_rt.bend as R
import ../../../../Compiler/Select/proofs/valid_all.bend as A
import ../../Link/spec.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/valid_up.bend as Up
import ../../Link/proofs/valid_names.bend as Vn
import ../group.bend as Gb
import ./hoist_table.bend as Ta
import ./lanes_homes.bend as Lh
import ./lanes_names.bend as On
import ./lanes_program.bend as Pr
import ./lane_named_ok.bend as Ok
import ./lane_named_bridge.bend as Br

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Funs() -> Data:
  List<&2, Nt.Fun>

def D() -> List<&2, Nat>:
  V.Depths()

# Jumps
# -----
#
# As jump.if and code.hoist of ./lane_named_ok.bend, but into the old blocks.

def jump.if(m: Maybe<&2, Gb.Hoist>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +t: Gb.Hoists(), +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +bs: Ok.Bs(), +h: Nt.Home, +w: Ok.Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +e: {Gb.Hoists.get(t, f) == m : Maybe<&2, Gb.Hoist>}, +j: F.T(Fs.Block.takes(Fl.Block.find(Ok.Old(st, ps), f), List.length(&2, Fl.Atom, as)))) -> F.T(Fs.Code.jumps(Gb.Hoist.jump(m, f, as), Ok.Old(st, ps))):
  match m:
    case None{}:
      j
    case Some{+y}:
      Empty.absurd(F.T(Fs.Code.jumps(Gb.Hoist.jump(Some{y}, f, as), Ok.Old(st, ps))), Ok.entry.no(y, f, List.length(&2, Fl.Atom, as), st, ps, bs, h, w, j, Ta.entry(bs, h, Ok.lies.of(bs, h, st, ps, w), f, y, (%Equal.sym(Gb.Hoists(), Gb.Blocks.hoists(bs), t, et) : {Gb.Hoists.get(_, f) == Some{y} : Maybe<&2, Gb.Hoist>}; e))))

def code.hoist(c: Fl.Code, +t: Gb.Hoists(), +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +bs: Ok.Bs(), +h: Nt.Home, +w: Ok.Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +j: F.T(Fs.Code.jumps(c, Ok.Old(st, ps)))) -> F.T(Fs.Code.jumps(Gb.Code.hoist(c, t), Ok.Old(st, ps))):
  match c:
    case Fl.Code.op{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.push{+x0, +x1, +x2}:
      Ok.push.ok(Gb.Hoists.get(t, x0), x0, x1, Gb.Code.hoist(x2, t), Ok.Old(st, ps), code.hoist(x2, t, st, ps, g, bs, h, w, et, j))
    case Fl.Code.open{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.split{+x0, +x1, +x2}:
      code.hoist(x2, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.unpair{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.pair{+x0, +x1, +x2}:
      code.hoist(x2, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.data{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.rfl{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x2, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x2, Ok.Old(st, ps)), Fs.Code.jumps(x3, Ok.Old(st, ps)), j)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x2, Ok.Old(st, ps)), Fs.Code.jumps(x3, Ok.Old(st, ps)), j)))
    case Fl.Code.norm{+x0, +x1}:
      code.hoist(x1, t, st, ps, g, bs, h, w, et, j)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)) && Fs.Code.jumps(Gb.Code.hoist(x4, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x5, t), Ok.Old(st, ps)), K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), Ok.Old(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Ok.Old(st, ps)) && Fs.Code.jumps(x4, Ok.Old(st, ps)), Fs.Code.jumps(x5, Ok.Old(st, ps)), j))), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), K.and.l(Fs.Code.jumps(x3, Ok.Old(st, ps)) && Fs.Code.jumps(x4, Ok.Old(st, ps)), Fs.Code.jumps(x5, Ok.Old(st, ps)), j)))), code.hoist(x5, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Ok.Old(st, ps)) && Fs.Code.jumps(x4, Ok.Old(st, ps)), Fs.Code.jumps(x5, Ok.Old(st, ps)), j)))
    case Fl.Code.more{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x1, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x2, t), Ok.Old(st, ps)), code.hoist(x1, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x1, Ok.Old(st, ps)), Fs.Code.jumps(x2, Ok.Old(st, ps)), j)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x1, Ok.Old(st, ps)), Fs.Code.jumps(x2, Ok.Old(st, ps)), j)))
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x2, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x2, Ok.Old(st, ps)), Fs.Code.jumps(x3, Ok.Old(st, ps)), j)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x2, Ok.Old(st, ps)), Fs.Code.jumps(x3, Ok.Old(st, ps)), j)))
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), Ok.Old(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), j)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), j)))
    case Fl.Code.len{+x0, +x1, +x2}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x1, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x2, t), Ok.Old(st, ps)), code.hoist(x1, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x1, Ok.Old(st, ps)), Fs.Code.jumps(x2, Ok.Old(st, ps)), j)), code.hoist(x2, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x1, Ok.Old(st, ps)), Fs.Code.jumps(x2, Ok.Old(st, ps)), j)))
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x3, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x4, t), Ok.Old(st, ps)), code.hoist(x3, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), j)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x3, Ok.Old(st, ps)), Fs.Code.jumps(x4, Ok.Old(st, ps)), j)))
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.and.i(Fs.Code.jumps(Gb.Code.hoist(x4, t), Ok.Old(st, ps)), Fs.Code.jumps(Gb.Code.hoist(x5, t), Ok.Old(st, ps)), code.hoist(x4, t, st, ps, g, bs, h, w, et, K.and.l(Fs.Code.jumps(x4, Ok.Old(st, ps)), Fs.Code.jumps(x5, Ok.Old(st, ps)), j)), code.hoist(x5, t, st, ps, g, bs, h, w, et, K.and.r(Fs.Code.jumps(x4, Ok.Old(st, ps)), Fs.Code.jumps(x5, Ok.Old(st, ps)), j)))
    case Fl.Code.ret{+x0}:
      {==}
    case Fl.Code.eval{+x0}:
      {==}
    case Fl.Code.app{+x0, +x1, +x2}:
      {==}
    case Fl.Code.apply{+x0, +x1, +x2}:
      {==}
    case Fl.Code.jump{+x0, +x1}:
      jump.if(Gb.Hoists.get(t, x0), x0, x1, t, st, ps, g, bs, h, w, et, {==}, j)
    case Fl.Code.min{+x0, +x1}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def jumps(b: Fl.Block, +t: Gb.Hoists(), +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +bs: Ok.Bs(), +h: Nt.Home, +w: Ok.Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +j: F.T(Fs.Block.is_ok(b, Ok.Old(st, ps)))) -> F.T(Fs.Block.jumps(Gb.Block.hoist(b, t), Ok.Old(st, ps))):
  match b:
    case Fl.Block{+f, +v, +n, +c}:
      +m = Gb.Hoists.get(t, f)
      code.hoist(Gb.Body.hoist(v, m, c), t, st, ps, g, bs, h, w, et, Ok.body.ok(v, m, c, Ok.Old(st, ps), K.and.r(Fl.Block.fits(Fl.Block{f, v, n, c}, Fs.Room.most()), Fs.Code.jumps(c, Ok.Old(st, ps)), j)))

# The functions of the new blocks, in the program without them
# -------------------------------------------------------------

def depth.fn(h: Nt.Home, +u: Nat, r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Nt.Fn.depth(Gb.Fn.early(Nt.Home.fn(h, u)), D()) == Nt.Call.limit() : Nat}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Nt.Fn.depth(Gb.Fn.early(Nt.Home.fn(Nt.Home.rt{}, u)), D()) == Nt.Call.limit() : Nat}, r)

def depth(b: Fl.Block, +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +a: T(Fl.Block.is_at(b, Nt.Home.fn(h, u))), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Nt.Fn.depth(F.Name.of(Gb.Block.hoist(b, t)), D()) == Nt.Call.limit() : Nat}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Same.fn.eq(f, Nt.Home.fn(h, u), a)) : {Nt.Fn.depth(Gb.Fn.early(_), D()) == Nt.Call.limit() : Nat}
      depth.fn(h, u, r)

def one(+b: Fl.Block, +r: Ok.Bs(), +y: Rt.Layout, +st: Ok.Bs(), +ps: Ok.Pts(), +named: F.Named(st, ps), +j: T(Fs.Block.jumps(b, Ok.Old(st, ps))), +d: {Nt.Fn.depth(F.Name.of(b), D()) == Nt.Call.limit() : Nat}, +f: T(Ok.Fit(Con{b, r})),
  k: T(Ok.Fit(r)) -> T(Nt.Fun.all_valid(Sl.Blocks.each(r), F.Prog.funs(y, st, ps), D()))) -> T(Nt.Fun.all_valid(Sl.Blocks.each(Con{b, r}), F.Prog.funs(y, st, ps), D())):
  +p = Fl.Block.fits(b, Fs.Room.most())
  U.all.con(Sl.Block.fun(b), Sl.Blocks.each(r), F.Prog.funs(y, st, ps), U.block.ok(b, Fs.Room.most(), y, st, ps, F.Prog.funs(y, st, ps), {==}, named, K.and.l(p, Ok.Fit(r), f), j, d), k(K.and.r(p, Ok.Fit(r), f)))

def add(e: Gb.Early, +b: Fl.Block, +t: Gb.Hoists(), +r: Ok.Bs(), +y: Rt.Layout, +st: Ok.Bs(), +ps: Ok.Pts(), +named: F.Named(st, ps), +j: T(Fs.Block.jumps(Gb.Block.hoist(b, t), Ok.Old(st, ps))), +d: {Nt.Fn.depth(F.Name.of(Gb.Block.hoist(b, t)), D()) == Nt.Call.limit() : Nat},
  +f: T(Ok.Fit(Gb.Blocks.add(e, b, t, r))), k: T(Ok.Fit(r)) -> T(Nt.Fun.all_valid(Sl.Blocks.each(r), F.Prog.funs(y, st, ps), D()))) -> T(Nt.Fun.all_valid(Sl.Blocks.each(Gb.Blocks.add(e, b, t, r)), F.Prog.funs(y, st, ps), D())):
  match e:
    case Gb.Early.none{}:
      k(f)
    case Gb.Early.frame{}:
      one(Gb.Block.hoist(b, t), r, y, st, ps, named, j, d, f, k)
    case Gb.Early.block{}:
      one(Gb.Block.hoist(b, t), r, y, st, ps, named, j, d, f, k)

def news(cs: Ok.Bs(), +u: Nat, +t: Gb.Hoists(), +y: Rt.Layout, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +bs: Ok.Bs(), +h: Nt.Home, +w: Ok.Lies(bs, h, st, ps), +et: {Gb.Blocks.hoists(bs) == t : Gb.Hoists()}, +o: T(Fs.Blocks.are_of(cs, h, u)), +r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))),
  +j: T(Fs.Blocks.are_ok(cs, Ok.Old(st, ps))), +f: T(Ok.Fit(Gb.Blocks.early(cs, t)))) -> T(Nt.Fun.all_valid(Sl.Blocks.each(Gb.Blocks.early(cs, t)), F.Prog.funs(y, st, ps), D())):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +a = Fs.Block.is_ok(b, Ok.Old(st, ps))
      +c = Fs.Blocks.are_ok(rest, Ok.Old(st, ps))
      +at = Fl.Block.is_at(b, Nt.Home.fn(h, u))
      +more = Fs.Blocks.are_of(rest, h, 1n+u)
      add(Gb.Block.early(b, t), b, t, Gb.Blocks.early(rest, t), y, st, ps, K.p2.fst(F.Named(st, ps), F.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps}))), g), jumps(b, t, st, ps, g, bs, h, w, et, K.and.l(a, c, j)), depth(b, t, h, u, K.and.l(at, more, o), r), f,
        +f2 => news(rest, 1n+u, t, y, st, ps, g, bs, h, w, et, K.and.r(at, more, o), r, K.and.r(a, c, j), f2))

# The homes
# ---------

def parts(qs: Ok.Pts(), +pre: Ok.Bs(), +y: Rt.Layout, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +n: T(Fs.Parts.are_named(qs)), fr: Fo.Free(pre, qs), +eq: {Ok.Old(st, ps) == On.On(pre, Fs.Parts.blocks(qs)) : Ok.Bs()}, +j: T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Ok.Old(st, ps))), f: Ok.Fits(qs)) ->
  T(Nt.Fun.all_valid(Nt.Parts.funs(Pr.Parts.both(qs)), F.Prog.funs(y, st, ps), D())):
  match qs fr f:
    case Nil{} _ _:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, c} Tuple{+f1, f2}:
      +rs = Fs.Parts.blocks(rest)
      +fs = F.Prog.funs(y, st, ps)
      +t = Gb.Blocks.hoists(bs)
      +o = Fo.named.of(h, bs, rest, n)
      +r = Fo.named.rt(h, bs, rest, n)
      +jb = Ok.ok.l(bs, rs, Ok.Old(st, ps), j)
      U.all.app(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), fs,
        U.all.app(Sl.Blocks.sel(bs), Sl.Blocks.each(Gb.Blocks.early(bs, t)), fs, A.blocks.valid(bs, h, 0n, y, st, ps, fs, {==}, K.p2.fst(F.Named(st, ps), F.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps}))), g), o, F.home.own(h, r), jb),
          news(bs, 0n, t, y, st, ps, g, bs, h, (pre, (rs, (eq, (a, o)))), {==}, o, r, jb, f1)),
        parts(rest, On.On(pre, bs), y, st, ps, g, Fo.named.rest(h, bs, rest, n), Fo.free.app(rest, pre, bs, h, o, Fo.named.no(h, bs, rest, n), c),
          Equal.trans(Ok.Bs(), Ok.Old(st, ps), On.On(pre, On.On(bs, rs)), On.On(On.On(pre, bs), rs), eq, Equal.sym(Ok.Bs(), On.On(On.On(pre, bs), rs), On.On(pre, On.On(bs, rs)), K.app.assoc(Fl.Block, pre, bs, rs))), Ok.ok.r(bs, rs, Ok.Old(st, ps), j), f2))

# What is found
# -------------

def cover.app(xs: Funs(), +ys: Funs(), +hs: Funs(), +a: T(Up.Cover(xs, hs)), +b: T(Up.Cover(ys, hs))) -> T(Up.Cover(List.append(&2, Nt.Fun, xs, ys), hs)):
  match xs:
    case Nil{}:
      b
    case Con{Nt.Fun{+f, +n, _}, +rest}:
      K.and.i(Nt.Fun.is_in(hs, f, n), Up.Cover(List.append(&2, Nt.Fun, rest, ys), hs), K.and.l(Nt.Fun.is_in(hs, f, n), Up.Cover(rest, hs), a), cover.app(rest, ys, hs, K.and.r(Nt.Fun.is_in(hs, f, n), Up.Cover(rest, hs), a), b))

def cover.l(xs: Funs(), +ys: Funs(), +hs: Funs(), +a: T(Up.Cover(List.append(&2, Nt.Fun, xs, ys), hs))) -> T(Up.Cover(xs, hs)):
  match xs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +n, _}, +rest}:
      +r = Up.Cover(List.append(&2, Nt.Fun, rest, ys), hs)
      K.and.i(Nt.Fun.is_in(hs, f, n), Up.Cover(rest, hs), K.and.l(Nt.Fun.is_in(hs, f, n), r, a), cover.l(rest, ys, hs, K.and.r(Nt.Fun.is_in(hs, f, n), r, a)))

def cover.r(xs: Funs(), +ys: Funs(), +hs: Funs(), +a: T(Up.Cover(List.append(&2, Nt.Fun, xs, ys), hs))) -> T(Up.Cover(ys, hs)):
  match xs:
    case Nil{}:
      a
    case Con{Nt.Fun{+f, +n, _}, +rest}:
      cover.r(rest, ys, hs, K.and.r(Nt.Fun.is_in(hs, f, n), Up.Cover(List.append(&2, Nt.Fun, rest, ys), hs), a))

def cover.on(fs: Funs(), +gs: Funs(), +hs: Funs(), +a: T(Up.Cover(fs, gs)), +b: T(Up.Cover(gs, hs))) -> T(Up.Cover(fs, hs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +n, _}, +rest}:
      K.and.i(Nt.Fun.is_in(hs, f, n), Up.Cover(rest, hs), Up.cover.in(gs, hs, f, n, b, K.and.l(Nt.Fun.is_in(gs, f, n), Up.Cover(rest, gs), a)), cover.on(rest, gs, hs, K.and.r(Nt.Fun.is_in(gs, f, n), Up.Cover(rest, gs), a), b))

# the old functions of the homes are there
def cover.parts(ps: Ok.Pts(), +hs: Funs(), +a: T(Up.Cover(Nt.Parts.funs(Pr.Parts.both(ps)), hs))) -> T(Up.Cover(Nt.Parts.funs(Raw.Parts.sel(ps)), hs)):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +xs = Sl.Blocks.sel(bs)
      +ys = Sl.Blocks.each(Lh.Added(bs))
      +zs = Nt.Parts.funs(Pr.Parts.both(rest))
      cover.app(xs, Nt.Parts.funs(Raw.Parts.sel(rest)), hs, cover.l(xs, ys, hs, cover.l(Lh.Funs.both(bs), zs, hs, a)), cover.parts(rest, hs, cover.r(Lh.Funs.both(bs), zs, hs, a)))

# The runtime
# -----------
#
# With the depths of Select. Only Rt.turn names a function of the program, the start.

def Y() -> Rt.Layout:
  Tune.layout()

def Lane() -> Funs():
  Rl.Runtime.funs(Y())

def Plain() -> Funs():
  Rt.Runtime.funs.of(Y())

def Before() -> Funs():
  List.take(&2, Nt.Fun, Lane(), Rt.Rt.turn())

def Behind() -> Funs():
  List.drop(&2, Nt.Fun, Lane(), 1n+Rt.Rt.turn())

def lane.split() -> {Lane() == List.append(&2, Nt.Fun, Before(), Con{Rt.Fun.turn(), Behind()}) : Funs()}:
  {==}

def lane.before() -> T(Va.Fun.all_valid(True{}, Before(), Lane(), D())):
  {==}

def lane.behind() -> T(Va.Fun.all_valid(True{}, Behind(), Lane(), D())):
  {==}

def lane.plain() -> T(Up.Cover(Plain(), Lane())):
  {==}

def valid.app(xs: Funs(), +ys: Funs(), +w: Bool, +fs: Funs(), +ds: List<&2, Nat>, +a: T(Va.Fun.all_valid(w, xs, fs, ds)), +b: T(Va.Fun.all_valid(w, ys, fs, ds))) -> T(Va.Fun.all_valid(w, List.append(&2, Nt.Fun, xs, ys), fs, ds)):
  match xs:
    case Nil{}:
      b
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +p = Nat.is_lt(n, Nt.Fun.limit()) && Va.Ins.is_valid(w, c, n, fs, ds, Nt.Fn.depth(f, ds))
      K.and.i(p, Va.Fun.all_valid(w, List.append(&2, Nt.Fun, rest, ys), fs, ds), K.and.l(p, Va.Fun.all_valid(w, rest, fs, ds), a), valid.app(rest, ys, w, fs, ds, K.and.r(p, Va.Fun.all_valid(w, rest, fs, ds), a), b))

# what is valid in the program without new blocks is valid here
def here(+gs: Funs(), +fs: Funs(), +hs: Funs(), +k: T(Up.Cover(fs, hs)), h: T(Nt.Fun.all_valid(gs, fs, D()))) -> T(Va.Fun.all_valid(True{}, gs, hs, D())):
  Up.funs(gs, True{}, fs, hs, D(), k, Va.funs(gs, fs, D(), h))

def lane.valid(+fs: Funs(), +hs: Funs(), +k: T(Up.Cover(fs, hs)), +l: T(Up.Cover(Lane(), hs)), +t: T(U.Fun.is_valid(Rt.Fun.turn(), fs))) -> T(Va.Fun.all_valid(True{}, Lane(), hs, D())):
  %Equal.sym(Funs(), Lane(), List.append(&2, Nt.Fun, Before(), Con{Rt.Fun.turn(), Behind()}), lane.split()) : T(Va.Fun.all_valid(True{}, _, hs, D()))
  valid.app(Before(), Con{Rt.Fun.turn(), Behind()}, True{}, hs, D(), Up.funs(Before(), True{}, Lane(), hs, D(), l, lane.before()),
    valid.app([Rt.Fun.turn()], Behind(), True{}, hs, D(), here([Rt.Fun.turn()], fs, hs, k, U.all.con(Rt.Fun.turn(), Nil{}, fs, t, {==})), Up.funs(Behind(), True{}, Lane(), hs, D(), l, lane.behind())))

# The program
# -----------

def Src(+st: Ok.Bs(), +ps: Ok.Pts()) -> Rp.Source:
  Pr.Source(Y(), st, ps)

def New(+st: Ok.Bs(), +ps: Ok.Pts()) -> Funs():
  List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Lane(), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)))

def Old(+st: Ok.Bs(), +ps: Ok.Pts()) -> Funs():
  F.Prog.funs(Y(), st, ps)

# with any lists of functions, so that the runtime is not unfolded. ls, ss, qs: the functions of the lanes, of the start and of the homes; os, rs: those of the runtime and of the homes in the program without new blocks
def cover.old(+ls: Funs(), +ss: Funs(), +qs: Funs(), +os: Funs(), +rs: Funs(), +hs: Funs(), +c: T(Up.Cover(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ls, ss), qs), hs)), +p: T(Up.Cover(os, ls)), r: T(Up.Cover(qs, hs)) -> T(Up.Cover(rs, hs))) ->
  T(Up.Cover(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, os, ss), rs), hs)):
  +a = cover.l(List.append(&2, Nt.Fun, ls, ss), qs, hs, c)
  cover.app(List.append(&2, Nt.Fun, os, ss), rs, hs, cover.app(os, ss, hs, cover.on(os, ls, hs, p, cover.l(ls, ss, hs, a)), cover.r(ls, ss, hs, a)), r(cover.r(List.append(&2, Nt.Fun, ls, ss), qs, hs, c)))

def cover.lane(+ls: Funs(), +ss: Funs(), +qs: Funs(), +hs: Funs(), +c: T(Up.Cover(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ls, ss), qs), hs))) -> T(Up.Cover(ls, hs)):
  cover.l(ls, ss, hs, cover.l(List.append(&2, Nt.Fun, ls, ss), qs, hs, c))

def whole(+ls: Funs(), +ss: Funs(), +qs: Funs(), +hs: Funs(), +a: T(Va.Fun.all_valid(True{}, ls, hs, D())), +b: T(Va.Fun.all_valid(True{}, ss, hs, D())), +c: T(Va.Fun.all_valid(True{}, qs, hs, D()))) -> T(Va.Fun.all_valid(True{}, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ls, ss), qs), hs, D())):
  valid.app(List.append(&2, Nt.Fun, ls, ss), qs, True{}, hs, D(), valid.app(ls, ss, True{}, hs, D(), a, b), c)

def program(+hs: Funs(), +l: T(Up.Cover(Lane(), hs)), +v: T(Va.Fun.all_valid(True{}, hs, hs, D()))) -> T(Nt.Fun.is_in(hs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n) && Nt.Fun.is_in(hs, Nt.Fn.rt{Rt.Rt.run()}, 2n) && Va.Fun.all_valid(True{}, hs, hs, D())):
  +a = Nt.Fun.is_in(hs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +r = Nt.Fun.is_in(hs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  K.and.i(a && r, Va.Fun.all_valid(True{}, hs, hs, D()), K.and.i(a, r, Up.cover.in(Lane(), hs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, l, {==}), Up.cover.in(Lane(), hs, Nt.Fn.rt{Rt.Rt.run()}, 2n, l, {==})), v)

# LAW: the source of a program that Flow takes is valid, when the linker takes its functions
def valid(+st: Ok.Bs(), +ps: Ok.Pts(), +g: Ok.Good(st, ps), +start: R.Start(st, ps), d: Nu.DistinctKeys(Ls.Source.bodies(Src(st, ps)))) -> T(Va.Program.is_valid(True{}, Rp.Source.program(~Tune.layout(), Src(st, ps)), D())):
  ((+n1, +n2), +j) = g
  +ss = Sl.Blocks.sel(st)
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  +hs = New(st, ps)
  +bs = Fs.Parts.blocks(ps)
  +c = {Vn.all(Src(st, ps), d) : T(Up.Cover(hs, hs))}
  +k = {cover.old(Lane(), ss, qs, Plain(), Nt.Parts.funs(Raw.Parts.sel(ps)), hs, c, lane.plain(), x => cover.parts(ps, hs, x)) : T(Up.Cover(Old(st, ps), hs))}
  +l = cover.lane(Lane(), ss, qs, hs, c)
  program(hs, l, whole(Lane(), ss, qs, hs, lane.valid(Old(st, ps), hs, k, l, R.turn.ok(Y(), st, ps, (n1, n2), start)),
    here(ss, Old(st, ps), hs, k, A.blocks.valid(st, Nt.Home.rt{}, Fs.Prog.start(), Y(), st, ps, Old(st, ps), {==}, (n1, n2), n1, {==}, Ok.ok.l(st, bs, Ok.Old(st, ps), j))),
    here(qs, Old(st, ps), hs, k, parts(ps, Fo.Pre(st), Y(), st, ps, g, n2, Fo.pre.free(ps, st, n1, n2), Equal.sym(Ok.Bs(), On.On(Fo.Pre(st), bs), Ok.Old(st, ps), Fo.pre.eq(st, ps)), Ok.ok.r(st, bs, Ok.Old(st, ps), j), Br.fits(ps)))))
