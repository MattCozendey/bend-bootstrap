# The linked program has more functions than those of Select
# ==========================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../Link/proofs/valid_names.bend as Vn
import ../../Link/spec.bend as Lk
import ./lanes_program.bend as Pr
import ./lanes_homes.bend as Lh
import ./alone_more.bend as Mr
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Runtime/program.bend as Rp
import ./alone_turns.bend as Tw

def Fns() -> Data:
  List<&2, Nt.Fun>

def Pts() -> Data:
  List<&2, Fs.Part>

def app(+xs: Fns(), +ys: Fns()) -> Fns():
  List.append(&2, Nt.Fun, xs, ys)

# d is one of gs
def Mem(+d: Nt.Fun, gs: Fns()) -> Data:
  match gs:
    case Nil{}:
      {True{} == False{} : Bool}
    case Con{+e, rest}:
      Gc.Alt({e == d : Nt.Fun}, Mem(d, rest))

def Each(fs: Fns(), +gs: Fns()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Gc.And(Mem(d, gs), Each(rest, gs))

def each.cons(fs: Fns(), +e: Nt.Fun, +gs: Fns(), h: Each(fs, gs)) -> Each(fs, Con{e, gs}):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Tuple{a, b}:
      (Inr{a}, each.cons(rest, e, gs, b))

def each.right(xs: Fns(), +ys: Fns(), +fs: Fns(), h: Each(fs, ys)) -> Each(fs, app(xs, ys)):
  match xs:
    case Nil{}:
      h
    case Con{+d, +rest}:
      each.cons(fs, d, app(rest, ys), each.right(rest, ys, fs, h))

def each.left(xs: Fns(), +ys: Fns()) -> Each(xs, app(xs, ys)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (Inl{{==}}, each.cons(rest, d, app(rest, ys), each.left(rest, ys)))

def mem.left(xs: Fns(), +ys: Fns(), +d: Nt.Fun, h: Mem(d, xs)) -> Mem(d, app(xs, ys)):
  match xs h:
    case Nil{} e:
      K.ft(Mem(d, ys), e)
    case Con{+e, +rest} Inl{a}:
      Inl{a}
    case Con{+e, +rest} Inr{a}:
      Inr{mem.left(rest, ys, d, a)}

def each.grow(fs: Fns(), +xs: Fns(), +ys: Fns(), h: Each(fs, xs)) -> Each(fs, app(xs, ys)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Tuple{a, b}:
      (mem.left(xs, ys, d, a), each.grow(rest, xs, ys, b))

def each.app(as: Fns(), +bs: Fns(), +gs: Fns(), h: Each(as, gs), k: Each(bs, gs)) -> Each(app(as, bs), gs):
  match as h:
    case Nil{} _:
      k
    case Con{+d, +rest} Tuple{a, b}:
      (a, each.app(rest, bs, gs, b, k))

def Name(d: Nt.Fun) -> Nt.Fn:
  match d:
    case Nt.Fun{f, _, _}:
      f

# Found by its name
# -----------------

def other(gs: Fns(), +g: Nt.Fn, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, h: Vn.Fresh(gs, g), m: Mem(Nt.Fun{f, n, c}, gs)) -> {Nt.Fn.is_eq(g, f) == False{} : Bool}:
  match gs h m:
    case Nil{} _ e:
      K.ft({Nt.Fn.is_eq(g, f) == False{} : Bool}, e)
    case Con{Nt.Fun{+k, +l, +b}, +rest} Tuple{a, _} Inl{e}:
      %Equal.cong(Nt.Fun, Nt.Fn, d => Name(d), Nt.Fun{k, l, b}, Nt.Fun{f, n, c}, e) : {Nt.Fn.is_eq(g, _) == False{} : Bool}
      a
    case Con{Nt.Fun{+k, +l, +b}, +rest} Tuple{_, r} Inr{x}:
      other(rest, g, f, n, c, r, x)

def found(gs: Fns(), +f: Nt.Fn, +n: Nat, +c: Nt.Ins, h: Vn.Once(gs), m: Mem(Nt.Fun{f, n, c}, gs)) -> {Nt.Fun.find(gs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}:
  match gs h m:
    case Nil{} _ e:
      K.ft({None{} == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}, e)
    case Con{Nt.Fun{+k, +l, +b}, +rest} Tuple{_, _} Inl{e}:
      %Equal.sym(Nt.Fun, Nt.Fun{k, l, b}, Nt.Fun{f, n, c}, e) : {Nt.Fun.find.if(Nt.Fun.is_at(_, f), _, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}
      %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Sm.fn.refl(f)) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}
      {==}
    case Con{Nt.Fun{+k, +l, +b}, +rest} Tuple{+a, +r} Inr{+x}:
      %Equal.sym(Bool, Nt.Fn.is_eq(k, f), False{}, other(rest, k, f, n, c, a, x)) : {Nt.Fun.find.if(_, Nt.Fun{k, l, b}, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}
      found(rest, f, n, c, r, x)

def more(fs: Fns(), +gs: Fns(), +o: Vn.Once(gs), h: Each(fs, gs)) -> Mr.More(fs, gs):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{a, b}:
      (found(gs, f, n, c, o, a), more(rest, gs, o, b))

# The program
# -----------

def parts(ps: Pts()) -> Each(Nt.Parts.funs(Raw.Parts.sel(ps)), Nt.Parts.funs(Pr.Parts.both(ps))):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +xs = Sl.Blocks.sel(bs)
      +ys = Sl.Blocks.each(Lh.Added(bs))
      +zs = Nt.Parts.funs(Pr.Parts.both(rest))
      each.app(xs, Nt.Parts.funs(Raw.Parts.sel(rest)), app(Lh.Funs.both(bs), zs), each.grow(xs, Lh.Funs.both(bs), zs, each.left(xs, ys)), each.right(Lh.Funs.both(bs), zs, Nt.Parts.funs(Raw.Parts.sel(rest)), parts(rest)))

# all functions of the linked program
def All(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: Pts()) -> Fns():
  app(app(Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)))

def once.of(+xs: Fns(), +ys: Fns(), +d: Nu.DistinctKeys(Lk.Funs.bodies(ys, Lk.Funs.bodies(xs, Nil{})))) -> Vn.Once(app(xs, ys)):
  Vn.once.app(xs, ys, Vn.once(xs, Nil{}, Vn.once.rest(ys, Lk.Funs.bodies(xs, Nil{}), d)), Vn.once(ys, Lk.Funs.bodies(xs, Nil{}), d), Vn.cross(ys, xs, Nil{}, d))

# the linker takes no name twice
def once(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: Pts(), d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(y, st, ps)))) -> Vn.Once(All(y, st, ps)):
  +rs = Rl.Runtime.funs(y)
  +ss = Sl.Blocks.sel(st)
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  +t = Lk.Funs.bodies(rs, Lk.Funs.bodies(ss, Nil{}))
  once.of(app(rs, ss), qs, (%Vn.funs.app(rs, ss, Nil{}) : Nu.DistinctKeys(Lk.Funs.bodies(qs, _)); (%Vn.parts.funs(Pr.Parts.both(ps), t) : Nu.DistinctKeys(_); d)))

# the program with the functions of Select only
def Old(~y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: Pts()) -> Nt.Program:
  Nt.Program{Con{Nt.Part{Nt.Home.rt{}, app(Rl.Runtime.funs(y), Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)}, Rt.Rt.alloc(), Rt.Rt.run(), Nil{}, 0n}

def old.is(~y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: Pts()) -> Tw.Prog.is(Old(~y, st, ps), y, st, ps):
  ({==}, ({==}, {==}))

# LEMMA wider: the linked program has the functions of Select and more
def wider(~y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: Pts(), +d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(y, st, ps)))) -> Mr.Wider(Old(~y, st, ps), Rp.Source.program(~y, Pr.Source(y, st, ps))):
  +as = app(Rl.Runtime.funs(y), Sl.Blocks.sel(st))
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  +old = Nt.Parts.funs(Raw.Parts.sel(ps))
  (more(app(as, old), All(y, st, ps), once(y, st, ps, d), each.app(as, old, app(as, qs), each.left(as, qs), each.right(as, qs, old, parts(ps)))), ({==}, {==}))
