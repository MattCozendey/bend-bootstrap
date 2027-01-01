# The blocks of the start are few
# ===============================
#
# alone_law.bend and lane_funs.bend ask that the blocks of the start have numbers below those of the functions of the way back. The linker says so: it takes no two functions with one name.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/nums.bend as Nu
import ./lane_funs.bend as Lf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_enter_fn.bend as En
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../Link/proofs/valid_names.bend as Vn
import ../../Link/spec.bend as Lk
import ./lanes_program.bend as Pr
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/nums.bend as Nu7

def Fns() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

def May() -> Data:
  Maybe<&2, Nt.Fun>

# the first function of the way back
def First() -> Nt.Fn:
  Nt.Fn.rt{Rl.Back.fn(0n)}

def fresh.none(fs: Fns(), +g: Nt.Fn, h: Vn.Fresh(fs, g)) -> {Nt.Fun.find(fs, g) == None{} : May()}:
  match fs h:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{a, b}:
      %Equal.sym(Bool, Nt.Fn.is_eq(f, g), False{}, Vn.turn(g, f, a)) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(rest, g)) == None{} : May()}
      fresh.none(rest, g, b)

def cross.rest(as: Fns(), +bs: Fns(), +xs: Fns(), h: Vn.Cross(List.append(&2, Nt.Fun, as, bs), xs)) -> Vn.Cross(bs, xs):
  match as h:
    case Nil{} c:
      c
    case Con{Nt.Fun{_, _, _}, rest} Tuple{_, c}:
      cross.rest(rest, bs, xs, c)

def cross.head(+xs: Fns(), h: Vn.Cross(Rl.Funs.back(41n, 0n), xs)) -> Vn.Fresh(xs, First()):
  (a, _) = h
  a

def cross.first(+y: Rt.Layout, +xs: Fns(), h: Vn.Cross(Rl.Runtime.funs(y), xs)) -> Vn.Fresh(xs, First()):
  cross.head(xs, cross.rest(Rl.Funs.of(Rt.Runtime.funs.of(y), y), Rl.Funs.back(41n, 0n), xs, h))

def get.some(bs: Bls(), i: Nat, le: Gc.Le(1n+i, List.length(&2, Fl.Block, bs))) -> Hp.Ex(Fl.Block, b => {List.get(&2, Fl.Block, bs, i) == Some{b} : Maybe<&2, Fl.Block>}):
  match bs i le:
    case Nil{} _ e:
      K.ff(Hp.Ex(Fl.Block, b => {None{} == Some{b} : Maybe<&2, Fl.Block>}), e)
    case Con{+b, _} 0n _:
      (b, {==})
    case Con{_, rest} 1n+p e:
      get.some(rest, p, e)

def no.more(+st: Bls(), +f: Nt.Fn, h: Vn.Fresh(Sl.Blocks.sel(st), f), +b: Fl.Block, +e: {Fl.Block.find(st, f) == Some{b} : Maybe<&2, Fl.Block>}) -> Empty:
  K.ff(Empty, (%fresh.none(Sl.Blocks.sel(st), f, h) : {Maybe.is_some(&2, Nt.Fun, _) == True{} : Bool}; En.home.known(st, f, b, e)))

def over.at(+st: Bls(), +named: Jb.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +h: Vn.Fresh(Sl.Blocks.sel(st), First()), g: Hp.Ex(Fl.Block, b => {List.get(&2, Fl.Block, st, Nat.sub(Rl.Back.fn(0n), Fs.Prog.start())) == Some{b} : Maybe<&2, Fl.Block>})) -> Empty:
  (+b, +e) = g
  no.more(st, First(), h, b, Jb.get.find(st, Nt.Home.rt{}, Fs.Prog.start(), Nat.sub(Rl.Back.fn(0n), Fs.Prog.start()), b, named, e))

def over(+st: Bls(), +named: Jb.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +h: Vn.Fresh(Sl.Blocks.sel(st), First()), +le: Gc.Le(Rl.Back.fn(0n), Nat.add(Nu7.n126(), List.length(&2, Fl.Block, st)))) -> Empty:
  over.at(st, named, h, get.some(st, Nat.sub(Rl.Back.fn(0n), Fs.Prog.start()), L.lin([List.length(&2, Fl.Block, st)], L.C{1n+Nat.sub(Rl.Back.fn(0n), Fs.Prog.start())}, L.V{0n}, [L.F{L.C{Rl.Back.fn(0n)}, L.P{L.C{Nu7.n126()}, L.V{0n}}}], (le, Unit{}), {==})))

def few.if(b: Bool, +st: Bls(), +named: Jb.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +h: Vn.Fresh(Sl.Blocks.sel(st), First()), e: {Nat.is_le(Nat.add(Fs.Prog.start(), List.length(&2, Fl.Block, st)), Rl.Back.fn(0n)) == b : Bool}) -> Lf.Few(st):
  match b e:
    case True{} e1:
      e1
    case False{} e0:
      Empty.absurd(Lf.Few(st), over(st, named, h, Dv.le.less(Nat.add(Nu7.n126(), List.length(&2, Fl.Block, st)), Rl.Back.fn(0n), e0)))

# LEMMA few: the linker takes the source, so no two functions have one name, and the blocks of the start end before the functions of the way back
def few(+y: Rt.Layout, +st: Bls(), +ps: List<&2, Fs.Part>, +named: Jb.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(y, st, ps)))) -> Lf.Few(st):
  +rs = Rl.Runtime.funs(y)
  +ss = Sl.Blocks.sel(st)
  +t = Lk.Funs.bodies(rs, Lk.Funs.bodies(ss, Nil{}))
  +d1 = {(%Vn.parts.funs(Pr.Parts.both(ps), t) : Nu.DistinctKeys(_); d) : Nu.DistinctKeys(Lk.Funs.bodies(Nt.Parts.funs(Pr.Parts.both(ps)), t))}
  few.if(Nat.is_le(Nat.add(Fs.Prog.start(), List.length(&2, Fl.Block, st)), Rl.Back.fn(0n)), st, named, cross.first(y, ss, Vn.cross(rs, ss, Nil{}, Vn.once.rest(Nt.Parts.funs(Pr.Parts.both(ps)), t, d1))), {==})
