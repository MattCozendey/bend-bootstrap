# A program with a new block has not the names that validity asks for
# ==================================================================
#
# A CASE, for each program whose first home has a new block. Nt.Parts.are_named, which Program.is_valid of ../../Link/proofs/valid.bend asks for, wants each function to have the number of its place in the home.
# But ../group.bend gives the new block of the function v the number 2^20 + v, and it stands right behind the old ones. So the premise of ProgEnv is false for such a program.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../Link/proofs/valid.bend as Va
import ../group.bend as Bg
import ./lanes_homes.bend as Lh
import ./lanes_program.bend as Pr

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def right(a: Bool, -b: Bool, h: F(b)) -> F(Bool.and(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def left(-a: Bool, +b: Bool, h: F(a)) -> F(Bool.and(a, b)):
  %Equal.sym(Bool, a, False{}, h) : F(Bool.and(_, b))
  {==}

# a number from big on is no number below big
def apart(a: Nat, big: Nat, +v: Nat, h: {Nat.is_lt(a, big) == True{} : Bool}) -> F(Nat.is_eq(Nat.add(big, v), a)):
  match a big h:
    case 0n 0n h0:
      K.ff(F(Nat.is_eq(Nat.add(0n, v), 0n)), h0)
    case 0n 1n+_ _:
      {==}
    case 1n+a0 0n h0:
      K.ff(F(Nat.is_eq(Nat.add(0n, v), 1n+a0)), h0)
    case 1n+a0 1n+b0 h0:
      apart(a0, b0, v, h0)

def first(d: Nt.Fun, +rest: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, e: F(Nt.Fn.is_eq(Lh.Fun.name(d), Nt.Home.fn(h, u)))) -> F(Nt.Fun.are_of(Con{d, rest}, h, u)):
  match d:
    case Nt.Fun{+f, _, _}:
      left(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), Nt.Fun.are_of(rest, h, 1n+u), e)

# how many places are left until big, from the place u on
def Free(as: List<&2, Nt.Fun>, +u: Nat, +big: Nat) -> Bool:
  match as:
    case Nil{}:
      Nat.is_lt(u, big)
    case Con{_, rest}:
      Free(rest, 1n+u, big)

# LEMMA: behind functions as of a home, below the number big, a function with a number from big on is at a wrong place
def behind(as: List<&2, Nt.Fun>, +d: Nt.Fun, +rest: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +big: Nat, +v: Nat, +e: {Lh.Fun.name(d) == Nt.Fn.def{s, k, Nat.add(big, v)} : Nt.Fn}, +l: {Free(as, u, big) == True{} : Bool}) ->
  F(Nt.Fun.are_of(List.append(&2, Nt.Fun, as, Con{d, rest}), Nt.Home.def{s, k}, u)):
  match as:
    case Nil{}:
      first(d, rest, Nt.Home.def{s, k}, u, (%Equal.sym(Nt.Fn, Lh.Fun.name(d), Nt.Fn.def{s, k, Nat.add(big, v)}, e) : F(Nt.Fn.is_eq(_, Nt.Fn.def{s, k, u}));
        right(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(Nat.add(big, v), u), apart(u, big, v, l))))
    case Con{Nt.Fun{+f, _, _}, +r}:
      right(Nt.Fn.is_eq(f, Nt.Home.fn(Nt.Home.def{s, k}, u)), Nt.Fun.are_of(List.append(&2, Nt.Fun, r, Con{d, rest}), Nt.Home.def{s, k}, 1n+u), behind(r, d, rest, s, k, 1n+u, big, v, e, l))

# where the numbers of the new blocks begin (Fn.early of ../group.bend)
def Big() -> Nat:
  U32.to_nat(1048576)

# the blocks cs of a home have a new block, that of the function v
def New(+cs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Nat) -> Data:
  Sigma<&2, &2, Fl.Block, b => Sigma<&2, &2, List<&2, Fl.Block>, r => K.P2({Lh.Added(cs) == Con{b, r} : List<&2, Fl.Block>}, {Jb.Name.of(b) == Bg.Fn.early(Nt.Fn.def{s, k, v}) : Nt.Fn})>>

def home(+cs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Nat, +l: {Free(Sl.Blocks.sel(cs), 0n, Big()) == True{} : Bool}, n: New(cs, s, k, v)) -> F(Nt.Fun.are_of(Lh.Funs.both(cs), Nt.Home.def{s, k}, 0n)):
  (+b, (+r, (+a, +e))) = n
  %Equal.sym(List<&2, Fl.Block>, Lh.Added(cs), Con{b, r}, a) : F(Nt.Fun.are_of(List.append(&2, Nt.Fun, Sl.Blocks.sel(cs), Sl.Blocks.each(_)), Nt.Home.def{s, k}, 0n))
  behind(Sl.Blocks.sel(cs), Sl.Block.fun(b), Sl.Blocks.each(r), s, k, 0n, Big(), v, Equal.trans(Nt.Fn, Lh.Fun.name(Sl.Block.fun(b)), Jb.Name.of(b), Bg.Fn.early(Nt.Fn.def{s, k, v}), Lh.block.name(b), e), l)

# FACT: the source of a program whose first home has a new block, and fewer than 2^20 blocks, is not valid, whatever the limits ds are
def refused(+y: Rt.Layout, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +cs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>, +v: Nat, +ds: List<&2, Nat>, +l: {Free(Sl.Blocks.sel(cs), 0n, Big()) == True{} : Bool}, n: New(cs, s, k, v)) ->
  F(Va.Program.is_valid(Rp.Source.program(~Tune.layout(), Pr.Source(y, st, Con{Fs.Part{Nt.Home.def{s, k}, cs}, ps})), ds)):
  +qs = Pr.Parts.both(ps)
  +rt = List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st))
  +all = {Con{Nt.Part{Nt.Home.rt{}, rt}, Con{Nt.Part{Nt.Home.def{s, k}, Lh.Funs.both(cs)}, qs}} : List<&2, Nt.Part>}
  +fs = Nt.Parts.funs(all)
  +a = Bool.not(Nt.Parts.has(qs, Nt.Home.def{s, k}))
  +o = Nt.Fun.are_of(Lh.Funs.both(cs), Nt.Home.def{s, k}, 0n)
  +i1 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +i2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  left(Nt.Parts.are_named(all) && i1 && i2, Va.Fun.all_valid(fs, fs, ds), left(Nt.Parts.are_named(all) && i1, i2, left(Nt.Parts.are_named(all), i1,
    right(Bool.not(Nt.Parts.has(Con{Nt.Part{Nt.Home.def{s, k}, Lh.Funs.both(cs)}, qs}, Nt.Home.rt{})) && Nt.Fun.are_of(rt, Nt.Home.rt{}, 0n), a && o && Nt.Parts.are_named(qs),
      left(a && o, Nt.Parts.are_named(qs), right(a, o, home(cs, s, k, v, l, n)))))))
