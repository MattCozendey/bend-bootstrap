# The functions of an object have the names of its home
# =====================================================
#
# An object is made from the functions of one side of a def, and these are named after it. So
# are those that start a program.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared.bend as Cfg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../../Compiler/Select/proofs/better.bend as Jb
import ../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Select/proofs/valid_all.bend as Va
import ../walk.bend as Wk
import ./turns.bend as Tu

def opt.is(~limits: Cfg.Limits, ~O: Data, ~mk: List<&2, Nt.Fun> -> O, o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> {Wk.Out.obj(O, Wk.Out.of(~limits, ~O, ~mk, o, ks)) == mk(Sl.Home.funs(~limits, Bp.Opt.blocks(o))) : O}:
  match o:
    case Dr.Opt{_, _}:
      {==}

def out.is(~limits: Cfg.Limits, ~O: Data, ~mk: List<&2, Nt.Fun> -> O, kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~mk, kn, s, d)) == mk(Sl.Home.funs(~limits, Bp.Def.blocks(~limits, kn, s, d))) : O}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~limits, Bd.Def.names(d), ifs)
      opt.is(~limits, ~O, ~mk, Bd.Def.opt(~limits, s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r))

# the blocks bs have the names of the home h, and so do the functions made from them
def funs.named(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +h: Nt.Home, +e: {Fs.Blocks.are_of(bs, h, 0n) == True{} : Bool}) -> {Nt.Fun.are_of(Sl.Home.funs(~limits, bs), h, 0n) == True{} : Bool}:
  Va.are.of(Sl.Home.blocks(~limits, bs), h, 0n, Jb.home.of(Sl.Home.joined(~limits, bs), h, 0n, Jn.open.of(~limits, Sl.Blocks.are_open(bs), bs, h, 0n, e)))

def side.named(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +d: Bk.Def, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}) -> {Fs.Blocks.are_of(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Nt.Home.def{s, k}, 0n) == True{} : Bool}:
  (%e : {Fs.Blocks.are_of(W.Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), Nt.Home.def{s, k}, 0n) == True{} : Bool}; W.home.named(~limits, Nt.Home.def{s, k}, n, ds))

# FACT: the object of the side s of the def k is made from functions with its names. kn: what is known
# of the book. It is a variable, so that a checker need not compute it
def object.made(~limits: Cfg.Limits, ~O: Data, ~mk: List<&2, Nt.Fun> -> O, +kn: Bd.Known, +n: Nat, +ds: List<&2, Bk.Def>, ek: {Bd.Known.of(~limits, n, ds) == kn : Bd.Known}, +s: Nt.Side, +k: List<&2, Word(8n)>, +d: Bk.Def, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}) ->
  Tu.Made(~O, ~mk, Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~mk, kn, s, d)), Nt.Home.def{s, k}, 0n):
  (Sl.Home.funs(~limits, Bp.Def.blocks(~limits, kn, s, d)), (out.is(~limits, ~O, ~mk, kn, s, d),
    funs.named(~limits, Bp.Def.blocks(~limits, kn, s, d), Nt.Home.def{s, k}, (%ek : {Fs.Blocks.are_of(Bp.Def.blocks(~limits, _, s, d), Nt.Home.def{s, k}, 0n) == True{} : Bool}; side.named(~limits, n, ds, s, k, d, e)))))

# FACT: and so are the functions that start a program
def start.named(kn: Bd.Known) -> {Nt.Fun.are_of(Bd.Start.funs(kn), Nt.Home.rt{}, Fs.Prog.start()) == True{} : Bool}:
  match kn:
    case Bd.Known{_, +sg, _, _}:
      Va.are.of(W.Start.of(Nm.Trie.get(Nv.Sig, W.Main(), sg), Nm.Trie.empty{}), Nt.Home.rt{}, Fs.Prog.start(), W.start.names(Nm.Trie.get(Nv.Sig, W.Main(), sg), Nm.Trie.empty{}))
