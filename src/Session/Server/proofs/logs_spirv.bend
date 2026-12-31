# The SPIR-V compile server: the objects of a program
# ===================================================
#
# What logs.bend says of the WASM server, for the SPIR-V one.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/steps.bend as Is
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/facts_spirv.bend as Fs
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../core.bend as Sc
import ../share.bend as Sh
import ../contract.bend as G
import ../spirv.bend as Ss
import ./share.bend as Sh2
import ./spirv_words.bend as W
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/proofs/registry.bend as Rg
import ../../../Incremental/Engine/proofs/prog_one.bend as Po

def got.some(m: Maybe<&2, Es.Obj()>, -G: Type, has: {Maybe.is_some(&2, Es.Obj(), m) == True{} : Bool}, f: @+o: Es.Obj() -> {m == Some{o} : Maybe<&2, Es.Obj()>} -> G) -> G:
  match m:
    case Some{+o}:
      f(o, {==})
    case None{}:
      K.ff(G, has)

def has.table(w: Wk.Walk<Bd.Book, Es.Obj()>, +h: Nt.Home) -> {W.Walk.has(w, h) == Wk.Homes.has(Wk.Seen<Es.Obj()>, h, La.Walk.table(Es.Obj(), Bd.Book, w)) : Bool}:
  match w:
    case Wk.Walk{_, _, _, _, _}:
      {==}

def prog.has(+h: Nt.Home, +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> {W.Program.has(h, rt, kn, ds) == W.Walk.has(W.Prog.walk(rt, kn, ds), h) : Bool}:
  {==}

def prog.walk(+rt: Ed.Runtime, +f: Nat, +ds: G.Book()) -> {W.Prog.walk(rt, Op.Fresh(~Tune.limits(), f, ds), ds) == La.Fresh.walk(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, rt, f, ds) : Wk.Walk<Bd.Book, Es.Obj()>}:
  {==}

def walk.has(+n: Op.Seed<Ed.Runtime>, +f: Nat, +ds: G.Book(), +h: Nt.Home, has: {W.Program.has(h, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), f, ds), ds) == True{} : Bool}) -> {Wk.Homes.has(Wk.Seen<Es.Obj()>, h, La.Walk.table(Es.Obj(), Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds))) == True{} : Bool}:
  %has.table(La.Fresh.walk(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds), h) : {_ == True{} : Bool}
  %prog.walk(Op.Seed.runtime(Ed.Runtime, n), f, ds) : {W.Walk.has(_, h) == True{} : Bool}
  %prog.has(h, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), f, ds), ds) : {_ == True{} : Bool}
  has

def prog.table(-g: Rg.Reg(Es.Obj()), -t: Hm.Homes<Wk.Seen<Es.Obj()>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: G.Book(), p: La.Program(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, g, t, ss, f, ds)) -> La.Table(Es.Obj(), t, g):
  (_, (a, _)) = p
  a

def table.some(+h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Es.Obj()>>, +g: Rg.Reg(Es.Obj()), +has: {Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs) == True{} : Bool}, t: La.Table(Es.Obj(), hs, g)) -> {Maybe.is_some(&2, Es.Obj(), Rg.Get(Es.Obj(), g, h)) == True{} : Bool}:
  Po.table.at(Es.Obj(), h, hs, g, has, t)

def has.object(+n: Op.Seed<Ed.Runtime>, +f: Nat, +ds: G.Book(), +h: Nt.Home, -G: Type, has: {W.Program.has(h, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), f, ds), ds) == True{} : Bool},
  go: @+o: Es.Obj() -> {Rg.Get(Es.Obj(), La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds), h) == Some{o} : Maybe<&2, Es.Obj()>} -> G) -> G:
  +rt = Op.Seed.runtime(Ed.Runtime, n)
  +t = La.Walk.table(Es.Obj(), Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, rt, f, ds))
  got.some(Rg.Get(Es.Obj(), La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds), h), G, table.some(h, t, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds), walk.has(n, f, ds, h, has), prog.table(La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), f, ds), t, Ed.Runtime.homes(La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, rt, f, ds)), f, ds, La.the_fresh_program(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Fs.names.found, rt, f, ds))), go)
