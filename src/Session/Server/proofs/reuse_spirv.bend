# The SPIR-V compile server: an untouched group is not optimized again
# ====================================================================
#
# untouched_spirv.bend speaks of a server after some operations. This is the law, for a new server.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/facts_spirv.bend as Fs
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/impl.bend as Lk
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/edits.bend as E
import ../../../Targets/Spirv/spec.bend as Sp
import ../core.bend as Sc
import ../contract.bend as G
import ../spirv.bend as Ss
import ./spirv_words.bend as W
import ./spirv.bend as Sv
import ../../../Targets/Spirv/Link/proofs/homes.bend as Ho
import ../../../Targets/shared/walk.bend as Wk
import ./untouched_spirv.bend as U

def Own(o: Bd.Own) -> Ed.Runtime:
  Ed.Runtime.own(Lk.Box{}, o)

# the server after no operation. Each fact is for any runtime, so that a checker does not build that of the compiler
def Fresh(+rt: Ed.Runtime, +n: Nat) -> W.Server():
  Sc.Server{Wf.run(Nil{}, Op.Seed{n, rt}), 0, Qu.Queue{Nil{}, Nil{}}}

def open.is(+rt: Ed.Runtime, +n: Nat) -> {Fresh(rt, n) == Sc.Server.open(Es.Engine(), Ed.Packet, Es.Engine.open(rt, n)) : W.Server()}:
  {==}

def new.is(+o: Bd.Own, +n: Nat) -> {Fresh(Own(o), n) == Ss.Server.open(Lk.Box{}, o, n) : W.Server()}:
  open.is(Own(o), n)

def live.is(qs: W.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {W.Answers(qs, t, Ss.Server.open(Lk.Box{}, o, n)) == G.Server.replies(~E.Live, t, o, n, qs) : W.List.of()}:
  Sv.replies.is(qs, t, o, n)

# FACT: the replies of a new server
def replies.is(+qs: W.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {W.Answers(qs, t, Fresh(Own(o), n)) == G.Server.replies(~E.Live, t, o, n, qs) : W.List.of()}:
  %live.is(qs, t, o, n) : {W.Answers(qs, t, Fresh(Own(o), n)) == _ : W.List.of()}
  %new.is(o, n) : {W.Answers(qs, t, Fresh(Own(o), n)) == W.Answers(qs, t, _) : W.List.of()}
  {==}

# whether a program that starts at the homes hs has the home h
def Has(+hs: List<&2, Nt.Home>, h: Nt.Home, +kn: Bd.Known, +ds: G.Book()) -> Bool:
  W.Walk.has(Wk.Program.walk(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(st => k => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, st, k)),
    Bd.Defs.of(ds), hs, Bd.Book{Bd.Defs.of(ds), kn}), h)

def mine.is(+h: Nt.Home, +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> {W.Program.has(h, rt, kn, ds) == Has(Ed.Runtime.homes(Ed.Runtime.with(rt, Bd.Start.funs(kn))), h, kn, ds) : Bool}:
  {==}

def law.walk(w: Wk.Walk<Bd.Book, Es.Obj()>, +h: Nt.Home) -> {W.Walk.has(w, h) == E.Walk.has(w, h) : Bool}:
  match w:
    case Wk.Walk{_, _, _, _, _}: {==}

def law.is(+o: Bd.Own, +h: Nt.Home, +kn: Bd.Known, +ds: G.Book()) -> {Has(C.Bodies.homes(C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(Bd.Start.funs(kn), Nil{}))), h, kn, ds) == E.Has(o, h, kn, ds) : Bool}:
  law.walk(Wk.Program.walk(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(st => k => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, st, k)),
    Bd.Defs.of(ds), C.Bodies.homes(C.Funs.bodies(Bd.Own.funs(~Tune.layout(), o), C.Funs.bodies(Bd.Start.funs(kn), Nil{}))), Bd.Book{Bd.Defs.of(ds), kn}), h)

# FACT: the program of the engine has the homes of the law
def has.is(+o: Bd.Own, +h: Nt.Home, +kn: Bd.Known, +ds: G.Book()) -> {W.Program.has(h, Own(o), kn, ds) == E.Has(o, h, kn, ds) : Bool}:
  %law.is(o, h, kn, ds) : {W.Program.has(h, Own(o), kn, ds) == _ : Bool}
  %Ho.start.homes(o, Bd.Start.funs(kn)) : {W.Program.has(h, Own(o), kn, ds) == Has(_, h, kn, ds) : Bool}
  mine.is(h, Own(o), kn, ds)

# so both reports have the same work that is new
def work.same(ms: List<&2, Sc.Made>, +ks: G.Names(), +o: Bd.Own, +kn: Bd.Known, +ds: G.Book()) ->
  {W.Work.is_new(ms, ks, Own(o), kn, ds) == G.Work.is_new(~E.Has, ms, ks, o, kn, ds) : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Sc.Made{+s, +k, _, _, _}, +rest}:
      %has.is(o, Nt.Home.def{s, k}, kn, ds) : {W.Work.is_new(Con{Sc.Made{s, k, 0n, 0n, 0n}, rest}, ks, Own(o), kn, ds) == Bool.and(Bool.not(Bool.and(G.Names.have(ks, k), _)), G.Work.is_new(~E.Has, rest, ks, o, kn, ds)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Bool.and(G.Names.have(ks, k), W.Program.has(Nt.Home.def{s, k}, Own(o), kn, ds))), x),
        W.Work.is_new(rest, ks, Own(o), kn, ds), G.Work.is_new(~E.Has, rest, ks, o, kn, ds), work.same(rest, ks, o, kn, ds))

def Told(+l: G.Bytes(), +o: Bd.Own, +n: Nat, +ks: G.Names(), +b: G.Book()) -> Type:
  Sigma<List<&2, Sc.Made>, ms => Sigma<{l == Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.made{ms}) : G.Bytes()}, _ => {G.Work.is_new(~E.Has, ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b) == True{} : Bool}>>

def told.of(+l: G.Bytes(), +o: Bd.Own, +n: Nat, +ks: G.Names(), +b: G.Book(), h: U.Told(l, Op.Seed{n, Own(o)}, ks, b)) -> Told(l, o, n, ks, b):
  (+ms, (told, new)) = h
  (ms, (told, (%work.same(ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b) : {_ == True{} : Bool}; new)))

# LAW
def Sp.an_untouched_group_is_not_optimized_again():
  +o => +n => +t => +before => +on => +ks => +apart => +edits => keep =>
    +b = G.Requests.book(before, Nil{})
    +qs = G.Requests.again(before, edits)
    +m = Nat.add(List.length(&2, G.Bytes(), qs), t)
    %replies.is(qs, m, o, n) : Told(G.Replies.last(_), o, n, ks, b)
    told.of(G.Replies.last(W.Answers(qs, m, Fresh(Own(o), n))), o, n, ks, b,
      U.told(before, edits, t, Fresh(Own(o), n), Op.Seed{n, Own(o)}, on, ks, apart, keep, (Nil{}, (Nil{}, ({==}, ({==}, {==})))), {==}))
