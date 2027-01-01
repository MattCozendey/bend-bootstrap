# The SPIR-V compile server: its steps and replies in short words
# ================================================================
#
# transcript.bend and finish.bend are for any target. These are their uses with the parts of the SPIR-V server.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/tuning.bend as Tune
import ../core.bend as Sc
import ../contract.bend as G
import ../spirv.bend as Ss
import ./transcript.bend as T
import ./spirv.bend as Sv

def Server() -> Data: Sc.Server<Es.Engine(), Ed.Packet>
def Turn() -> Data: Sc.Turn<Es.Engine(), Ed.Packet, Sc.Made>
def Pending() -> Data: Qu.Queue<Ed.Packet>
def List.of() -> Data: List<&2, G.Bytes()>

# Steps
# -----

def Patches.cut(ps: Pending(), room: Nat, r: List<&2, Ed.Packet>) -> Sc.Cut<Ed.Packet>:
  Sc.Patches.cut(~Ed.Packet, ~Ed.Packet.room, ps, room, r)

def Patches.enqueue(ps: Pending(), xs: List<&2, Ed.Packet>) -> Pending():
  Sc.Patches.enqueue(~Ed.Packet, ps, xs)

def Server.load(b: Maybe<List<&2, Bk.Def>>, st: Es.Engine(), rev: U32, ps: Pending()) -> Turn():
  Sc.Server.load(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Es.Engine.load, b, st, rev, ps)

def Server.upsert(b: Maybe<List<&2, Bk.Def>>, st: Es.Engine(), rev: U32, ps: Pending()) -> Turn():
  Sc.Server.upsert(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Es.Engine.edit, b, st, rev, ps)

def Server.cut(k: Sc.Cut<Ed.Packet>, st: Es.Engine(), rev: U32) -> Turn():
  Sc.Server.cut(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Ed.Packet.put, k, st, rev)

def Reply.put(r: Sc.Reply<Sc.Made>) -> G.Bytes():
  Sc.Reply.put(~Sc.Made, ~Sc.Made.put, r)

def Reply.of(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Sc.Reply<Sc.Made>:
  Sc.Reply.of(Sc.Made, lg)

def Made.of(s: Nt.Side, k: List<&2, Word(8n)>, o: Maybe<&2, Wk.Out<Es.Obj()>>) -> Sc.Made:
  Sc.Made.of(~Es.Obj(), ~Sc.Made, ~(s0 => k0 => n => sz => cs => Sc.Made{s0, k0, n, sz, cs}), ~Ss.Obj.count, ~Ed.Bodies.size, s, k, o)

def Homes.made(hs: List<&2, Nt.Home>, +es: Nm.Trie<Co.Entry<Es.Obj()>>, r: List<&2, Sc.Made>) -> List<&2, Sc.Made>:
  Sc.Homes.made(~Es.Obj(), ~Sc.Made, ~(s0 => k0 => n => sz => cs => Sc.Made{s0, k0, n, sz, cs}), ~Ss.Obj.count, ~Ed.Bodies.size, hs, es, r)

# Replies
# -------

def Turn.bytes(t: Turn()) -> G.Bytes():
  T.Turn.bytes(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, t)

def Turn.server(t: Turn(), sv: Server()) -> Server():
  T.Turn.server(Es.Engine(), Ed.Packet, Sc.Made, t, sv)

def Goes.on(t: Turn()) -> Bool:
  T.Goes.on(Es.Engine(), Ed.Packet, Sc.Made, t)

# the server after the requests qs
def Run(qs: List.of(), +sv: Server()) -> Server():
  match qs:
    case Nil{}: sv
    case Con{q, rest}: Run(rest, Turn.server(Ss.Server.step(sv, Sc.Cmd.read(q)), sv))

def Len(qs: List.of()) -> Nat: List.length(&2, G.Bytes(), qs)

def Empties(qs: List.of()) -> List.of(): T.Empties(qs)

def Answers(qs: List.of(), t: Nat, sv: Server()) -> List.of():
  T.Answers(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, qs, t, sv)

def Turn.rest(tn: Turn(), qs: List.of(), m: Nat) -> List.of():
  T.Turn.rest(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, tn, qs, m)

def some(qs: List.of()) -> Bool: T.some(qs)

def answers.step(+q: G.Bytes(), +rest: List.of(), +m: Nat, +sv: Server()) -> {Answers(Con{q, rest}, 1n+m, sv) == Con{Turn.bytes(Ss.Server.step(sv, Sc.Cmd.read(q))), Turn.rest(Ss.Server.step(sv, Sc.Cmd.read(q)), rest, m)} : List.of()}:
  T.answers.step(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, q, rest, m, sv)

def answers.none(+q: G.Bytes(), rest: List.of(), +sv: Server()) -> {Answers(Con{q, rest}, 0n, sv) == Con{Nil{}, Empties(rest)} : List.of()}:
  T.answers.none(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, q, rest, sv)

def rest.on(t: Turn(), +qs: List.of(), +m: Nat, +sv: Server(), on: {Goes.on(t) == True{} : Bool}) -> {Turn.rest(t, qs, m) == Answers(qs, m, Turn.server(t, sv)) : List.of()}:
  T.rest.on(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, t, qs, m, sv, on)

def step.on(sv: Server(), c: Sc.Cmd, no: {G.Cmd.is_halt(c) == False{} : Bool}) -> {Goes.on(Ss.Server.step(sv, c)) == True{} : Bool}:
  Sv.step.on(sv, c, no)

def some.app(xs: List.of(), +qs: List.of(), h: {some(qs) == True{} : Bool}) -> {some(List.append(&2, G.Bytes(), xs, qs)) == True{} : Bool}:
  T.some.app(xs, qs, h)

def read.compile() -> {Sc.Cmd.read(G.Compile()) == Sc.Cmd.compile{} : Sc.Cmd}:
  T.read.compile()

# The program of a book
# ---------------------

# whether the program of the book ds has the home h. rt: the runtime
def Prog.walk(+rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> Wk.Walk<Bd.Book, Es.Obj()>:
  Wk.Program.walk(~Bd.Book, ~Es.Obj(), ~C.Bodies.homes, ~(st => k => Wk.Book.get(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, st, k)),
    Bd.Defs.of(ds), Ed.Runtime.homes(Ed.Runtime.with(rt, Bd.Start.funs(kn))), Bd.Book{Bd.Defs.of(ds), kn})

def Walk.has(w: Wk.Walk<Bd.Book, Es.Obj()>, h: Nt.Home) -> Bool:
  match w:
    case Wk.Walk{_, hs, _, _, _}:
      Wk.Homes.has(Wk.Seen<Es.Obj()>, h, hs)

def Program.has(h: Nt.Home, rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> Bool:
  Walk.has(Prog.walk(rt, kn, ds), h)

def Work.is_new(ms: List<&2, Sc.Made>, +ks: G.Names(), +rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book()) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Sc.Made{+s, +k, _, _, _}, rest}:
      Bool.not(G.Names.have(ks, k) && Program.has(Nt.Home.def{s, k}, rt, kn, ds)) && Work.is_new(rest, ks, rt, kn, ds)
