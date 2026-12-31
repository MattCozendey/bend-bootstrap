# The edit and client laws of SPIR-V, from what is open in the linker
# ===================================================================
#
# S6, S7 and S8 (../Link/proofs/border_laws.bend) are premises here and not laws, since the linker has no proof of them yet. src/main.bend does not
# reach this file. Once the three are proven, each fact here is a law of ../spec.bend without a premise.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/steps.bend as Is
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/host_spirv.bend as He
import ../../../Session/Server/core.bend as Sc
import ../../../Session/Server/contract.bend as G
import ../../../Session/Server/proofs/before_spirv.bend as Be
import ../../../Session/Server/proofs/spirv.bend as Sv
import ../../../Session/Server/proofs/spirv_words.bend as W
import ../Link/relocation.bend as Rl
import ../Link/proofs/border.bend as Bo
import ../Link/proofs/border_laws.bend as Bw
import ../edits.bend as E
import ../spec.bend as Sp
import ./moved.bend as Mo

# incremental equals fresh
def incremental(s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> G.Incremental(~E.After, ~E.Fresh, ~Rl.Same):
  He.incremental(s6, s7, s8)

# incremental is right
def incremental.right(s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> G.Incremental.right(~E.After, ~Sp.Right):
  +o => +n => +xs => +p => +ds => +read => +few => +eq =>
    Mo.right.same(o, n, p, ds, read, few, E.After(o, n, xs), E.Fresh(o, n, ds), He.incremental(s6, s7, s8)(o, n, xs, ds, eq))

def Open(o: Bd.Own, n: Nat) -> W.Server():
  Sc.Server{Es.Engine.open(Bo.Own(o), n), 0, Qu.Queue{Nil{}, Nil{}}}

def asked.is(+o: Bd.Own, +n: Nat, +t: Nat, +before: List<&2, G.Bytes()>, +after: List<&2, G.Bytes()>) ->
  {W.Answers(Be.Asks(before, after), t, Open(o, n)) == G.Client.replies(~E.Live, t, o, n, before, after) : W.List.of()}:
  Sv.replies.is(Be.Asks(before, after), t, o, n)

# the program that a client has. ds: any book with the defs of the book at C
def client(+o: Bd.Own, +n: Nat, +t: Nat, +before: List<&2, G.Bytes()>, +after: List<&2, G.Bytes()>, +ds: G.Book(), +same: Is.Books.same(ds, G.Requests.book(before, Nil{})),
  +once: {G.Requests.have_compile(after) == False{} : Bool}, +done: {G.Replies.are_done(G.Client.replies(~E.Live, t, o, n, before, after)) == True{} : Bool},
  +small: {G.Replies.are_small(G.Client.replies(~E.Live, t, o, n, before, after)) == True{} : Bool}, s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  Rl.Same(o, n, ds, E.Client.module(G.Client.replies(~E.Live, t, o, n, before, after)), E.Fresh(o, n, ds)):
  +rs = G.Client.replies(~E.Live, t, o, n, before, after)
  +as = W.Answers(Be.Asks(before, after), t, Open(o, n))
  +e = {asked.is(o, n, t, before, after) : {as == rs : W.List.of()}}
  %e : Rl.Same(o, n, ds, E.Client.module(_), E.Fresh(o, n, ds))
  Be.before.of(before, t, Be.Asks(before, after), after, Es.Engine.open(Bo.Own(o), n), 0, Qu.Queue{Nil{}, Nil{}}, Nil{}, o, n, Nil{}, ds, same, He.none.host(), Nil{},
    (He.held.open(Bo.Own(o), n, He.none.host()), ({==}, ({==}, (Unit{}, Unit{})))), once, {==},
    (%Equal.sym(W.List.of(), as, rs, e) : {G.Replies.are_done(_) == True{} : Bool}; done), (%Equal.sym(W.List.of(), as, rs, e) : {G.Replies.are_small(_) == True{} : Bool}; small), s6, s7, s8)

# a client has the fresh module
def client.fresh(s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> G.Client.fresh(~E.Live, ~E.Client.module, ~E.Fresh, ~Rl.Same):
  +o => +n => +t => +before => +after => +once => +done => +small =>
    client(o, n, t, before, after, G.Requests.book(before, Nil{}), Ls.same.refl(G.Requests.book(before, Nil{})), once, done, small, s6, s7, s8)

# a client has a right module
def client.right(s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> G.Client.right(~E.Live, ~E.Client.module, ~Sp.Right):
  +o => +n => +t => +before => +after => +p => +ds => +once => +done => +small => +read => +few => +eq =>
    Mo.right.same(o, n, p, ds, read, few, E.Client.module(G.Client.replies(~E.Live, t, o, n, before, after)), E.Fresh(o, n, ds), client(o, n, t, before, after, ds, eq, once, done, small, s6, s7, s8))
