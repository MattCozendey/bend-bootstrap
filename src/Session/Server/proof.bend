# compile server: the proofs of its laws
# ======================================
#
#   proofs/wire.bend     a client reads back the pieces that the server wrote
#   proofs/parts.bend    the patches of a part are read as their pieces, and a cut loses none
#   proofs/client.bend   what one step gives a client
#   proofs/after.bend    the replies of the session, and requests after a compile
#   proofs/sized.bend, proofs/engine.bend    each function that is sent has the size it says
#   proofs/before.bend   any requests, and then a compile
#   proofs/last.bend     a module has a last part
#   proofs/logs.bend     what the engine knows of a side after a compile
#   proofs/asked.bend    the reply to a request for a log
#   proofs/untouched.bend    a group of defs that no request touches

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Object/impl.bend as Ob
import ../../Compiler/Build/impl.bend as Bd
import ../../Incremental/Engine/impl.bend as En
import ../../Incremental/Engine/proof.bend as Law
import ../../Incremental/Engine/proofs/ops.bend as Op
import ../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../Incremental/Engine/proofs/room.bend as Ro
import ./impl.bend as Sv
import ./spec.bend as Sp
import ./proofs/after.bend as A
import ./proofs/before.bend as B
import ./proofs/last.bend as Z
import ./proofs/asked.bend as Q
import ./proofs/untouched.bend as U

# A new server
# ------------
#
# Each fact is for any runtime. So Bend does not evaluate that of the compiler.

def open.is(+rt: Ob.Obj, +n: Nat) -> {Op.run(Nil{}, Op.Seed{n, rt}) == En.Engine.open(rt, n) : En.Engine}:
  {==}

def server.is(+o: Bd.Own, +n: Nat) -> {Sv.Server{En.Engine.open(Bd.Own.runtime(o), n), 0, Nil{}} == Sv.Server.open(o, n) : Sv.Server}:
  {==}

def replies.is(qs: A.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {A.Answers(qs, t, Sv.Server.open(o, n)) == Sp.Server.replies(t, o, n, qs) : A.List.of()}:
  match qs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# FACT: the replies of a new server
def new.is(+qs: A.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {A.Answers(qs, t, Sv.Server{Op.run(Nil{}, Op.Seed{n, Bd.Own.runtime(o)}), 0, Nil{}}) == Sp.Server.replies(t, o, n, qs) : A.List.of()}:
  %replies.is(qs, t, o, n) : {A.Answers(qs, t, Sv.Server{Op.run(Nil{}, Op.Seed{n, Bd.Own.runtime(o)}), 0, Nil{}}) == _ : A.List.of()}
  %server.is(o, n) : {A.Answers(qs, t, Sv.Server{Op.run(Nil{}, Op.Seed{n, Bd.Own.runtime(o)}), 0, Nil{}}) == A.Answers(qs, t, _) : A.List.of()}
  %open.is(Bd.Own.runtime(o), n) : {A.Answers(qs, t, Sv.Server{Op.run(Nil{}, Op.Seed{n, Bd.Own.runtime(o)}), 0, Nil{}}) == A.Answers(qs, t, Sv.Server{_, 0, Nil{}}) : A.List.of()}
  {==}

# FACT: how many requests a server takes after these does not change its replies to them. So the
# m of a_module_has_a_last_part for one t is good for the others too
def serves.same(+t: Nat, +u: Nat, +o: Bd.Own, +n: Nat, +qs: A.List.of()) -> {Sp.Server.serves(t, o, n, qs) == Sp.Server.serves(u, o, n, qs) : A.List.of()}:
  %replies.is(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), t), o, n) : {_ == Sp.Server.serves(u, o, n, qs) : A.List.of()}
  %replies.is(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), u), o, n) : {A.Answers(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), t), Sv.Server.open(o, n)) == _ : A.List.of()}
  Z.more.same(qs, t, u, Sv.Server.open(o, n))

def own.is(+o: Bd.Own) -> {Bd.Own.runtime(o) == Ob.Obj.of(Bd.Own.funs(o)) : Ob.Obj}:
  {==}

def base.of(+o: Bd.Own, +n: Nat) -> B.Base.of(Op.Seed{n, Bd.Own.runtime(o)}, Bd.Own.funs(o)):
  (own.is(o), Ro.room(o))

# Laws
# ----

def Sp.a_client_has_the_fresh_module(o, n, t, before, after, once, done, small):
  +s = {Op.Seed{n, Bd.Own.runtime(o)} : Op.Seed}
  +qs = B.Asks(before, after)
  +a = {new.is(qs, t, o, n) : {A.Answers(qs, t, Sv.Server{Op.run(Nil{}, s), 0, Nil{}}) == Sp.Server.replies(t, o, n, qs) : A.List.of()}}
  %a : {Sp.Client.module(_) == Bd.Book.build(Bd.Own.runtime(o), n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}
  B.before.good(before, t, after, s, Bd.Own.funs(o), Nil{}, Nil{}, Nil{}, 0, Nil{}, Nil{}, base.of(o, n), ({==}, ({==}, Unit{})), once,
    (%Equal.sym(A.List.of(), A.Answers(qs, t, Sv.Server{Op.run(Nil{}, s), 0, Nil{}}), Sp.Server.replies(t, o, n, qs), a) : B.Yes(Sp.Replies.are_done(_)); done),
    (%Equal.sym(A.List.of(), A.Answers(qs, t, Sv.Server{Op.run(Nil{}, s), 0, Nil{}}), Sp.Server.replies(t, o, n, qs), a) : B.Yes(Sp.Replies.are_small(_)); small))

def Sp.a_module_has_a_last_part(o, n, t, before, on):
  +sv = Sv.Server.open(o, n)
  +m = Z.More(Z.Run(before, sv))
  (m, (%replies.is(Sp.Requests.whole(before, m), Nat.add(List.length(&2, Sp.Bytes(), Sp.Requests.whole(before, m)), t), o, n) : {Sp.Replies.are_done(_) == True{} : Bool}; Z.ends(before, t, sv, on)))

def Sp.the_server_tells_the_log(o, n, t, before, on, quiet, only, value, k):
  +s = {Op.Seed{n, Bd.Own.runtime(o)} : Op.Seed}
  +qs = Sp.Requests.log(before, quiet, value, k)
  +m = Nat.add(List.length(&2, Sp.Bytes(), qs), t)
  +b = Sp.Requests.book(before, Nil{})
  +rt = Bd.Own.runtime(o)
  %new.is(qs, m, o, n) : Sp.Tells(Sp.Replies.last(_), rt, Sp.Used(rt, n, b), b, Sp.Side.of(value), k)
  Q.all.told(before, quiet, t, Sv.Server{Op.run(Nil{}, s), 0, Nil{}}, s, Nil{}, value, k, Ro.room(o), (Nil{}, (Nil{}, ({==}, ({==}, {==})))), on, only)

def untouched.of(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book(), q: U.Told(l, Op.Seed{n, Bd.Own.runtime(o)}, ks, b)) ->
  Sigma<List<&2, Sv.Made>, ms => Sigma<{l == Sv.Reply.put(Sv.Reply.made{ms}) : Sp.Bytes()}, told => {Sp.Work.is_new(ms, ks, Bd.Own.runtime(o), Bd.Known.of(n, b), b) == True{} : Bool}>>:
  (ms, x) = q
  (told, new) = x
  (ms, (told, new))

def Sp.an_untouched_group_is_not_optimized_again(o, n, t, before, on, ks, apart, edits, keep):
  +s = {Op.Seed{n, Bd.Own.runtime(o)} : Op.Seed}
  +qs = Sp.Requests.again(before, edits)
  +m = Nat.add(List.length(&2, Sp.Bytes(), qs), t)
  +b = Sp.Requests.book(before, Nil{})
  untouched.of(Sp.Replies.last(Sp.Server.serves(t, o, n, qs)), o, n, ks, b,
    (%new.is(qs, m, o, n) : U.Told(Sp.Replies.last(_), s, ks, b);
     U.told(before, edits, t, Sv.Server{Op.run(Nil{}, s), 0, Nil{}}, s, Ro.room(o), on, ks, apart, keep, (Nil{}, (Nil{}, ({==}, ({==}, {==})))), {==})))
