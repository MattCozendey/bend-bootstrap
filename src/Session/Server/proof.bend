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
import ../../Shared/queue.bend as Qu
import ../../Shared/wire.bend as Wi
import ../../Targets/Wasm/tuning.bend as Tune
import ../../Book/impl.bend as Bk
import ../../Compiler/Native/impl.bend as Nt
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Compiler/Build/impl.bend as Bd
import ../../Incremental/Engine/impl.bend as En
import ../../Incremental/Engine/proof.bend as Law
import ../../Incremental/Engine/proofs/ops.bend as Op
import ../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../Incremental/Engine/proofs/room.bend as Ro
import ./impl.bend as Sv
import ./core.bend as Sc
import ../../Targets/Wasm/Link/impl.bend as Lk
import ./spec.bend as Sp
import ./contract.bend as G
import ../../Targets/Wasm/spec.bend as Wa
import ./proofs/after.bend as A
import ./proofs/before.bend as B
import ./proofs/last.bend as Z
import ./proofs/asked.bend as Q
import ./proofs/untouched.bend as U
import ../../Targets/Wasm/Build/impl.bend as Bui

# A new server
# ------------
#
# Each fact is for any runtime. So Bend does not evaluate that of the compiler.

def open.is(+rt: Ob.Obj, +n: Nat) -> {Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}) == En.Engine.open(rt, n) : En.Engine}:
  {==}

def server.is(+o: Bd.Own, +n: Nat) -> {Sc.Server{En.Engine.open(Bui.Own.runtime(o), n), 0, Qu.Queue{Nil{}, Nil{}}} == Sv.Server.open(o, n) : Sc.Server<En.Engine, Lk.Patch>}:
  {==}

def replies.is(qs: A.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {A.Answers(qs, t, Sv.Server.open(o, n)) == Sp.Server.replies(t, o, n, qs) : A.List.of()}:
  match qs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# FACT: the replies of a new server
def new.is(+qs: A.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) -> {A.Answers(qs, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == Sp.Server.replies(t, o, n, qs) : A.List.of()}:
  %replies.is(qs, t, o, n) : {A.Answers(qs, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == _ : A.List.of()}
  %server.is(o, n) : {A.Answers(qs, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == A.Answers(qs, t, _) : A.List.of()}
  %open.is(Bui.Own.runtime(o), n) : {A.Answers(qs, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == A.Answers(qs, t, Sc.Server{_, 0, Qu.Queue{Nil{}, Nil{}}}) : A.List.of()}
  {==}

# FACT: how many requests a server takes after these does not change its replies to them. So the
# m of a_module_has_a_last_part for one t is good for the others too
def serves.same(+t: Nat, +u: Nat, +o: Bd.Own, +n: Nat, +qs: A.List.of()) -> {Sp.Server.serves(t, o, n, qs) == Sp.Server.serves(u, o, n, qs) : A.List.of()}:
  %replies.is(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), t), o, n) : {_ == Sp.Server.serves(u, o, n, qs) : A.List.of()}
  %replies.is(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), u), o, n) : {A.Answers(qs, Nat.add(List.length(&2, Sp.Bytes(), qs), t), Sv.Server.open(o, n)) == _ : A.List.of()}
  Z.more.same(qs, t, u, Sv.Server.open(o, n))

def own.is(+o: Bd.Own) -> {Bui.Own.runtime(o) == Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)) : Ob.Obj}:
  {==}

def base.of(+o: Bd.Own, +n: Nat) -> B.Base.of(Op.Seed{n, Bui.Own.runtime(o)}, Bd.Own.funs(~Tune.layout(), o)):
  (own.is(o), Ro.room(o))

# The module of a new server
# --------------------------
#
# Each of these facts changes one word of the statement. So the kernel compares equal texts.
# With two words for one thing it would evaluate both sides, and one of them is a compile.

def module.is(+rs: A.List.of()) -> {B.Module(rs, Nil{}) == Sp.Client.module(rs) : Sp.Bytes()}:
  {==}

def seed.runtime(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}) == rt : Ob.Obj}:
  {==}

def seed.fuel(+n: Nat, +rt: Ob.Obj) -> {Op.Seed.fuel(Ob.Obj, Op.Seed{n, rt}) == n : Nat}:
  {==}

def no.book() -> {Op.book(Ob.Obj, Lk.Linked, Nil{}) == Nil{} : Sp.Book()}:
  {==}

def asks.is(+before: A.List.of(), +after: A.List.of()) -> {B.Asks(before, after) == List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after}) : A.List.of()}:
  {==}

def yes.of(+b: Bool, h: {b == True{} : Bool}) -> B.Yes(b):
  h

# FACT: before.good for a server with any seed
def good.any(+before: A.List.of(), +after: A.List.of(), +t: Nat, +s: Op.Seed<Ob.Obj>, +fs: List<&2, Nt.Fun>, +b: B.Base.of(s, fs), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +done: B.Yes(Sp.Replies.are_done(A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}}))),
  +small: B.Yes(Sp.Replies.are_small(A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}})))) ->
  {B.Module(A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}}), Nil{}) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, s), Op.Seed.fuel(Ob.Obj, s), Sp.Requests.book(before, Op.book(Ob.Obj, Lk.Linked, Nil{}))) : Sp.Bytes()}:
  B.before.good(before, t, after, s, fs, Nil{}, Nil{}, Nil{}, 0, Qu.Queue{Nil{}, Nil{}}, Nil{}, b, ({==}, ({==}, Unit{})), once, done, small)

# FACT: its statement in the words of the law
def good.words(+rs: A.List.of(), +n: Nat, +rt: Ob.Obj, +before: A.List.of(),
  h: {B.Module(rs, Nil{}) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}), Op.Seed.fuel(Ob.Obj, Op.Seed{n, rt}), Sp.Requests.book(before, Op.book(Ob.Obj, Lk.Linked, Nil{}))) : Sp.Bytes()}) ->
  {Sp.Client.module(rs) == Bui.Book.build(rt, n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}:
  %module.is(rs) : {_ == Bui.Book.build(rt, n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}
  %seed.runtime(n, rt) : {B.Module(rs, Nil{}) == Bui.Book.build(_, n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}
  %seed.fuel(n, rt) : {B.Module(rs, Nil{}) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}), _, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}
  %no.book() : {B.Module(rs, Nil{}) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, Op.Seed{n, rt}), Op.Seed.fuel(Ob.Obj, Op.Seed{n, rt}), Sp.Requests.book(before, _)) : Sp.Bytes()}
  h

# FACT: rs are the replies of a new server to these requests
def asked.is(+before: A.List.of(), +after: A.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) ->
  {A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == Sp.Server.replies(t, o, n, List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after})) : A.List.of()}:
  %asks.is(before, after) : {A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, Bui.Own.runtime(o)}), 0, Qu.Queue{Nil{}, Nil{}}}) == Sp.Server.replies(t, o, n, _) : A.List.of()}
  new.is(B.Asks(before, after), t, o, n)

def good.new(+before: A.List.of(), +after: A.List.of(), +t: Nat, +n: Nat, +rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +b: B.Base.of(Op.Seed{n, rt}, fs), +rs: A.List.of(),
  +a: {A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), 0, Qu.Queue{Nil{}, Nil{}}}) == rs : A.List.of()},
  +once: {Sp.Requests.have_compile(after) == False{} : Bool}, +done: {Sp.Replies.are_done(rs) == True{} : Bool}, +small: {Sp.Replies.are_small(rs) == True{} : Bool}) ->
  {Sp.Client.module(rs) == Bui.Book.build(rt, n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}:
  %a : {Sp.Client.module(_) == Bui.Book.build(rt, n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}
  good.words(A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), 0, Qu.Queue{Nil{}, Nil{}}}), n, rt, before, good.any(before, after, t, Op.Seed{n, rt}, fs, b, once, (%Equal.sym(A.List.of(), A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), 0, Qu.Queue{Nil{}, Nil{}}}), rs, a) : B.Yes(Sp.Replies.are_done(_)); yes.of(Sp.Replies.are_done(rs), done)), (%Equal.sym(A.List.of(), A.Answers(B.Asks(before, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, Op.Seed{n, rt}), 0, Qu.Queue{Nil{}, Nil{}}}), rs, a) : B.Yes(Sp.Replies.are_small(_)); yes.of(Sp.Replies.are_small(rs), small))))

# The words of WASM and the shared words
# --------------------------------------
#
# The shared statements name the operations of WASM (Targets/Wasm/spec.bend), and the laws of WASM name them in another way. A
# recursive function with another name in it is another function, so each pair has a proof by cases

def mades.words(ms: List<&2, Sc.Made>) -> {Sv.Mades.put(ms) == Sc.Mades.put(~Sc.Made, ~Sc.Made.put, ms) : Sp.Bytes()}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      Equal.cong(Sp.Bytes(), Sp.Bytes(), x => Sc.Made.put(m, x), Sv.Mades.put(rest), Sc.Mades.put(~Sc.Made, ~Sc.Made.put, rest), mades.words(rest))

def put.words(r: Sc.Reply<Sc.Made>) -> {Sv.Reply.put(r) == Sc.Reply.put(~Sc.Made, ~Sc.Made.put, r) : Sp.Bytes()}:
  match r:
    case Sc.Reply.made{+ms}:
      Equal.cong(Sp.Bytes(), Sp.Bytes(), x => Wi.Put(87, x), Sv.Mades.put(ms), Sc.Mades.put(~Sc.Made, ~Sc.Made.put, ms), mades.words(ms))
    case Sc.Reply.log{Some{_}}:
      {==}
    case Sc.Reply.log{None{}}:
      {==}
    case Sc.Reply.ack{_}:
      {==}
    case Sc.Reply.module{_}:
      {==}
    case Sc.Reply.part{_}:
      {==}
    case Sc.Reply.unknown{}:
      {==}
    case Sc.Reply.no_book{}:
      {==}
    case Sc.Reply.no_command{}:
      {==}

def replies.words(+t: Nat, +o: Bd.Own, +n: Nat, qs: List<&2, Sp.Bytes()>) -> {Sp.Server.replies(t, o, n, qs) == G.Server.replies(~Wa.Live, t, o, n, qs) : List<&2, Sp.Bytes()>}:
  match qs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def serves.words(+t: Nat, +o: Bd.Own, +n: Nat, +qs: List<&2, Sp.Bytes()>) -> {Sp.Server.serves(t, o, n, qs) == G.Server.serves(~Wa.Live, t, o, n, qs) : List<&2, Sp.Bytes()>}:
  replies.words(Nat.add(List.length(&2, Sp.Bytes(), qs), t), o, n, qs)

# Laws
# ----
#
# Each law is a use of the statement for any target (contract.bend), with the operations of WASM

def server.fresh(+o: Bd.Own, +n: Nat, +t: Nat, +before: A.List.of(), +after: A.List.of(), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +done: {Sp.Replies.are_done(Sp.Server.replies(t, o, n, List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after}))) == True{} : Bool},
  +small: {Sp.Replies.are_small(Sp.Server.replies(t, o, n, List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after}))) == True{} : Bool}) ->
  {Sp.Client.module(Sp.Server.replies(t, o, n, List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after}))) == Bui.Book.build(Bui.Own.runtime(o), n, Sp.Requests.book(before, Nil{})) : Sp.Bytes()}:
  good.new(before, after, t, n, Bui.Own.runtime(o), Bd.Own.funs(~Tune.layout(), o), base.of(o, n), Sp.Server.replies(t, o, n, List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after})), asked.is(before, after, t, o, n), once, done, small)

# a client has the module w after the replies qs, as after the same replies in other words
def fresh.as(+rs: A.List.of(), +qs: A.List.of(), +w: Sp.Bytes(), +e: {rs == qs : A.List.of()},
  has: {Sp.Replies.are_done(rs) == True{} : Bool} -> {Sp.Replies.are_small(rs) == True{} : Bool} -> {Sp.Client.module(rs) == w : Sp.Bytes()},
  done: {Sp.Replies.are_done(qs) == True{} : Bool}, small: {Sp.Replies.are_small(qs) == True{} : Bool}) -> {Sp.Client.module(qs) == w : Sp.Bytes()}:
  %e : {Sp.Client.module(_) == w : Sp.Bytes()}
  has((%Equal.sym(A.List.of(), rs, qs, e) : {Sp.Replies.are_done(_) == True{} : Bool}; done), (%Equal.sym(A.List.of(), rs, qs, e) : {Sp.Replies.are_small(_) == True{} : Bool}; small))

def fresh() -> G.Client.fresh(~Wa.Live, ~Sp.Client.module, ~Wa.Fresh, ~Wa.Same):
  +o => +n => +t => +before => +after => +once => +done => +small =>
  +qs = List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after})
  fresh.as(Sp.Server.replies(t, o, n, qs), G.Server.replies(~Wa.Live, t, o, n, qs), Bui.Book.build(Bui.Own.runtime(o), n, Sp.Requests.book(before, Nil{})), replies.words(t, o, n, qs), d => s => server.fresh(o, n, t, before, after, once, d, s), done, small)

def Sp.a_client_has_the_fresh_module(o, n, t, before, after, once, done, small):
  +qs = List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), after})
  +rs = Sp.Server.replies(t, o, n, qs)
  +gs = G.Server.replies(~Wa.Live, t, o, n, qs)
  fresh.as(gs, rs, Bui.Book.build(Bui.Own.runtime(o), n, Sp.Requests.book(before, Nil{})), Equal.sym(A.List.of(), rs, gs, replies.words(t, o, n, qs)), d => s => fresh()(o, n, t, before, after, once, d, s), done, small)

def Sp.a_module_has_a_last_part(o, n, t, before, on):
  Z.finishes()(o, n, t, before, on)

def serves.is(+t: Nat, +o: Bd.Own, +n: Nat, +qs: A.List.of()) -> {Sp.Server.replies(Nat.add(Z.Len(qs), t), o, n, qs) == Sp.Server.serves(t, o, n, qs) : A.List.of()}:
  {==}

# one runtime and one fuel with two names, for variables
def tells.as(-l: Sp.Bytes(), +a: Ob.Obj, +rt: Ob.Obj, +f: Nat, +n: Nat, +b: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {a == rt : Ob.Obj}, g: {f == n : Nat}, h: Sp.Tells(l, a, Sp.Used(a, f, b), b, s, k)) -> Sp.Tells(l, rt, Sp.Used(rt, n, b), b, s, k):
  %e : Sp.Tells(l, _, Sp.Used(_, n, b), b, s, k)
  %g : Sp.Tells(l, a, Sp.Used(a, _, b), b, s, k)
  h

# the same report in the shared words, and back
def tells.shared(+l: Sp.Bytes(), +o: Bd.Own, +kn: Bd.Known, +b: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, h: Sp.Tells(l, Bui.Own.runtime(o), kn, b, s, k)) ->
  G.Tells(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Wa.Has, l, o, kn, b, s, k):
  match h:
    case Inl{q}:
      (+d, (e, (+lg, (p, (y, told))))) = q
      Inl{(d, (e, (lg, (p, (y, (%put.words(Sc.Reply.log{lg}) : {l == _ : Sp.Bytes()}; told))))))}
    case Inr{q}:
      (told, no) = q
      Inr{((%put.words(Sc.Reply.unknown{}) : {l == _ : Sp.Bytes()}; told), no)}

def tells.wasm(+l: Sp.Bytes(), +o: Bd.Own, +kn: Bd.Known, +b: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, h: G.Tells(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Wa.Has, l, o, kn, b, s, k)) ->
  Sp.Tells(l, Bui.Own.runtime(o), kn, b, s, k):
  match h:
    case Inl{q}:
      (+d, (e, (+lg, (p, (y, told))))) = q
      Inl{(d, (e, (lg, (p, (y, (%Equal.sym(Sp.Bytes(), Sv.Reply.put(Sc.Reply.log{lg}), Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.log{lg}), put.words(Sc.Reply.log{lg})) : {l == _ : Sp.Bytes()}; told))))))}
    case Inr{q}:
      (told, no) = q
      Inr{((%Equal.sym(Sp.Bytes(), Sv.Reply.put(Sc.Reply.unknown{}), Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.unknown{}), put.words(Sc.Reply.unknown{})) : {l == _ : Sp.Bytes()}; told), no)}

def server.tells(+o: Bd.Own, +n: Nat, +t: Nat, +before: List<&2, Sp.Bytes()>, +on: {Sp.Requests.have_halt(before) == False{} : Bool}, +quiet: List<&2, Sp.Bytes()>, +only: {Sp.Requests.are_quiet(quiet) == True{} : Bool}, +value: Bool, +k: List<&2, Word(8n)>) ->
  Sp.Tells(Sp.Replies.last(Sp.Server.serves(t, o, n, Sp.Requests.log(before, quiet, value, k))), Bui.Own.runtime(o), Sp.Used(Bui.Own.runtime(o), n, Sp.Requests.book(before, Nil{})), Sp.Requests.book(before, Nil{}), Sp.Side.of(value), k):
  +s = {Op.Seed{n, Bui.Own.runtime(o)} : Op.Seed<Ob.Obj>}
  +qs = Sp.Requests.log(before, quiet, value, k)
  +m = Nat.add(Z.Len(qs), t)
  +b = Sp.Requests.book(before, Nil{})
  +rt = Bui.Own.runtime(o)
  %serves.is(t, o, n, qs) : Sp.Tells(Sp.Replies.last(_), rt, Sp.Used(rt, n, b), b, Sp.Side.of(value), k)
  %new.is(qs, m, o, n) : Sp.Tells(Sp.Replies.last(_), rt, Sp.Used(rt, n, b), b, Sp.Side.of(value), k)
  tells.as(Sp.Replies.last(A.Answers(qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}})), Op.Seed.runtime(Ob.Obj, s), rt, Op.Seed.fuel(Ob.Obj, s), n, b, Sp.Side.of(value), k, {==}, {==}, Q.all.told(before, quiet, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}}, s, Nil{}, value, k, Ro.room(o), (Nil{}, (Nil{}, ({==}, ({==}, {==})))), on, only))

# Wa.Fast with a name for a ~ argument: a function in place there is written out, and that is a whole compile
def Fast(o: Bd.Own, n: Nat, ds: Sp.Book()) -> Bool:
  Wa.Fast(o, n, ds)

def tells() -> G.Server.tells(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Fast, ~Wa.Has, ~Wa.Live):
  +o => +n => +t => +before => +on => +quiet => +only => +value => +k =>
  +b = Sp.Requests.book(before, Nil{})
  +kn = Sp.Used(Bui.Own.runtime(o), n, b)
  +qs = Sp.Requests.log(before, quiet, value, k)
  %serves.words(t, o, n, qs) : G.Tells(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Wa.Has, Sp.Replies.last(_), o, kn, b, Sp.Side.of(value), k)
  tells.shared(Sp.Replies.last(Sp.Server.serves(t, o, n, qs)), o, kn, b, Sp.Side.of(value), k, server.tells(o, n, t, before, on, quiet, only, value, k))

def Sp.the_server_tells_the_log(o, n, t, before, on, quiet, only, value, k):
  +b = Sp.Requests.book(before, Nil{})
  +kn = Sp.Used(Bui.Own.runtime(o), n, b)
  +qs = Sp.Requests.log(before, quiet, value, k)
  %Equal.sym(A.List.of(), Sp.Server.serves(t, o, n, qs), G.Server.serves(~Wa.Live, t, o, n, qs), serves.words(t, o, n, qs)) : Sp.Tells(Sp.Replies.last(_), Bui.Own.runtime(o), kn, b, Sp.Side.of(value), k)
  tells.wasm(Sp.Replies.last(G.Server.serves(~Wa.Live, t, o, n, qs)), o, kn, b, Sp.Side.of(value), k, tells()(o, n, t, before, on, quiet, only, value, k))

def untouched.of(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book(), q: U.Told(l, Op.Seed{n, Bui.Own.runtime(o)}, ks, b)) ->
  Sigma<List<&2, Sv.Made>, ms => Sigma<{l == Sv.Reply.put(Sc.Reply.made{ms}) : Sp.Bytes()}, told => {Sp.Work.is_new(ms, ks, Bui.Own.runtime(o), Bui.Known.fresh(n, b), b) == True{} : Bool}>>:
  (ms, x) = q
  (told, new) = x
  (ms, (told, new))

# FACT: both reports have the same work that is new
def work.same(ms: List<&2, Sc.Made>, +ks: Sp.Names(), +o: Bd.Own, +kn: Bd.Known, +ds: Sp.Book()) ->
  {Sp.Work.is_new(ms, ks, Bui.Own.runtime(o), kn, ds) == G.Work.is_new(~Wa.Has, ms, ks, o, kn, ds) : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Sc.Made{+s, +k, _, _, _}, rest}:
      Equal.cong(Bool, Bool, x => Bool.and(Bool.not(Bool.and(Sp.Names.have(ks, k), Sp.Program.has(Nt.Home.def{s, k}, Bui.Own.runtime(o), kn, ds))), x),
        Sp.Work.is_new(rest, ks, Bui.Own.runtime(o), kn, ds), G.Work.is_new(~Wa.Has, rest, ks, o, kn, ds), work.same(rest, ks, o, kn, ds))

def Reused(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book()) -> Type:
  Sigma<List<&2, Sv.Made>, ms => Sigma<{l == Sv.Reply.put(Sc.Reply.made{ms}) : Sp.Bytes()}, told => {Sp.Work.is_new(ms, ks, Bui.Own.runtime(o), Bui.Known.fresh(n, b), b) == True{} : Bool}>>

def Shared(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book()) -> Type:
  Sigma<List<&2, Sc.Made>, ms => Sigma<{l == Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.made{ms}) : Sp.Bytes()}, told => {G.Work.is_new(~Wa.Has, ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b) == True{} : Bool}>>

def reuses.shared(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book(), h: Reused(l, o, n, ks, b)) -> Shared(l, o, n, ks, b):
  (+ms, (told, new)) = h
  (ms, ((%put.words(Sc.Reply.made{ms}) : {l == _ : Sp.Bytes()}; told), (%work.same(ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b) : {_ == True{} : Bool}; new)))

def reuses.wasm(+l: Sp.Bytes(), +o: Bd.Own, +n: Nat, +ks: Sp.Names(), +b: Sp.Book(), h: Shared(l, o, n, ks, b)) -> Reused(l, o, n, ks, b):
  (+ms, (told, new)) = h
  (ms, ((%Equal.sym(Sp.Bytes(), Sv.Reply.put(Sc.Reply.made{ms}), Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.made{ms}), put.words(Sc.Reply.made{ms})) : {l == _ : Sp.Bytes()}; told), (%Equal.sym(Bool, Sp.Work.is_new(ms, ks, Bui.Own.runtime(o), Bui.Known.fresh(n, b), b), G.Work.is_new(~Wa.Has, ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b), work.same(ms, ks, o, Bd.Known.of(~Tune.limits(), n, b), b)) : {_ == True{} : Bool}; new)))

def server.reuses(+o: Bd.Own, +n: Nat, +t: Nat, +before: List<&2, Sp.Bytes()>, +on: {Sp.Requests.have_halt(before) == False{} : Bool}, +ks: Sp.Names(), +apart: {Sp.Book.is_apart(Sp.Requests.book(before, Nil{}), ks) == True{} : Bool}, +edits: List<&2, Sp.Bytes()>, keep: Sp.Requests.keep(edits, ks, Sp.Requests.book(before, Nil{}))) ->
  Reused(Sp.Replies.last(Sp.Server.serves(t, o, n, Sp.Requests.again(before, edits))), o, n, ks, Sp.Requests.book(before, Nil{})):
  +s = {Op.Seed{n, Bui.Own.runtime(o)} : Op.Seed<Ob.Obj>}
  +qs = Sp.Requests.again(before, edits)
  +m = Nat.add(List.length(&2, Sp.Bytes(), qs), t)
  +b = Sp.Requests.book(before, Nil{})
  untouched.of(Sp.Replies.last(Sp.Server.serves(t, o, n, qs)), o, n, ks, b, (%new.is(qs, m, o, n) : U.Told(Sp.Replies.last(_), s, ks, b);
     U.told(before, edits, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Nil{}, s), 0, Qu.Queue{Nil{}, Nil{}}}, s, Ro.room(o), on, ks, apart, keep, (Nil{}, (Nil{}, ({==}, ({==}, {==})))), {==})))

def reuses() -> G.Server.reuses(~Tune.limits(), ~Wa.Has, ~Wa.Live):
  +o => +n => +t => +before => +on => +ks => +apart => +edits => keep =>
  +b = Sp.Requests.book(before, Nil{})
  +qs = Sp.Requests.again(before, edits)
  %serves.words(t, o, n, qs) : Shared(Sp.Replies.last(_), o, n, ks, b)
  reuses.shared(Sp.Replies.last(Sp.Server.serves(t, o, n, qs)), o, n, ks, b, server.reuses(o, n, t, before, on, ks, apart, edits, keep))

def Sp.an_untouched_group_is_not_optimized_again(o, n, t, before, on, ks, apart, edits, keep):
  +b = Sp.Requests.book(before, Nil{})
  +qs = Sp.Requests.again(before, edits)
  %Equal.sym(A.List.of(), Sp.Server.serves(t, o, n, qs), G.Server.serves(~Wa.Live, t, o, n, qs), serves.words(t, o, n, qs)) : Reused(Sp.Replies.last(_), o, n, ks, b)
  reuses.wasm(Sp.Replies.last(G.Server.serves(~Wa.Live, t, o, n, qs)), o, n, ks, b, reuses()(o, n, t, before, on, ks, apart, edits, keep))
