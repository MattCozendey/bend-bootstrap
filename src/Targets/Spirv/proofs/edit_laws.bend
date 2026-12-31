# The edit and client laws of SPIR-V, from what is open in the linker
# ===================================================================
#
# S6, S7 and S8 (../Link/proofs/border_laws.bend) are premises here and not laws, since the linker has no proof of them yet. src/main.bend does not
# reach this file. Once the three are proven, each fact here is a law of ../spec.bend without a premise.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/steps.bend as Is
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Incremental/Engine/proofs/host_spirv.bend as He
import ../../../Session/Server/core.bend as Sc
import ../../../Session/Server/contract.bend as G
import ../../../Session/Server/spirv.bend as Ss
import ../../../Session/Server/proofs/asked_spirv.bend as Q
import ../../../Session/Server/proofs/before_spirv.bend as Be
import ../../../Session/Server/proofs/reuse_spirv.bend as Ru
import ../../../Session/Server/proofs/spirv.bend as Sv
import ../../../Session/Server/proofs/spirv_words.bend as W
import ../../../Session/Server/proofs/tells_spirv.bend as Te
import ../tuning.bend as Tune
import ../Build/impl.bend as C
import ../Code/impl.bend as Cd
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

# What the server says of a log
# -----------------------------

# FACT: a compile makes the program
def compile.done(sv: W.Server(), +o: Bd.Own, +n: Nat, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), He.Seeded(o, n), ds), s6: Bw.S6()) ->
  Te.Has(Te.Fit(o, n, ds), Q.Turn.engine(Ss.Server.step(sv, Sc.Cmd.compile{}), sv), He.Seeded(o, n), ds):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, (+us, (e, (+kept, +eb)))) = g
      +s = He.Seeded(o, n)
      %Equal.sym(Es.Engine(), Q.Turn.engine(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), Sc.Server{st, rev, ps}), Wf.Compiled.engine(Es.Engine.compile(st)), Q.compiled.engine(Es.Engine.compile(st), ps, rev, Sc.Server{st, rev, ps})) :
        Te.Has(Te.Fit(o, n, ds), _, s, ds)
      %eb : Te.Has(Te.Fit(o, n, _), Wf.Compiled.engine(Es.Engine.compile(st)), s, _)
      %Equal.sym(Es.Engine(), st, Wf.run(h, s), e) : Te.Has(Te.Fit(o, n, He.book(h)), Wf.Compiled.engine(Es.Engine.compile(_)), s, He.book(h))
      Te.compile.has(o, n, h, He.book(h), us, Ls.same.refl(He.book(h)), kept, s6)

# FACT: any requests but a halt, then C, then requests for parts and logs
def all.done(+before: W.List.of(), +quiet: W.List.of(), +sv: W.Server(), +o: Bd.Own, +n: Nat, +ds: G.Book(), g: Q.Goes(Q.Server.engine(sv), He.Seeded(o, n), ds), +on: Q.F(G.Requests.have_halt(before)), +only: {G.Requests.are_quiet(quiet) == True{} : Bool}, s6: Bw.S6()) ->
  Te.Has(Te.Fit(o, n, G.Requests.book(before, ds)), Q.Server.engine(W.Run(List.append(&2, G.Bytes(), before, Con{G.Compile(), quiet}), sv)), He.Seeded(o, n), G.Requests.book(before, ds)):
  +sw = W.Run(before, sv)
  +b = G.Requests.book(before, ds)
  +fit = Te.Fit(o, n, b)
  +s = He.Seeded(o, n)
  %Equal.sym(W.Server(), W.Run(List.append(&2, G.Bytes(), before, Con{G.Compile(), quiet}), sv), W.Run(Con{G.Compile(), quiet}, sw), Q.run.app(before, Con{G.Compile(), quiet}, sv)) : Te.Has(fit, Q.Server.engine(_), s, b)
  %W.read.compile() : Te.Has(fit, Q.Server.engine(W.Run(quiet, W.Turn.server(Ss.Server.step(sw, _), sw))), s, b)
  %Equal.sym(Es.Engine(), Q.Server.engine(W.Run(quiet, W.Turn.server(Ss.Server.step(sw, Sc.Cmd.compile{}), sw))), Q.Turn.engine(Ss.Server.step(sw, Sc.Cmd.compile{}), sw), Q.quiet.engine(quiet, W.Turn.server(Ss.Server.step(sw, Sc.Cmd.compile{}), sw), only)) :
    Te.Has(fit, _, s, b)
  compile.done(sw, o, n, b, Q.run.goes(before, sv, s, ds, g, on), s6)

def side.of(value: Bool) -> {Te.Side(G.Side.of(value)) == True{} : Bool}:
  match value:
    case True{}: {==}
    case False{}: {==}

# the reply of the server sv to the request
def reply.of(sv: W.Server(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> {Te.Says(Es.Engine.log(Q.Server.engine(sv), s, k)) == W.Turn.bytes(Ss.Server.step(sv, Sc.Cmd.log{s, k})) : G.Bytes()}:
  match sv:
    case Sc.Server{_, _, _}:
      {==}

def told(+fit: Bool, +sv: W.Server(), +n: He.Seed(), +ds: G.Book(), +value: Bool, +k: List<&2, Word(8n)>, has: Te.Has(fit, Q.Server.engine(sv), n, ds)) ->
  Te.Tells(W.Turn.bytes(Ss.Server.step(sv, Sc.Cmd.read(G.Log(value, k)))), He.Rt(n), Te.Kn(fit, n, ds), ds, G.Side.of(value), k):
  +s = G.Side.of(value)
  %Equal.sym(Sc.Cmd, Sc.Cmd.read(G.Log(value, k)), Sc.Cmd.log{s, k}, Q.read.log(value, k)) : Te.Tells(W.Turn.bytes(Ss.Server.step(sv, _)), He.Rt(n), Te.Kn(fit, n, ds), ds, s, k)
  %reply.of(sv, s, k) : Te.Tells(_, He.Rt(n), Te.Kn(fit, n, ds), ds, s, k)
  Te.tells(fit, Q.Server.engine(sv), n, ds, s, k, side.of(value), has)

def log.is(+before: W.List.of(), +quiet: W.List.of(), +value: Bool, +k: List<&2, Word(8n)>) ->
  {List.append(&2, G.Bytes(), List.append(&2, G.Bytes(), before, Con{G.Compile(), quiet}), [G.Log(value, k)]) == G.Requests.log(before, quiet, value, k) : W.List.of()}:
  K.app.assoc(G.Bytes(), before, Con{G.Compile(), quiet}, [G.Log(value, k)])

# FACT: and then for the log of one side
def all.told(+before: W.List.of(), +quiet: W.List.of(), +t: Nat, +sv: W.Server(), +o: Bd.Own, +n: Nat, +ds: G.Book(), +value: Bool, +k: List<&2, Word(8n)>, g: Q.Goes(Q.Server.engine(sv), He.Seeded(o, n), ds), +on: Q.F(G.Requests.have_halt(before)),
  +only: {G.Requests.are_quiet(quiet) == True{} : Bool}, s6: Bw.S6()) ->
  Te.Tells(G.Replies.last(W.Answers(G.Requests.log(before, quiet, value, k), Nat.add(W.Len(G.Requests.log(before, quiet, value, k)), t), sv)), He.Rt(He.Seeded(o, n)),
    Te.Kn(Te.Fit(o, n, G.Requests.book(before, ds)), He.Seeded(o, n), G.Requests.book(before, ds)), G.Requests.book(before, ds), G.Side.of(value), k):
  +xs = List.append(&2, G.Bytes(), before, Con{G.Compile(), quiet})
  +q = G.Log(value, k)
  +b = G.Requests.book(before, ds)
  +s = He.Seeded(o, n)
  +kn = Te.Kn(Te.Fit(o, n, b), s, b)
  %log.is(before, quiet, value, k) : Te.Tells(G.Replies.last(W.Answers(_, Nat.add(W.Len(_), t), sv)), He.Rt(s), kn, b, G.Side.of(value), k)
  %Equal.sym(G.Bytes(), G.Replies.last(W.Answers(List.append(&2, G.Bytes(), xs, [q]), Nat.add(W.Len(List.append(&2, G.Bytes(), xs, [q])), t), sv)), W.Turn.bytes(Ss.Server.step(W.Run(xs, sv), Sc.Cmd.read(q))),
      Q.last.reply(xs, q, t, sv, Q.app.on(before, Con{G.Compile(), quiet}, on, Q.quiets.on(quiet, only)))) : Te.Tells(_, He.Rt(s), kn, b, G.Side.of(value), k)
  told(Te.Fit(o, n, b), W.Run(xs, sv), s, b, value, k, all.done(before, quiet, sv, o, n, ds, g, on, only, s6))

# the words of the law
def Said(+r: G.Bytes(), +o: Bd.Own, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  G.Tells(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of, ~E.Has, r, o, kn, ds, s, k)

def said.of(+r: G.Bytes(), +o: Bd.Own, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, h: Te.Tells(r, Bo.Own(o), kn, ds, s, k)) -> Said(r, o, kn, ds, s, k):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{e, no}}:
      Inr{(e, (%Ru.has.is(o, Nt.Home.def{s, k}, kn, ds) : {_ == False{} : Bool}; no))}

def kn.is(+o: Bd.Own, +n: Nat, +ds: G.Book()) -> {Te.Kn(Te.Fit(o, n, ds), He.Seeded(o, n), ds) == G.Used.if(~Tune.limits(), E.Fast(o, n, ds), n, ds) : Bd.Known}:
  {==}

# the server tells the log
def tells(s6: Bw.S6()) -> G.Server.tells(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of, ~E.Fast, ~E.Has, ~E.Live):
  +o => +n => +t => +before => +on => +quiet => +only => +value => +k =>
    +qs = G.Requests.log(before, quiet, value, k)
    +m = Nat.add(List.length(&2, G.Bytes(), qs), t)
    +b = G.Requests.book(before, Nil{})
    +s = G.Side.of(value)
    %Sv.replies.is(qs, m, o, n) : Said(G.Replies.last(_), o, G.Used.if(~Tune.limits(), E.Fast(o, n, b), n, b), b, s, k)
    %kn.is(o, n, b) : Said(G.Replies.last(W.Answers(qs, m, Open(o, n))), o, _, b, s, k)
    said.of(G.Replies.last(W.Answers(qs, m, Open(o, n))), o, Te.Kn(Te.Fit(o, n, b), He.Seeded(o, n), b), b, s, k,
      all.told(before, quiet, t, Open(o, n), o, n, Nil{}, value, k, (Nil{}, (Nil{}, ({==}, ({==}, {==})))), on, only, s6))
