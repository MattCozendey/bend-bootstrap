# The SPIR-V compile server: its engine after any requests
# ========================================================
#
# What asked.bend says of the WASM server, for the SPIR-V one.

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

def F(b: Bool) -> Data: {b == False{} : Bool}

def Goes(+st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> Data:
  Wf.Goes(st, n, ds)

def Server.engine(sv: W.Server()) -> Es.Engine():
  match sv:
    case Sc.Server{st, _, _}: st

def Turn.engine(t: W.Turn(), sv: W.Server()) -> Es.Engine():
  Server.engine(W.Turn.server(t, sv))

def Move.book(m: Mv.Move, ds: G.Book()) -> G.Book():
  match m:
    case Mv.Move.load{es}: es
    case Mv.Move.edit{es}: Inc.Book.apply_deltas(ds, es)

def move.book.is(-O: Data, -L: Data, m: Mv.Move, +h: Op.Ops(O, L)) -> {Op.book(O, L, Con{Op.Op.move{m}, h}) == Move.book(m, Op.book(O, L, h)) : G.Book()}:
  match m:
    case Mv.Move.load{_}: {==}
    case Mv.Move.edit{_}: {==}

def move.goes(+m: Mv.Move, +n: Op.Seed<Ed.Runtime>, +h: Op.Ops(Es.Obj(), Ed.Linked), +us: Tn.Turns(Ed.Runtime, Es.Obj()), +ds: G.Book(), kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, us), eb: {Op.book(Es.Obj(), Ed.Linked, Con{Op.Op.move{m}, h}) == ds : G.Book()}) -> Goes(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n)), n, ds):
  (Con{Op.Op.move{m}, h}, (us, ({==}, (La.a_move_keeps_the_turns(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, m, us, kept), eb))))

def same.goes(+n: Op.Seed<Ed.Runtime>, +h: Op.Ops(Es.Obj(), Ed.Linked), +us: Tn.Turns(Ed.Runtime, Es.Obj()), kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, us)) -> Goes(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), n, Op.book(Es.Obj(), Ed.Linked, h)):
  (h, (us, ({==}, (kept, {==}))))

def cut.engine(k: Sc.Cut<Ed.Packet>, +st: Es.Engine(), +rev: U32, +sv: W.Server()) -> {Turn.engine(W.Server.cut(k, st, rev), sv) == st : Es.Engine()}:
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def compiled.engine(c: Es.Compiled(), +ps: W.Pending(), +rev: U32, +sv: W.Server()) -> {Turn.engine(Ss.Server.compiled(c, ps, rev), sv) == Wf.Compiled.engine(c) : Es.Engine()}:
  match c:
    case Co.Compiled{+qs, +st, _}: cut.engine(W.Patches.cut(W.Patches.enqueue(ps, Ed.Packets.of(qs)), Sc.Reply.room(), Nil{}), st, rev, sv)

def takes.is(es: List<&2, Bk.Def>) -> {Sc.Defs.upserts(es) == G.Book.takes(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sc.Defs.upserts(rest), G.Book.takes(rest), takes.is(rest))

def load.engine(-P: Es.Engine() -> G.Book() -> Type, b: Maybe<G.Book()>, +st: Es.Engine(), +rev: U32, +ps: W.Pending(), +sv: W.Server(), +ds: G.Book(),
  on_same: P(st, ds), on_move: @+m: Mv.Move -> P(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), Move.book(m, ds))) ->
  P(Turn.engine(W.Server.load(b, st, rev, ps), sv), G.Book.loaded(b, ds)):
  match b:
    case Some{+es}: on_move(Mv.Move.load{es})
    case None{}: on_same

def upsert.engine(-P: Es.Engine() -> G.Book() -> Type, b: Maybe<G.Book()>, +st: Es.Engine(), +rev: U32, +ps: W.Pending(), +sv: W.Server(), +ds: G.Book(),
  on_same: P(st, ds), on_move: @+m: Mv.Move -> P(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), Move.book(m, ds))) ->
  P(Turn.engine(W.Server.upsert(b, st, rev, ps), sv), G.Book.upserted(b, ds)):
  match b:
    case Some{+es}:
      %takes.is(es) : P(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, Mv.Move.edit{Sc.Defs.upserts(es)}, st), Inc.Book.apply_deltas(ds, _))
      on_move(Mv.Move.edit{Sc.Defs.upserts(es)})
    case None{}: on_same

def step.engine(-P: Es.Engine() -> G.Book() -> Type, k: Sc.Cmd, +st: Es.Engine(), +rev: U32, +ps: W.Pending(), +ds: G.Book(), no: F(G.Cmd.is_halt(k)),
  on_same: P(st, ds), on_move: @+m: Mv.Move -> P(Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), Move.book(m, ds)), on_compile: P(Wf.Compiled.engine(Es.Engine.compile(st)), ds)) ->
  P(Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, k), Sc.Server{st, rev, ps}), G.Cmd.book(k, ds)):
  match k:
    case Sc.Cmd.load{+p}:
      %Sh2.share.same(Bk.Book.read(p)) : P(Turn.engine(W.Server.load(Sh.Read.share(Bk.Book.read(p)), st, rev, ps), Sc.Server{st, rev, ps}), G.Book.loaded(_, ds))
      load.engine(P, Sh.Read.share(Bk.Book.read(p)), st, rev, ps, Sc.Server{st, rev, ps}, ds, on_same, on_move)
    case Sc.Cmd.upsert{+p}:
      %Sh2.share.same(Bk.Book.read(p)) : P(Turn.engine(W.Server.upsert(Sh.Read.share(Bk.Book.read(p)), st, rev, ps), Sc.Server{st, rev, ps}), G.Book.upserted(_, ds))
      upsert.engine(P, Sh.Read.share(Bk.Book.read(p)), st, rev, ps, Sc.Server{st, rev, ps}, ds, on_same, on_move)
    case Sc.Cmd.remove{+k0}: on_move(Mv.Move.edit{[Inc.DefDelta.remove{k0}]})
    case Sc.Cmd.compile{}:
      %Equal.sym(Es.Engine(), Turn.engine(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), Sc.Server{st, rev, ps}), Wf.Compiled.engine(Es.Engine.compile(st)), compiled.engine(Es.Engine.compile(st), ps, rev, Sc.Server{st, rev, ps})) : P(_, ds)
      on_compile
    case Sc.Cmd.next{}:
      %Equal.sym(Es.Engine(), Turn.engine(W.Server.cut(W.Patches.cut(ps, Sc.Reply.room(), Nil{}), st, rev), Sc.Server{st, rev, ps}), st, cut.engine(W.Patches.cut(ps, Sc.Reply.room(), Nil{}), st, rev, Sc.Server{st, rev, ps})) : P(_, ds)
      on_same
    case Sc.Cmd.log{_, _}: on_same
    case Sc.Cmd.work{}: on_same
    case Sc.Cmd.halt{}: K.ft(P(st, ds), no)
    case Sc.Cmd.bad{}: on_same

def step.goes(k: Sc.Cmd, +rev: U32, +ps: W.Pending(), +n: Op.Seed<Ed.Runtime>, +h: Op.Ops(Es.Obj(), Ed.Linked), +us: Tn.Turns(Ed.Runtime, Es.Obj()), +kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, h, us), no: F(G.Cmd.is_halt(k))) ->
  Goes(Turn.engine(Ss.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}, k), Sc.Server{Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps}), n, G.Cmd.book(k, Op.book(Es.Obj(), Ed.Linked, h))):
  step.engine(st2 => ds2 => Goes(st2, n, ds2), k, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), rev, ps, Op.book(Es.Obj(), Ed.Linked, h), no, same.goes(n, h, us, kept), +m => move.goes(m, n, h, us, Move.book(m, Op.book(Es.Obj(), Ed.Linked, h)), kept, move.book.is(Es.Obj(), Ed.Linked, m, h)), Wf.compile.goes(n, h, us, kept))

def server.goes(sv: W.Server(), +k: Sc.Cmd, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Goes(Server.engine(sv), n, ds), no: F(G.Cmd.is_halt(k))) -> Goes(Turn.engine(Ss.Server.step(sv, k), sv), n, G.Cmd.book(k, ds)):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (e, z) = y
      (+kept, eb) = z
      %eb : Goes(Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, k), Sc.Server{st, rev, ps}), n, G.Cmd.book(k, _))
      %Equal.sym(Es.Engine(), st, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, h, n), e) : Goes(Turn.engine(Ss.Server.step(Sc.Server{_, rev, ps}, k), Sc.Server{_, rev, ps}), n, G.Cmd.book(k, Op.book(Es.Obj(), Ed.Linked, h)))
      step.goes(k, rev, ps, n, h, us, kept, no)

def run.goes(xs: W.List.of(), +sv: W.Server(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), g: Goes(Server.engine(sv), n, ds), +on: F(G.Requests.have_halt(xs))) -> Goes(Server.engine(W.Run(xs, sv)), n, G.Requests.book(xs, ds)):
  match xs:
    case Nil{}: g
    case Con{+q, +rest}:
      +k = Sc.Cmd.read(q)
      run.goes(rest, W.Turn.server(Ss.Server.step(sv, k), sv), n, G.Cmd.book(k, ds), server.goes(sv, k, n, ds, g, Bo.or.f.l(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on)), Bo.or.f.r(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on))

def step.quiet(sv: W.Server(), k: Sc.Cmd, only: {G.Cmd.is_quiet(k) == True{} : Bool}) -> {Turn.engine(Ss.Server.step(sv, k), sv) == Server.engine(sv) : Es.Engine()}:
  match sv k:
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.next{}: cut.engine(W.Patches.cut(ps, Sc.Reply.room(), Nil{}), st, rev, Sc.Server{st, rev, ps})
    case Sc.Server{_, _, _} Sc.Cmd.log{_, _}: {==}
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.load{+p}: K.ff({Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.load{p}), Sc.Server{st, rev, ps}) == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.upsert{+p}: K.ff({Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.upsert{p}), Sc.Server{st, rev, ps}) == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.remove{+p}: K.ff({Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.remove{p}), Sc.Server{st, rev, ps}) == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.compile{}: K.ff({Turn.engine(Ss.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.compile{}), Sc.Server{st, rev, ps}) == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.halt{}: K.ff({st == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.work{}: K.ff({st == st : Es.Engine()}, only)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.bad{}: K.ff({st == st : Es.Engine()}, only)

def quiet.engine(qs: W.List.of(), +sv: W.Server(), +only: {G.Requests.are_quiet(qs) == True{} : Bool}) -> {Server.engine(W.Run(qs, sv)) == Server.engine(sv) : Es.Engine()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      +k = Sc.Cmd.read(q)
      +sw = W.Turn.server(Ss.Server.step(sv, k), sv)
      Equal.trans(Es.Engine(), Server.engine(W.Run(rest, sw)), Server.engine(sw), Server.engine(sv), quiet.engine(rest, sw, K.and.r(G.Cmd.is_quiet(k), G.Requests.are_quiet(rest), only)), step.quiet(sv, k, K.and.l(G.Cmd.is_quiet(k), G.Requests.are_quiet(rest), only)))

def quiet.on(k: Sc.Cmd, only: {G.Cmd.is_quiet(k) == True{} : Bool}) -> F(G.Cmd.is_halt(k)):
  match k:
    case Sc.Cmd.halt{}: K.ff({True{} == False{} : Bool}, only)
    case Sc.Cmd.load{_}: {==}
    case Sc.Cmd.upsert{_}: {==}
    case Sc.Cmd.remove{_}: {==}
    case Sc.Cmd.compile{}: {==}
    case Sc.Cmd.next{}: {==}
    case Sc.Cmd.log{_, _}: {==}
    case Sc.Cmd.work{}: {==}
    case Sc.Cmd.bad{}: {==}

def quiets.on(qs: W.List.of(), +only: {G.Requests.are_quiet(qs) == True{} : Bool}) -> F(G.Requests.have_halt(qs)):
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      +k = Sc.Cmd.read(q)
      Bo.or.f.i(G.Cmd.is_halt(k), G.Requests.have_halt(rest), quiet.on(k, K.and.l(G.Cmd.is_quiet(k), G.Requests.are_quiet(rest), only)), quiets.on(rest, K.and.r(G.Cmd.is_quiet(k), G.Requests.are_quiet(rest), only)))

def app.on(xs: W.List.of(), +ys: W.List.of(), +on: F(G.Requests.have_halt(xs)), +more: F(G.Requests.have_halt(ys))) -> F(G.Requests.have_halt(List.append(&2, G.Bytes(), xs, ys))):
  match xs:
    case Nil{}: more
    case Con{+q, +rest}:
      +a = G.Cmd.is_halt(Sc.Cmd.read(q))
      Bo.or.f.i(a, G.Requests.have_halt(List.append(&2, G.Bytes(), rest, ys)), Bo.or.f.l(a, G.Requests.have_halt(rest), on), app.on(rest, ys, Bo.or.f.r(a, G.Requests.have_halt(rest), on), more))

def run.app(xs: W.List.of(), +ys: W.List.of(), +sv: W.Server()) -> {W.Run(List.append(&2, G.Bytes(), xs, ys), sv) == W.Run(ys, W.Run(xs, sv)) : W.Server()}:
  match xs:
    case Nil{}: {==}
    case Con{+q, +rest}: run.app(rest, ys, W.Turn.server(Ss.Server.step(sv, Sc.Cmd.read(q)), sv))

def last.con(rs: W.List.of(), +l: G.Bytes(), h: {W.some(rs) == True{} : Bool}) -> {G.Replies.last(Con{l, rs}) == G.Replies.last(rs) : G.Bytes()}:
  match rs:
    case Nil{}: K.ff({G.Replies.last(Con{l, Nil{}}) == G.Replies.last(Nil{}) : G.Bytes()}, h)
    case Con{_, _}: {==}

def answers.some(qs: W.List.of(), t: Nat, +sv: W.Server(), h: {W.some(qs) == True{} : Bool}) -> {W.some(W.Answers(qs, t, sv)) == True{} : Bool}:
  match qs t:
    case Nil{} _: K.ff({W.some(Nil{}) == True{} : Bool}, h)
    case Con{+q, +rest} 0n:
      %Equal.sym(W.List.of(), W.Answers(Con{q, rest}, 0n, sv), Con{Nil{}, W.Empties(rest)}, W.answers.none(q, rest, sv)) : {W.some(_) == True{} : Bool}
      {==}
    case Con{+q, +rest} 1n++m:
      +tn = Ss.Server.step(sv, Sc.Cmd.read(q))
      %Equal.sym(W.List.of(), W.Answers(Con{q, rest}, 1n+m, sv), Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}, W.answers.step(q, rest, m, sv)) : {W.some(_) == True{} : Bool}
      {==}

def rest.none(t: W.Turn(), +l: G.Bytes(), +m: Nat) -> {G.Replies.last(Con{l, W.Turn.rest(t, Nil{}, m)}) == l : G.Bytes()}:
  match t:
    case Sc.Turn.halt{_}: {==}
    case Sc.Turn.do{_, _}: {==}

def last.reply(xs: W.List.of(), +q: G.Bytes(), +t: Nat, +sv: W.Server(), +on: F(G.Requests.have_halt(xs))) ->
  {G.Replies.last(W.Answers(List.append(&2, G.Bytes(), xs, [q]), Nat.add(W.Len(List.append(&2, G.Bytes(), xs, [q])), t), sv)) == W.Turn.bytes(Ss.Server.step(W.Run(xs, sv), Sc.Cmd.read(q))) : G.Bytes()}:
  match xs:
    case Nil{}:
      +tn = Ss.Server.step(sv, Sc.Cmd.read(q))
      %Equal.sym(W.List.of(), W.Answers(Con{q, Nil{}}, 1n+t, sv), Con{W.Turn.bytes(tn), W.Turn.rest(tn, Nil{}, t)}, W.answers.step(q, Nil{}, t, sv)) : {G.Replies.last(_) == W.Turn.bytes(tn) : G.Bytes()}
      rest.none(tn, W.Turn.bytes(tn), t)
    case Con{+p, +rest}:
      +k = Sc.Cmd.read(p)
      +tn = Ss.Server.step(sv, k)
      +ys = List.append(&2, G.Bytes(), rest, [q])
      +m = Nat.add(W.Len(ys), t)
      +sw = W.Turn.server(tn, sv)
      %Equal.sym(W.List.of(), W.Answers(Con{p, ys}, 1n+m, sv), Con{W.Turn.bytes(tn), W.Turn.rest(tn, ys, m)}, W.answers.step(p, ys, m, sv)) : {G.Replies.last(_) == W.Turn.bytes(Ss.Server.step(W.Run(rest, sw), Sc.Cmd.read(q))) : G.Bytes()}
      %Equal.sym(W.List.of(), W.Turn.rest(tn, ys, m), W.Answers(ys, m, sw), W.rest.on(tn, ys, m, sv, W.step.on(sv, k, Bo.or.f.l(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on)))) : {G.Replies.last(Con{W.Turn.bytes(tn), _}) == W.Turn.bytes(Ss.Server.step(W.Run(rest, sw), Sc.Cmd.read(q))) : G.Bytes()}
      Equal.trans(G.Bytes(), G.Replies.last(Con{W.Turn.bytes(tn), W.Answers(ys, m, sw)}), G.Replies.last(W.Answers(ys, m, sw)), W.Turn.bytes(Ss.Server.step(W.Run(rest, sw), Sc.Cmd.read(q))),
        last.con(W.Answers(ys, m, sw), W.Turn.bytes(tn), answers.some(ys, m, sw, W.some.app(rest, [q], {==}))),
        last.reply(rest, q, t, sw, Bo.or.f.r(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on)))

def read.log(value: Bool, +k: List<&2, Word(8n)>) -> {Sc.Cmd.read(G.Log(value, k)) == Sc.Cmd.log{G.Side.of(value), k} : Sc.Cmd}:
  match value:
    case True{}: {==}
    case False{}: {==}
