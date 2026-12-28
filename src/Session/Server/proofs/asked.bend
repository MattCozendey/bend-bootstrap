# The compile server: the reply to a request for a log
# ====================================================
#
# After any requests the engine is one of some operations and turns, as law 1 has it (Ready).
# A compile makes of it one that knows the whole program (Done), and the requests for parts
# and logs keep it. So the last reply is what logs.bend says of it (told).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../impl.bend as Sv
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ./before.bend as B
import ./last.bend as Z
import ./logs.bend as Lg
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# Engines
# -------

# the engine st has had some operations and turns, and its book is ds
def Goes(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(), g => Sigma<&2, &2, Tn.Turns(), us => K.P2({st == Op.run(g, n) : En.Engine}, K.P2(La.Kept(n, g, us), {Op.book(g) == ds : Sp.Book()}))>>

def Server.engine(sv: Sv.Server) -> En.Engine:
  match sv:
    case Sv.Server{st, _, _}:
      st

def Turn.engine(t: Sv.Turn, sv: Sv.Server) -> En.Engine:
  Server.engine(Z.Turn.server(t, sv))

def move.goes(+m: Mv.Move, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), +ds: Sp.Book(), kept: La.Kept(n, h, us), eb: {Op.book(Con{Op.Op.move{m}, h}) == ds : Sp.Book()}) -> Goes(Mv.Move.run(m, Op.run(h, n)), n, ds):
  (Con{Op.Op.move{m}, h}, (us, ({==}, (La.a_move_keeps_the_turns(n, h, m, us, kept), eb))))

def same.goes(+n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Op.run(h, n), n, Op.book(h)):
  (h, (us, ({==}, (kept, {==}))))

def load.goes(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Turn.engine(Sv.Server.load(b, Op.run(h, n), rev, ps), sv), n, Sp.Book.loaded(b, Op.book(h))):
  match b:
    case Some{+es}:
      move.goes(Mv.Move.load{es}, n, h, us, es, kept, {==})
    case None{}:
      same.goes(n, h, us, kept)

def upsert.goes(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Turn.engine(Sv.Server.upsert(b, Op.run(h, n), rev, ps), sv), n, Sp.Book.upserted(b, Op.book(h))):
  match b:
    case Some{+es}:
      move.goes(Mv.Move.edit{Sv.Defs.upserts(es)}, n, h, us, Sp.Book.upserted(Some{es}, Op.book(h)), kept,
        Equal.cong(List<&2, Inc.DefDelta>, Sp.Book(), x => Inc.Book.apply_deltas(Op.book(h), x), Sv.Defs.upserts(es), Sp.Book.takes(es), B.takes.is(es)))
    case None{}:
      same.goes(n, h, us, kept)

# a part leaves the engine as it is
def cut.engine(k: Sv.Cut, +st: En.Engine, +rev: U32, +sv: Sv.Server) -> {Turn.engine(Sv.Server.cut(k, st, rev), sv) == st : En.Engine}:
  match k:
    case Sv.Cut{_, Nil{}}:
      {==}
    case Sv.Cut{_, Con{_, _}}:
      {==}

# the server has the engine of the compile
def compiled.engine(c: En.Compiled, +ps: P.Patches(), +rev: U32, +sv: Sv.Server) -> {Turn.engine(Sv.Server.compiled(c, ps, rev), sv) == Lg.Compiled.engine(c) : En.Engine}:
  match c:
    case En.Compiled{+qs, +st, _}:
      cut.engine(Sv.Patches.cut(List.append(&2, Lk.Patch, ps, qs), Sv.Reply.room(), Nil{}), st, rev, sv)

def compiled.goes(c: En.Compiled, +n: Op.Seed, +h: Op.Ops(), +w: P.Pieces(), good: Lc.Good(c, n, h, Op.book(h), w)) -> Goes(Lg.Compiled.engine(c), n, Op.book(h)):
  match c:
    case En.Compiled{_, +st, _}:
      (_, x0) = good
      (+g, x1) = x0
      (+us, x2) = x1
      (_, x3) = x2
      (+e1, x4) = x3
      (+ek, x5) = x4
      (_, k) = x5
      (g, (us, (e1, (k, ek))))

# Requests
# --------

# FACT: any command but a halt
def step.goes(k: Sv.Cmd, +rev: U32, +ps: P.Patches(), +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), +room: Lc.Room(n), +kept: La.Kept(n, h, us), no: F(Sp.Cmd.is_halt(k))) ->
  Goes(Turn.engine(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k), Sv.Server{Op.run(h, n), rev, ps}), n, Sp.Cmd.book(k, Op.book(h))):
  match k:
    case Sv.Cmd.load{+p}:
      %Ss.share.same(Bk.Book.read(p)) : Goes(Turn.engine(Sv.Server.load(Sh.Read.share(Bk.Book.read(p)), Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}), n, Sp.Book.loaded(_, Op.book(h)))
      load.goes(Sh.Read.share(Bk.Book.read(p)), rev, ps, Sv.Server{Op.run(h, n), rev, ps}, n, h, us, kept)
    case Sv.Cmd.upsert{+p}:
      %Ss.share.same(Bk.Book.read(p)) : Goes(Turn.engine(Sv.Server.upsert(Sh.Read.share(Bk.Book.read(p)), Op.run(h, n), rev, ps), Sv.Server{Op.run(h, n), rev, ps}), n, Sp.Book.upserted(_, Op.book(h)))
      upsert.goes(Sh.Read.share(Bk.Book.read(p)), rev, ps, Sv.Server{Op.run(h, n), rev, ps}, n, h, us, kept)
    case Sv.Cmd.remove{+k0}:
      move.goes(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, n, h, us, Inc.Book.apply_deltas(Op.book(h), [Inc.DefDelta.remove{k0}]), kept, {==})
    case Sv.Cmd.compile{}:
      %Equal.sym(En.Engine, Turn.engine(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Sv.Server{Op.run(h, n), rev, ps}), Lg.Compiled.engine(En.Engine.compile(Op.run(h, n))), compiled.engine(En.Engine.compile(Op.run(h, n)), ps, rev, Sv.Server{Op.run(h, n), rev, ps})) : Goes(_, n, Op.book(h))
      compiled.goes(En.Engine.compile(Op.run(h, n)), n, h, Tn.Turns.pieces(us, Nil{}), Lc.compile.good(n, h, Op.book(h), us, Nil{}, room, Ls.same.refl(Op.book(h)), kept))
    case Sv.Cmd.next{}:
      %Equal.sym(En.Engine, Turn.engine(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev), Sv.Server{Op.run(h, n), rev, ps}), Op.run(h, n), cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev, Sv.Server{Op.run(h, n), rev, ps})) : Goes(_, n, Op.book(h))
      same.goes(n, h, us, kept)
    case Sv.Cmd.log{_, _}:
      same.goes(n, h, us, kept)
    case Sv.Cmd.work{}:
      same.goes(n, h, us, kept)
    case Sv.Cmd.halt{}:
      K.ft(Goes(Op.run(h, n), n, Op.book(h)), no)
    case Sv.Cmd.bad{}:
      same.goes(n, h, us, kept)

# the same for any server. k: the command
def server.goes(sv: Sv.Server, +k: Sv.Cmd, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), no: F(Sp.Cmd.is_halt(k))) -> Goes(Turn.engine(Sv.Server.step(sv, k), sv), n, Sp.Cmd.book(k, ds)):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (e, z) = y
      (+kept, eb) = z
      %eb : Goes(Turn.engine(Sv.Server.step(Sv.Server{st, rev, ps}, k), Sv.Server{st, rev, ps}), n, Sp.Cmd.book(k, _))
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Goes(Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, k), Sv.Server{_, rev, ps}), n, Sp.Cmd.book(k, Op.book(h)))
      step.goes(k, rev, ps, n, h, us, room, kept, no)

# FACT: any requests but a halt
def run.goes(xs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), +on: F(Sp.Requests.have_halt(xs))) -> Goes(Server.engine(Z.Run(xs, sv)), n, Sp.Requests.book(xs, ds)):
  match xs:
    case Nil{}:
      g
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      run.goes(rest, Z.Turn.server(Sv.Server.step(sv, k), sv), n, Sp.Cmd.book(k, ds), room, server.goes(sv, k, n, ds, room, g, A.or.no.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)), A.or.no.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on))

# FACT: a compile makes the program
def compile.done(sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), g: Goes(Server.engine(sv), n, ds)) -> Lg.Has(Turn.engine(Sv.Server.step(sv, Sv.Cmd.compile{}), sv), n, ds):
  match sv:
    case Sv.Server{+st, +rev, +ps}:
      (+h, x) = g
      (+us, y) = x
      (e, z) = y
      (+kept, eb) = z
      %Equal.sym(En.Engine, Turn.engine(Sv.Server.compiled(En.Engine.compile(st), ps, rev), Sv.Server{st, rev, ps}), Lg.Compiled.engine(En.Engine.compile(st)), compiled.engine(En.Engine.compile(st), ps, rev, Sv.Server{st, rev, ps})) : Lg.Has(_, n, ds)
      %eb : Lg.Has(Lg.Compiled.engine(En.Engine.compile(st)), n, _)
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Lg.Has(Lg.Compiled.engine(En.Engine.compile(_)), n, Op.book(h))
      Lg.compile.has(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept)

def step.quiet(sv: Sv.Server, k: Sv.Cmd, only: {Sp.Cmd.is_quiet(k) == True{} : Bool}) -> {Turn.engine(Sv.Server.step(sv, k), sv) == Server.engine(sv) : En.Engine}:
  match sv k:
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.next{}:
      cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev, Sv.Server{st, rev, ps})
    case Sv.Server{_, _, _} Sv.Cmd.log{_, _}:
      {==}
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.load{+p}:
      K.ff({Turn.engine(Sv.Server.step(Sv.Server{st, rev, ps}, Sv.Cmd.load{p}), Sv.Server{st, rev, ps}) == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.upsert{+p}:
      K.ff({Turn.engine(Sv.Server.step(Sv.Server{st, rev, ps}, Sv.Cmd.upsert{p}), Sv.Server{st, rev, ps}) == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.remove{+p}:
      K.ff({Turn.engine(Sv.Server.step(Sv.Server{st, rev, ps}, Sv.Cmd.remove{p}), Sv.Server{st, rev, ps}) == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.compile{}:
      K.ff({Turn.engine(Sv.Server.step(Sv.Server{st, rev, ps}, Sv.Cmd.compile{}), Sv.Server{st, rev, ps}) == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.halt{}:
      K.ff({st == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.work{}:
      K.ff({st == st : En.Engine}, only)
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.bad{}:
      K.ff({st == st : En.Engine}, only)

# FACT: the requests for parts and logs keep the engine
def quiet.engine(qs: A.List.of(), +sv: Sv.Server, +only: {Sp.Requests.are_quiet(qs) == True{} : Bool}) -> {Server.engine(Z.Run(qs, sv)) == Server.engine(sv) : En.Engine}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      +sw = Z.Turn.server(Sv.Server.step(sv, k), sv)
      Equal.trans(En.Engine, Server.engine(Z.Run(rest, sw)), Server.engine(sw), Server.engine(sv), quiet.engine(rest, sw, K.and.r(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)), step.quiet(sv, k, K.and.l(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)))

# they are no halt
def quiet.on(k: Sv.Cmd, only: {Sp.Cmd.is_quiet(k) == True{} : Bool}) -> F(Sp.Cmd.is_halt(k)):
  match k:
    case Sv.Cmd.halt{}:
      K.ff({True{} == False{} : Bool}, only)
    case Sv.Cmd.load{_}:
      {==}
    case Sv.Cmd.upsert{_}:
      {==}
    case Sv.Cmd.remove{_}:
      {==}
    case Sv.Cmd.compile{}:
      {==}
    case Sv.Cmd.next{}:
      {==}
    case Sv.Cmd.log{_, _}:
      {==}
    case Sv.Cmd.work{}:
      {==}
    case Sv.Cmd.bad{}:
      {==}

def or.no(a: Bool, +b: Bool, h: F(a), g: F(b)) -> F(Bool.or(a, b)):
  match a:
    case False{}:
      g
    case True{}:
      h

def quiets.on(qs: A.List.of(), +only: {Sp.Requests.are_quiet(qs) == True{} : Bool}) -> F(Sp.Requests.have_halt(qs)):
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      or.no(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), quiet.on(k, K.and.l(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)), quiets.on(rest, K.and.r(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)))

def app.on(xs: A.List.of(), +ys: A.List.of(), +on: F(Sp.Requests.have_halt(xs)), +more: F(Sp.Requests.have_halt(ys))) -> F(Sp.Requests.have_halt(List.append(&2, Sp.Bytes(), xs, ys))):
  match xs:
    case Nil{}:
      more
    case Con{+q, +rest}:
      +a = Sp.Cmd.is_halt(Sv.Cmd.read(q))
      or.no(a, Sp.Requests.have_halt(List.append(&2, Sp.Bytes(), rest, ys)), A.or.no.l(a, Sp.Requests.have_halt(rest), on), app.on(rest, ys, A.or.no.r(a, Sp.Requests.have_halt(rest), on), more))

def run.app(xs: A.List.of(), +ys: A.List.of(), +sv: Sv.Server) -> {Z.Run(List.append(&2, Sp.Bytes(), xs, ys), sv) == Z.Run(ys, Z.Run(xs, sv)) : Sv.Server}:
  match xs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      run.app(rest, ys, Z.Turn.server(Sv.Server.step(sv, Sv.Cmd.read(q)), sv))

# The last reply
# --------------

def last.con(rs: A.List.of(), +l: Sp.Bytes(), h: {A.some(rs) == True{} : Bool}) -> {Sp.Replies.last(Con{l, rs}) == Sp.Replies.last(rs) : Sp.Bytes()}:
  match rs:
    case Nil{}:
      K.ff({Sp.Replies.last(Con{l, Nil{}}) == Sp.Replies.last(Nil{}) : Sp.Bytes()}, h)
    case Con{_, _}:
      {==}

def answers.some(qs: A.List.of(), t: Nat, +sv: Sv.Server, h: {A.some(qs) == True{} : Bool}) -> {A.some(A.Answers(qs, t, sv)) == True{} : Bool}:
  match qs t:
    case Nil{} _:
      K.ff({A.some(Nil{}) == True{} : Bool}, h)
    case Con{+q, +rest} 0n:
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 0n, sv), Con{Nil{}, A.Empties(rest)}, A.answers.none(q, rest, sv)) : {A.some(_) == True{} : Bool}
      {==}
    case Con{+q, +rest} 1n++m:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, m)}, A.answers.step(q, rest, m, sv)) : {A.some(_) == True{} : Bool}
      {==}

# a turn, and no request after it
def rest.none(t: Sv.Turn, +l: Sp.Bytes(), +m: Nat) -> {Sp.Replies.last(Con{l, A.Turn.rest(t, Nil{}, m)}) == l : Sp.Bytes()}:
  match t:
    case Sv.Turn.halt{_}:
      {==}
    case Sv.Turn.do{_, _}:
      {==}

# FACT: the last one of the replies to xs and q is that of the server after xs to q
def last.reply(xs: A.List.of(), +q: Sp.Bytes(), +t: Nat, +sv: Sv.Server, +on: F(Sp.Requests.have_halt(xs))) ->
  {Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [q]), Nat.add(Z.Len(List.append(&2, Sp.Bytes(), xs, [q])), t), sv)) == C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(q))) : Sp.Bytes()}:
  match xs:
    case Nil{}:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(A.List.of(), A.Answers(Con{q, Nil{}}, 1n+t, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, Nil{}, t)}, A.answers.step(q, Nil{}, t, sv)) : {Sp.Replies.last(_) == C.Turn.bytes(tn) : Sp.Bytes()}
      rest.none(tn, C.Turn.bytes(tn), t)
    case Con{+p, +rest}:
      +k = Sv.Cmd.read(p)
      +tn = Sv.Server.step(sv, k)
      +ys = List.append(&2, Sp.Bytes(), rest, [q])
      +m = Nat.add(Z.Len(ys), t)
      +sw = Z.Turn.server(tn, sv)
      %Equal.sym(A.List.of(), A.Answers(Con{p, ys}, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, ys, m)}, A.answers.step(p, ys, m, sv)) : {Sp.Replies.last(_) == C.Turn.bytes(Sv.Server.step(Z.Run(rest, sw), Sv.Cmd.read(q))) : Sp.Bytes()}
      %Equal.sym(A.List.of(), A.Turn.rest(tn, ys, m), A.Answers(ys, m, sw), Z.rest.on(tn, ys, m, sv, Z.step.on(sv, k, A.or.no.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)))) : {Sp.Replies.last(Con{C.Turn.bytes(tn), _}) == C.Turn.bytes(Sv.Server.step(Z.Run(rest, sw), Sv.Cmd.read(q))) : Sp.Bytes()}
      Equal.trans(Sp.Bytes(), Sp.Replies.last(Con{C.Turn.bytes(tn), A.Answers(ys, m, sw)}), Sp.Replies.last(A.Answers(ys, m, sw)), C.Turn.bytes(Sv.Server.step(Z.Run(rest, sw), Sv.Cmd.read(q))),
        last.con(A.Answers(ys, m, sw), C.Turn.bytes(tn), answers.some(ys, m, sw, Z.some.app(rest, [q], {==}))),
        last.reply(rest, q, t, sw, A.or.no.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)))

# Logs
# ----

def read.log(value: Bool, +k: List<&2, Word(8n)>) -> {Sv.Cmd.read(Sp.Log(value, k)) == Sv.Cmd.log{Sp.Side.of(value), k} : Sv.Cmd}:
  match value:
    case True{}:
      {==}
    case False{}:
      {==}

def side.of(value: Bool) -> {Lg.Side(Sp.Side.of(value)) == True{} : Bool}:
  match value:
    case True{}:
      {==}
    case False{}:
      {==}

# the reply of the server sv to the request
def reply.of(sv: Sv.Server, +s: Nt.Side, +k: List<&2, Word(8n)>) -> {Lg.Says(En.Engine.log(Server.engine(sv), s, k)) == C.Turn.bytes(Sv.Server.step(sv, Sv.Cmd.log{s, k})) : Sp.Bytes()}:
  match sv:
    case Sv.Server{_, _, _}:
      {==}

# one state of the compiler with two names: else the kernel evaluates both
def used.is(+n: Op.Seed, +ds: Sp.Book()) -> {Lg.Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, ds) == Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Bd.Known}:
  {==}

# FACT: the reply of a server that knows the program of the book ds
def told(+sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +value: Bool, +k: List<&2, Word(8n)>, has: Lg.Has(Server.engine(sv), n, ds)) ->
  Sp.Tells(C.Turn.bytes(Sv.Server.step(sv, Sv.Cmd.read(Sp.Log(value, k)))), Op.Seed.runtime(n), Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), ds, Sp.Side.of(value), k):
  +s = Sp.Side.of(value)
  %Equal.sym(Sv.Cmd, Sv.Cmd.read(Sp.Log(value, k)), Sv.Cmd.log{s, k}, read.log(value, k)) : Sp.Tells(C.Turn.bytes(Sv.Server.step(sv, _)), Op.Seed.runtime(n), Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), ds, s, k)
  %reply.of(sv, s, k) : Sp.Tells(_, Op.Seed.runtime(n), Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), ds, s, k)
  %used.is(n, ds) : Sp.Tells(Lg.Says(En.Engine.log(Server.engine(sv), s, k)), Op.Seed.runtime(n), _, ds, s, k)
  Lg.tells(Server.engine(sv), n, ds, s, k, side.of(value), has)

# FACT: any requests but a halt, then C, then requests for parts and logs
def all.done(+before: A.List.of(), +quiet: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), +on: F(Sp.Requests.have_halt(before)), +only: {Sp.Requests.are_quiet(quiet) == True{} : Bool}) ->
  Lg.Has(Server.engine(Z.Run(List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet}), sv)), n, Sp.Requests.book(before, ds)):
  +sw = Z.Run(before, sv)
  %Equal.sym(Sv.Server, Z.Run(List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet}), sv), Z.Run(Con{Sp.Compile(), quiet}, sw), run.app(before, Con{Sp.Compile(), quiet}, sv)) : Lg.Has(Server.engine(_), n, Sp.Requests.book(before, ds))
  %A.read.compile() : Lg.Has(Server.engine(Z.Run(quiet, Z.Turn.server(Sv.Server.step(sw, _), sw))), n, Sp.Requests.book(before, ds))
  %Equal.sym(En.Engine, Server.engine(Z.Run(quiet, Z.Turn.server(Sv.Server.step(sw, Sv.Cmd.compile{}), sw))), Turn.engine(Sv.Server.step(sw, Sv.Cmd.compile{}), sw), quiet.engine(quiet, Z.Turn.server(Sv.Server.step(sw, Sv.Cmd.compile{}), sw), only)) : Lg.Has(_, n, Sp.Requests.book(before, ds))
  compile.done(sw, n, Sp.Requests.book(before, ds), run.goes(before, sv, n, ds, room, g, on))

def log.is(+before: A.List.of(), +quiet: A.List.of(), +value: Bool, +k: List<&2, Word(8n)>) -> {List.append(&2, Sp.Bytes(), List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet}), [Sp.Log(value, k)]) == Sp.Requests.log(before, quiet, value, k) : A.List.of()}:
  K.app.assoc(Sp.Bytes(), before, Con{Sp.Compile(), quiet}, [Sp.Log(value, k)])

# FACT: and then for the log of one side
def all.told(+before: A.List.of(), +quiet: A.List.of(), +t: Nat, +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +value: Bool, +k: List<&2, Word(8n)>, +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), +on: F(Sp.Requests.have_halt(before)), +only: {Sp.Requests.are_quiet(quiet) == True{} : Bool}) ->
  Sp.Tells(Sp.Replies.last(A.Answers(Sp.Requests.log(before, quiet, value, k), Nat.add(Z.Len(Sp.Requests.log(before, quiet, value, k)), t), sv)), Op.Seed.runtime(n), Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), Sp.Requests.book(before, ds)), Sp.Requests.book(before, ds), Sp.Side.of(value), k):
  +xs = List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet})
  +q = Sp.Log(value, k)
  +b = Sp.Requests.book(before, ds)
  +rt = Op.Seed.runtime(n)
  +kn = Sp.Used(rt, Op.Seed.fuel(n), b)
  %log.is(before, quiet, value, k) : Sp.Tells(Sp.Replies.last(A.Answers(_, Nat.add(Z.Len(_), t), sv)), rt, kn, b, Sp.Side.of(value), k)
  %Equal.sym(Sp.Bytes(), Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [q]), Nat.add(Z.Len(List.append(&2, Sp.Bytes(), xs, [q])), t), sv)), C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(q))), last.reply(xs, q, t, sv, app.on(before, Con{Sp.Compile(), quiet}, on, quiets.on(quiet, only)))) : Sp.Tells(_, rt, kn, b, Sp.Side.of(value), k)
  told(Z.Run(xs, sv), n, b, value, k, all.done(before, quiet, sv, n, ds, room, g, on, only))
