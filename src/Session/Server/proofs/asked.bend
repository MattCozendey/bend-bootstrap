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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Incremental/Engine/proofs/session.bend as Ses
import ../../../Incremental/Engine/proofs/prog_held.bend as Pro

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

def same.goes(+n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Op.run(h, n), n, Op.book(h)):
  (h, (us, ({==}, (kept, {==}))))

def compiled.goes(c: En.Compiled, +n: Op.Seed, +h: Op.Ops(), +w: P.Pieces(), good: Lc.Good(c, n, h, Op.book(h), w)) -> Goes(Lg.Compiled.engine(c), n, Op.book(h)):
  match c:
    case En.Compiled{_, _, _}:
      (_, x0) = good
      (+g, x1) = x0
      (+us, x2) = x1
      (_, x3) = x2
      (+e1, x4) = x3
      (+ek, x5) = x4
      (_, k) = x5
      (g, (us, (e1, (k, ek))))

def upsert.goes(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Turn.engine(Sv.Server.upsert(b, Op.run(h, n), rev, ps), sv), n, Sp.Book.upserted(b, Op.book(h))):
  match b:
    case Some{+es}:
      move.goes(Mv.Move.edit{Sv.Defs.upserts(es)}, n, h, us, Sp.Book.upserted(b, Op.book(h)), kept,
        Equal.cong(List<&2, Inc.DefDelta>, Sp.Book(), x => Inc.Book.apply_deltas(Op.book(h), x), Sv.Defs.upserts(es), Sp.Book.takes(es), B.takes.is(es)))
    case None{}:
      same.goes(n, h, us, kept)

def load.goes(b: Maybe<Sp.Book()>, +rev: U32, +ps: P.Patches(), +sv: Sv.Server, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), kept: La.Kept(n, h, us)) -> Goes(Turn.engine(Sv.Server.load(b, Op.run(h, n), rev, ps), sv), n, Sp.Book.loaded(b, Op.book(h))):
  match b:
    case Some{+es}:
      move.goes(Mv.Move.load{es}, n, h, us, es, kept, {==})
    case None{}:
      same.goes(n, h, us, kept)
def F(b: Bool) -> Data:
  {b == False{} : Bool}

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
      %eb : Goes(Turn.engine(Sv.Server.step(sv, k), sv), n, Sp.Cmd.book(k, _))
      %Equal.sym(En.Engine, st, Op.run(h, n), e) : Goes(Turn.engine(Sv.Server.step(Sv.Server{_, rev, ps}, k), Sv.Server{_, rev, ps}), n, Sp.Cmd.book(k, Op.book(h)))
      step.goes(k, rev, ps, n, h, us, room, kept, no)

# FACT: any requests but a halt
def run.goes(xs: A.List.of(), +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), +on: K.No(Sp.Requests.have_halt(xs))) -> Goes(Server.engine(Z.Run(xs, sv)), n, Sp.Requests.book(xs, ds)):
  match xs:
    case Nil{}:
      g
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      run.goes(rest, Z.Turn.server(Sv.Server.step(sv, k), sv), n, Sp.Cmd.book(k, ds), room, server.goes(sv, k, n, ds, room, g, K.or.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)), K.or.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on))

def step.quiet(sv: Sv.Server, k: Sv.Cmd, only: K.Yes(Sp.Cmd.is_quiet(k))) -> {Turn.engine(Sv.Server.step(sv, k), sv) == Server.engine(sv) : En.Engine}:
  match sv k:
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.next{}:
      cut.engine(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev, sv)
    case Sv.Server{_, _, _} Sv.Cmd.log{_, _}:
      {==}
    case Sv.Server{+st, _, _} Sv.Cmd.load{_}:
      K.ff({Turn.engine(Sv.Server.step(sv, k), sv) == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.upsert{_}:
      K.ff({Turn.engine(Sv.Server.step(sv, k), sv) == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.remove{_}:
      K.ff({Turn.engine(Sv.Server.step(sv, k), sv) == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.compile{}:
      K.ff({Turn.engine(Sv.Server.step(sv, k), sv) == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.halt{}:
      K.ff({st == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.work{}:
      K.ff({st == st : En.Engine}, only)
    case Sv.Server{+st, _, _} Sv.Cmd.bad{}:
      K.ff({st == st : En.Engine}, only)

# FACT: the requests for parts and logs keep the engine
def quiet.engine(qs: A.List.of(), +sv: Sv.Server, +only: K.Yes(Sp.Requests.are_quiet(qs))) -> {Server.engine(Z.Run(qs, sv)) == Server.engine(sv) : En.Engine}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      +sw = Z.Turn.server(Sv.Server.step(sv, k), sv)
      %step.quiet(sv, k, K.and.l(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)) : {Server.engine(Z.Run(rest, sw)) == _ : En.Engine}
      quiet.engine(rest, sw, K.and.r(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only))

def quiets.on(qs: A.List.of(), +only: K.Yes(Sp.Requests.are_quiet(qs))) -> K.No(Sp.Requests.have_halt(qs)):
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      Bo.or.no(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), {\{Sv.Cmd.halt: only2 => K.ff(K.No(True{}), only2); \{Sv.Cmd.load: _ => only2 => {==}; \{Sv.Cmd.upsert: _ => only2 => {==}; \{Sv.Cmd.remove: _ => only2 => {==}; \{Sv.Cmd.compile: only2 => {==}; \{Sv.Cmd.next: only2 => {==}; \{Sv.Cmd.log: _ => _ => only2 => {==}; \{Sv.Cmd.work: only2 => {==}; \{Sv.Cmd.bad: only2 => {==}; \{}}}}}}}}}} : @k2: Sv.Cmd -> @only2: K.Yes(Sp.Cmd.is_quiet(k2)) -> K.No(Sp.Cmd.is_halt(k2))}(k, K.and.l(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)), quiets.on(rest, K.and.r(Sp.Cmd.is_quiet(k), Sp.Requests.are_quiet(rest), only)))

def app.on(xs: A.List.of(), +ys: A.List.of(), +on: K.No(Sp.Requests.have_halt(xs)), +more: K.No(Sp.Requests.have_halt(ys))) -> K.No(Sp.Requests.have_halt(List.append(&2, Sp.Bytes(), xs, ys))):
  match xs:
    case Nil{}:
      more
    case Con{+q, +rest}:
      +a = Sp.Cmd.is_halt(Sv.Cmd.read(q))
      Bo.or.no(a, Sp.Requests.have_halt(List.append(&2, Sp.Bytes(), rest, ys)), K.or.l(a, Sp.Requests.have_halt(rest), on), app.on(rest, ys, K.or.r(a, Sp.Requests.have_halt(rest), on), more))

def run.app(xs: A.List.of(), +ys: A.List.of(), +sv: Sv.Server) -> {Z.Run(List.append(&2, Sp.Bytes(), xs, ys), sv) == Z.Run(ys, Z.Run(xs, sv)) : Sv.Server}:
  match xs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      run.app(rest, ys, Z.Turn.server(Sv.Server.step(sv, Sv.Cmd.read(q)), sv))

# FACT: the last one of the replies to xs and q is that of the server after xs to q
def last.reply(xs: A.List.of(), +q: Sp.Bytes(), +t: Nat, +sv: Sv.Server, +on: K.No(Sp.Requests.have_halt(xs))) ->
  {Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [q]), Nat.add(Sd.Names.len(List.append(&2, Sp.Bytes(), xs, [q])), t), sv)) == C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(q))) : Sp.Bytes()}:
  match xs:
    case Nil{}:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      -t1 = C.Turn.bytes(tn)
      %Equal.sym(A.List.of(), A.Answers(Con{q, xs}, 1n+t, sv), Con{t1, A.Turn.rest(tn, xs, t)}, A.answers.step(q, xs, t, sv)) : {Sp.Replies.last(_) == t1 : Sp.Bytes()}
      {\{Sv.Turn.halt: _ => {==}; \{Sv.Turn.do: _ => _ => {==}; \{}}} : @t3: Sv.Turn -> {Sp.Replies.last(Con{t1, A.Turn.rest(t3, Nil{}, t)}) == t1 : Sp.Bytes()}}(tn)
    case Con{+p, +rest}:
      +k = Sv.Cmd.read(p)
      +tn = Sv.Server.step(sv, k)
      -t5 = C.Turn.bytes(tn)
      +ys = List.append(&2, Sp.Bytes(), rest, [q])
      +m = Nat.add(Sd.Names.len(ys), t)
      +sw = Z.Turn.server(tn, sv)
      -t4 = C.Turn.bytes(Sv.Server.step(Z.Run(rest, sw), Sv.Cmd.read(q)))
      %Equal.sym(A.List.of(), A.Answers(Con{p, ys}, 1n+m, sv), Con{t5, A.Turn.rest(tn, ys, m)}, A.answers.step(p, ys, m, sv)) : {Sp.Replies.last(_) == t4 : Sp.Bytes()}
      %Equal.sym(A.List.of(), A.Turn.rest(tn, ys, m), A.Answers(ys, m, sw), Z.rest.on(tn, ys, m, sv, Z.step.on(sv, k, K.or.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)))) : {Sp.Replies.last(Con{t5, _}) == t4 : Sp.Bytes()}
      %last.reply(rest, q, t, sw, K.or.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)) : {Sp.Replies.last(Con{t5, A.Answers(ys, m, sw)}) == _ : Sp.Bytes()}
      {\{Nil: h2 => K.ff({Sp.Replies.last(Con{t5, Nil{}}) == Sp.Replies.last(Nil{}) : Sp.Bytes()}, h2); \{Con: _ => _ => h2 => {==}; \{}}} : @rs2: A.List.of() -> @h2: K.Yes(A.some(rs2)) -> {Sp.Replies.last(Con{t5, rs2}) == Sp.Replies.last(rs2) : Sp.Bytes()}}(A.Answers(ys, m, sw), {\{Nil: _ => h3 => K.ff(K.Yes(A.some(Nil{})), h3); \{Con: +q2 => +rest2 => \{Zero: h3 => (%Equal.sym(A.List.of(), A.Answers(Con{q2, rest2}, 0n, sw), Con{Nil{}, A.Empties(rest2)}, A.answers.none(q2, rest2, sw)) : K.Yes(A.some(_)); {==}); \{Succ: +m2 => h3 => (+tn2 = Sv.Server.step(sw, Sv.Cmd.read(q2)); %Equal.sym(A.List.of(), A.Answers(Con{q2, rest2}, 1n+m2, sw), Con{C.Turn.bytes(tn2), A.Turn.rest(tn2, rest2, m2)}, A.answers.step(q2, rest2, m2, sw)) : K.Yes(A.some(_)); {==}); \{}}}; \{}}} : @qs2: A.List.of() -> @t2: Nat -> @h3: K.Yes(A.some(qs2)) -> K.Yes(A.some(A.Answers(qs2, t2, sw)))}(ys, m, Z.some.app(rest, [q], {==})))

# FACT: and then for the log of one side
def all.told(+before: A.List.of(), +quiet: A.List.of(), +t: Nat, +sv: Sv.Server, +n: Op.Seed, +ds: Sp.Book(), +value: Bool, +k: List<&2, Word(8n)>, +room: Lc.Room(n), g: Goes(Server.engine(sv), n, ds), +on: K.No(Sp.Requests.have_halt(before)), +only: K.Yes(Sp.Requests.are_quiet(quiet))) ->
  Sp.Tells(Sp.Replies.last(A.Answers(Sp.Requests.log(before, quiet, value, k), Nat.add(Sd.Names.len(Sp.Requests.log(before, quiet, value, k)), t), sv)), Op.Seed.runtime(n), Sp.Used(Op.Seed.runtime(n), Op.Seed.fuel(n), Sp.Requests.book(before, ds)), Sp.Requests.book(before, ds), Sp.Side.of(value), k):
  +t2 = Op.Seed.runtime(n)
  +t1 = Sp.Requests.book(before, ds)
  +xs = List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet})
  +q = Sp.Log(value, k)
  +b = t1
  -t4 = Sp.Used(t2, Op.Seed.fuel(n), b)
  +rt = t2
  +kn = Sp.Used(rt, Op.Seed.fuel(n), b)
  %K.app.assoc(Sp.Bytes(), before, Con{Sp.Compile(), quiet}, [Sp.Log(value, k)]) : Sp.Tells(Sp.Replies.last(A.Answers(_, Nat.add(Sd.Names.len(_), t), sv)), rt, kn, b, Sp.Side.of(value), k)
  %Equal.sym(Sp.Bytes(), Sp.Replies.last(A.Answers(List.append(&2, Sp.Bytes(), xs, [q]), Nat.add(Sd.Names.len(List.append(&2, Sp.Bytes(), xs, [q])), t), sv)), C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), Sv.Cmd.read(q))), last.reply(xs, q, t, sv, app.on(before, Con{Sp.Compile(), quiet}, on, quiets.on(quiet, only)))) : Sp.Tells(_, rt, kn, b, Sp.Side.of(value), k)
  +s = Sp.Side.of(value)
  %Equal.sym(Sv.Cmd, Sv.Cmd.read(Sp.Log(value, k)), Sv.Cmd.log{s, k}, By.bool(value, value2 => {Sv.Cmd.read(Sp.Log(value2, k)) == Sv.Cmd.log{Sp.Side.of(value2), k} : Sv.Cmd}, {==}, {==})) : Sp.Tells(C.Turn.bytes(Sv.Server.step(Z.Run(xs, sv), _)), t2, t4, b, s, k)
  %{\{Sv.Server: _ => _ => _ => {==}; \{}} : @sv2: Sv.Server -> {Lg.Says(En.Engine.log(Server.engine(sv2), s, k)) == C.Turn.bytes(Sv.Server.step(sv2, Sv.Cmd.log{s, k})) : Sp.Bytes()}}(Z.Run(xs, sv)) : Sp.Tells(_, t2, t4, b, s, k)
  %{{==} : {Lg.Kn(Maybe.is_some(&2, Sp.Bytes(), Op.module.runtime(n, b)), n, b) == t4 : Bd.Known}} : Sp.Tells(Lg.Says(En.Engine.log(Server.engine(Z.Run(xs, sv)), s, k)), t2, _, b, s, k)
  Lg.tells(Server.engine(Z.Run(xs, sv)), n, b, s, k, By.bool(value, value3 => K.Yes(Lg.Side(Sp.Side.of(value3))), {==}, {==}), (+sw = Z.Run(before, sv); +t3 = Sv.Server.step(sw, Sv.Cmd.compile{}); %Equal.sym(Sv.Server, Z.Run(List.append(&2, Sp.Bytes(), before, Con{Sp.Compile(), quiet}), sv), Z.Run(Con{Sp.Compile(), quiet}, sw), run.app(before, Con{Sp.Compile(), quiet}, sv)) : Lg.Has(Server.engine(_), n, t1); %A.read.compile() : Lg.Has(Server.engine(Z.Run(quiet, Z.Turn.server(Sv.Server.step(sw, _), sw))), n, t1); %Equal.sym(En.Engine, Server.engine(Z.Run(quiet, Z.Turn.server(t3, sw))), Turn.engine(t3, sw), quiet.engine(quiet, Z.Turn.server(t3, sw), only)) : Lg.Has(_, n, t1); {\{Sv.Server: +st => +rev => +ps => (+t5 = En.Engine.compile(st); \{Tuple: +h => \{Tuple: us => \{Tuple: e => \{Tuple: kept => eb => (%Equal.sym(En.Engine, Turn.engine(Sv.Server.compiled(t5, ps, rev), Sv.Server{st, rev, ps}), Lg.Compiled.engine(t5), compiled.engine(t5, ps, rev, Sv.Server{st, rev, ps})) : Lg.Has(_, n, t1); %eb : Lg.Has(Lg.Compiled.engine(t5), n, _); %Equal.sym(En.Engine, st, Op.run(h, n), e) : Lg.Has(Lg.Compiled.engine(En.Engine.compile(_)), n, Op.book(h)); Lg.compile.has(n, h, Op.book(h), us, Ls.same.refl(Op.book(h)), kept)); \{}}; \{}}; \{}}; \{}}); \{}} : @sv22: Sv.Server -> @g2: Goes(Server.engine(sv22), n, t1) -> Lg.Has(Turn.engine(Sv.Server.step(sv22, Sv.Cmd.compile{}), sv22), n, t1)}(sw, run.goes(before, sv, n, ds, room, g, on))))
