# The compile server: a module has a last part
# ============================================
#
# Each part takes a patch at least, when one waits. So after C as many N as there were patches
# are enough (whole.done).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo

# Requests without a halt
# -----------------------

def Turn.server(t: Sv.Turn, sv: Sv.Server) -> Sv.Server:
  match t:
    case Sv.Turn.halt{_}:
      sv
    case Sv.Turn.do{_, next}:
      next

# the server after the requests qs
def Run(qs: A.List.of(), +sv: Sv.Server) -> Sv.Server:
  match qs:
    case Nil{}:
      sv
    case Con{q, rest}:
      Run(rest, Turn.server(Sv.Server.step(sv, Sv.Cmd.read(q)), sv))

def Goes.on(t: Sv.Turn) -> Bool:
  match t:
    case Sv.Turn.halt{_}:
      False{}
    case Sv.Turn.do{_, _}:
      True{}

def cut.on(k: Sv.Cut, +st: En.Engine, +rev: U32) -> K.Yes(Goes.on(Sv.Server.cut(k, st, rev))):
  match k:
    case Sv.Cut{_, Nil{}}:
      {==}
    case Sv.Cut{_, Con{_, _}}:
      {==}

# FACT: only a halt ends the session
def step.on(sv: Sv.Server, c: Sv.Cmd, no: K.No(Sp.Cmd.is_halt(c))) -> K.Yes(Goes.on(Sv.Server.step(sv, c))):
  match sv c:
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.load{+p}:
      {\{Some: _ => {==}; \{None: {==}; \{}}} : @b2: Maybe<Sp.Book()> -> K.Yes(Goes.on(Sv.Server.load(b2, st, rev, ps)))}(Sh.Read.share(Bk.Book.read(p)))
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.upsert{+p}:
      {\{Some: _ => {==}; \{None: {==}; \{}}} : @b3: Maybe<Sp.Book()> -> K.Yes(Goes.on(Sv.Server.upsert(b3, st, rev, ps)))}(Sh.Read.share(Bk.Book.read(p)))
    case Sv.Server{_, _, _} Sv.Cmd.remove{_}:
      {==}
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.compile{}:
      {\{En.Compiled: qs => st2 => _ => cut.on(Sv.Patches.cut(List.append(&2, Lk.Patch, ps, qs), Sv.Reply.room(), Nil{}), st2, rev); \{}} : @c2: En.Compiled -> K.Yes(Goes.on(Sv.Server.compiled(c2, ps, rev)))}(En.Engine.compile(st))
    case Sv.Server{+st, +rev, +ps} Sv.Cmd.next{}:
      cut.on(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev)
    case Sv.Server{_, _, _} Sv.Cmd.log{_, _}:
      {==}
    case Sv.Server{_, _, _} Sv.Cmd.work{}:
      {==}
    case Sv.Server{_, _, _} Sv.Cmd.halt{}:
      K.ft(K.Yes(Goes.on(Sv.Server.step(sv, c))), no)
    case Sv.Server{_, _, _} Sv.Cmd.bad{}:
      {==}

# the replies after a turn that goes on
def rest.on(t: Sv.Turn, +qs: A.List.of(), +m: Nat, +sv: Sv.Server, on: K.Yes(Goes.on(t))) -> {A.Turn.rest(t, qs, m) == A.Answers(qs, m, Turn.server(t, sv)) : A.List.of()}:
  match t:
    case Sv.Turn.halt{_}:
      K.ff({A.Turn.rest(t, qs, m) == A.Answers(qs, m, Turn.server(t, sv)) : A.List.of()}, on)
    case Sv.Turn.do{_, _}:
      {==}

# one reply more before the last ones
def done.con(qs: A.List.of(), t: Nat, +sv: Sv.Server, +l: Sp.Bytes(), h: K.Yes(A.some(qs)), d: K.Yes(Sp.Replies.are_done(A.Answers(qs, t, sv)))) -> K.Yes(Sp.Replies.are_done(Con{l, A.Answers(qs, t, sv)})):
  match qs t:
    case Nil{} _:
      K.ff(K.Yes(Sp.Reply.is_last(l)), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(A.List.of(), A.Answers(qs, 0n, sv), Con{Nil{}, A.Empties(rest)}, A.answers.none(q, rest, sv)) : K.Yes(Sp.Replies.are_done(Con{l, _}))
      (%A.answers.none(q, rest, sv) : K.Yes(Sp.Replies.are_done(_)); d)
    case Con{+q, +rest} 1n++m:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(A.List.of(), A.Answers(qs, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, m)}, A.answers.step(q, rest, m, sv)) : K.Yes(Sp.Replies.are_done(Con{l, _}))
      (%A.answers.step(q, rest, m, sv) : K.Yes(Sp.Replies.are_done(_)); d)

def some.app(xs: A.List.of(), +qs: A.List.of(), h: K.Yes(A.some(qs))) -> K.Yes(A.some(List.append(&2, Sp.Bytes(), xs, qs))):
  match xs:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

# FACT: the replies to the requests xs and then to qs end as those of the server after xs do
def run.done(xs: A.List.of(), +qs: A.List.of(), +t: Nat, +sv: Sv.Server, +more: K.Yes(A.some(qs)), +on: K.No(Sp.Requests.have_halt(xs)), d: K.Yes(Sp.Replies.are_done(A.Answers(qs, Nat.add(Sd.Names.len(qs), t), Run(xs, sv))))) ->
  K.Yes(Sp.Replies.are_done(A.Answers(List.append(&2, Sp.Bytes(), xs, qs), Nat.add(Sd.Names.len(List.append(&2, Sp.Bytes(), xs, qs)), t), sv))):
  match xs:
    case Nil{}:
      d
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(sv, k)
      +ys = List.append(&2, Sp.Bytes(), rest, qs)
      +m = Nat.add(Sd.Names.len(ys), t)
      %Equal.sym(A.List.of(), A.Answers(Con{q, ys}, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, ys, m)}, A.answers.step(q, ys, m, sv)) : K.Yes(Sp.Replies.are_done(_))
      %Equal.sym(A.List.of(), A.Turn.rest(tn, ys, m), A.Answers(ys, m, Turn.server(tn, sv)), rest.on(tn, ys, m, sv, step.on(sv, k, K.or.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)))) : K.Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), _}))
      done.con(ys, m, Turn.server(tn, sv), C.Turn.bytes(tn), some.app(rest, qs, more), run.done(rest, qs, t, Turn.server(tn, sv), more, K.or.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on), d))

def more.same(qs: A.List.of(), +t: Nat, +u: Nat, +sv: Sv.Server) -> {A.Answers(qs, Nat.add(Sd.Names.len(qs), t), sv) == A.Answers(qs, Nat.add(Sd.Names.len(qs), u), sv) : A.List.of()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      -t3 = C.Turn.bytes(tn)
      +a = Nat.add(Sd.Names.len(rest), t)
      -t1 = A.Turn.rest(tn, rest, a)
      +b = Nat.add(Sd.Names.len(rest), u)
      %Equal.sym(A.List.of(), A.Answers(qs, 1n+a, sv), Con{t3, t1}, A.answers.step(q, rest, a, sv)) : {_ == A.Answers(qs, 1n+b, sv) : A.List.of()}
      %Equal.sym(A.List.of(), A.Answers(qs, 1n+b, sv), Con{t3, A.Turn.rest(tn, rest, b)}, A.answers.step(q, rest, b, sv)) : {Con{t3, t1} == _ : A.List.of()}
      Equal.cong(A.List.of(), A.List.of(), x => Con{t3, x}, t1, A.Turn.rest(tn, rest, b), {\{Sv.Turn.halt: _ => {==}; \{Sv.Turn.do: _ => sv2 => more.same(rest, t, u, sv2); \{}}} : @t2: Sv.Turn -> {A.Turn.rest(t2, rest, a) == A.Turn.rest(t2, rest, b) : A.List.of()}}(tn))

# Parts
# -----

def Count(ps: P.Patches()) -> Nat:
  List.length(&2, Lk.Patch, ps)

def Cut.rest(k: Sv.Cut) -> P.Patches():
  match k:
    case Sv.Cut{_, ps}:
      ps

def cut.le(ps: P.Patches(), room: Nat, +r: P.Patches()) -> K.Yes(Nat.is_le(Count(Cut.rest(Sv.Patches.cut(ps, room, r))), Count(ps))):
  match ps room:
    case Nil{} _:
      {==}
    case Con{_, +rest} 0n:
      K.le.refl(1n+Count(rest))
    case Con{+p, +rest} 1n++m:
      K.le.succ(Count(Cut.rest(Sv.Patches.cut(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}))), Count(rest), cut.le(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}))

# FACT: a part takes a patch when there is one
def cut.less(ps: P.Patches(), room: Nat, +k: Nat, pos: K.Yes(Nat.is_lt(0n, room)), h: K.Yes(Nat.is_le(Count(ps), 1n+k))) -> K.Yes(Nat.is_le(Count(Cut.rest(Sv.Patches.cut(ps, room, Nil{}))), k)):
  match ps room:
    case Nil{} _:
      K.le.of_zero(k)
    case Con{_, +rest} 0n:
      K.ff(K.Yes(Nat.is_le(1n+Count(rest), k)), pos)
    case Con{+p, +rest} 1n++m:
      K.le.trans(Count(Cut.rest(Sv.Patches.cut(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, Nil{}}))), Count(rest), k, cut.le(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, Nil{}}), h)

# FACT: a part that leaves nothing is a last one
def cut.end(k: Sv.Cut, +st: En.Engine, +rev: U32) -> K.Yes(Bool.or(Bool.not(C.None.left(Cut.rest(k))), Sp.Reply.is_last(C.Turn.bytes(Sv.Server.cut(k, st, rev))))):
  match k:
    case Sv.Cut{_, Nil{}}:
      {==}
    case Sv.Cut{_, Con{_, _}}:
      {==}

def cut.server(k: Sv.Cut, +st: En.Engine, +rev: U32, +qs: A.List.of(), +m: Nat) -> {A.Turn.rest(Sv.Server.cut(k, st, rev), qs, m) == A.Answers(qs, m, Sv.Server{st, rev, Cut.rest(k)}) : A.List.of()}:
  match k:
    case Sv.Cut{_, Nil{}}:
      {==}
    case Sv.Cut{_, Con{_, _}}:
      {==}

def Nexts(m: Nat) -> A.List.of():
  List.replicate(Sp.Bytes(), m, Sp.Next())

# FACT: as many N as patches wait. l: the reply before them
def parts.done(m: Nat, +t: Nat, +st: En.Engine, +rev: U32, +ps: P.Patches(), +l: Sp.Bytes(), +h: K.Yes(Nat.is_le(Count(ps), m)), +z: K.Yes(Bool.or(Bool.not(C.None.left(ps)), Sp.Reply.is_last(l)))) ->
  K.Yes(Sp.Replies.are_done(Con{l, A.Answers(Nexts(m), Nat.add(Sd.Names.len(Nexts(m)), t), Sv.Server{st, rev, ps})})):
  match m:
    case 0n:
      match ps:
        case Nil{}:
          z
        case Con{_, _}:
          K.ff(K.Yes(Sp.Reply.is_last(l)), h)
    case 1n++k:
      +t2: Sv.Server = Sv.Server{st, rev, ps}
      +c = Sv.Patches.cut(ps, Sv.Reply.room(), Nil{})
      +tn = Sv.Server.cut(c, st, rev)
      +n = Nat.add(Sd.Names.len(Nexts(k)), t)
      -t1 = A.Answers(Con{Sp.Next(), Nexts(k)}, 1n+n, t2)
      %Equal.sym(A.List.of(), t1, Con{C.Turn.bytes(tn), A.Turn.rest(tn, Nexts(k), n)}, (%{{==} : {Sv.Cmd.read(Sp.Next()) == Sv.Cmd.next{} : Sv.Cmd}} : {t1 == Con{C.Turn.bytes(Sv.Server.step(t2, _)), A.Turn.rest(Sv.Server.step(t2, _), Nexts(k), n)} : A.List.of()}; A.answers.step(Sp.Next(), Nexts(k), n, t2))) : K.Yes(Sp.Replies.are_done(Con{l, _}))
      %Equal.sym(A.List.of(), A.Turn.rest(tn, Nexts(k), n), A.Answers(Nexts(k), n, Sv.Server{st, rev, Cut.rest(c)}), cut.server(c, st, rev, Nexts(k), n)) : K.Yes(Sp.Replies.are_done(Con{l, Con{C.Turn.bytes(tn), _}}))
      parts.done(k, t, st, rev, Cut.rest(c), C.Turn.bytes(tn), cut.less(ps, Sv.Reply.room(), k, {==}, h), cut.end(c, st, rev))

# the patches that wait after the compile c
def Behind(ps: P.Patches(), c: En.Compiled) -> P.Patches():
  match c:
    case En.Compiled{qs, _, _}:
      List.append(&2, Lk.Patch, ps, qs)

# how many N are enough for the server sv
def More(sv: Sv.Server) -> Nat:
  match sv:
    case Sv.Server{st, _, ps}:
      Count(Behind(ps, En.Engine.compile(st)))

# FACT: any requests but a halt, then C and so many N
def ends(+xs: A.List.of(), +t: Nat, +sv: Sv.Server, +on: K.No(Sp.Requests.have_halt(xs))) ->
  K.Yes(Sp.Replies.are_done(A.Answers(Sp.Requests.whole(xs, More(Run(xs, sv))), Nat.add(Sd.Names.len(Sp.Requests.whole(xs, More(Run(xs, sv)))), t), sv))):
  run.done(xs, Con{Sp.Compile(), Nexts(More(Run(xs, sv)))}, t, sv, {==}, on, {\{Sv.Server: +st => +rev => +ps => (+c = En.Engine.compile(st); +m = Count(Behind(ps, c)); +n = Nat.add(Sd.Names.len(Nexts(m)), t); %Equal.sym(A.List.of(), A.Answers(Con{Sp.Compile(), Nexts(m)}, 1n+n, Sv.Server{st, rev, ps}), Con{C.Turn.bytes(Sv.Server.compiled(c, ps, rev)), A.Turn.rest(Sv.Server.compiled(c, ps, rev), Nexts(m), n)}, A.compile.step(Nexts(m), n, st, rev, ps)) : K.Yes(Sp.Replies.are_done(_)); {\{En.Compiled: qs => +st2 => _ => (+as = List.append(&2, Lk.Patch, ps, qs); +k = Sv.Patches.cut(as, Sv.Reply.room(), Nil{}); +m2 = Count(as); +n2 = Nat.add(Sd.Names.len(Nexts(m2)), t); +tn = Sv.Server.cut(k, st2, rev); %Equal.sym(A.List.of(), A.Turn.rest(tn, Nexts(m2), n2), A.Answers(Nexts(m2), n2, Sv.Server{st2, rev, Cut.rest(k)}), cut.server(k, st2, rev, Nexts(m2), n2)) : K.Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), _})); parts.done(m2, t, st2, rev, Cut.rest(k), C.Turn.bytes(tn), cut.le(as, Sv.Reply.room(), Nil{}), cut.end(k, st2, rev))); \{}} : @c2: En.Compiled -> K.Yes(Sp.Replies.are_done(Con{C.Turn.bytes(Sv.Server.compiled(c2, ps, rev)), A.Turn.rest(Sv.Server.compiled(c2, ps, rev), Nexts(Count(Behind(ps, c2))), Nat.add(Sd.Names.len(Nexts(Count(Behind(ps, c2)))), t))}))}(c)); \{}} : @sv2: Sv.Server -> K.Yes(Sp.Replies.are_done(A.Answers(Con{Sp.Compile(), Nexts(More(sv2))}, Nat.add(Sd.Names.len(Con{Sp.Compile(), Nexts(More(sv2))}), t), sv2)))}(Run(xs, sv)))

