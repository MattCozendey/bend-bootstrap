# The compile server: a module has a last part
# ============================================
#
# Each part takes a patch at least, when one waits. So after C as many N as there were patches
# are enough (whole.done).

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../core.bend as Sc
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A

def Yes(b: Bool) -> Data: {b == True{} : Bool}

# Requests without a halt
# -----------------------

def Turn.server(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, sv: Sc.Server<En.Engine, Lk.Patch>) -> Sc.Server<En.Engine, Lk.Patch>:
  match t:
    case Sc.Turn.halt{_}: sv
    case Sc.Turn.do{_, next}: next

# the server after the requests qs
def Run(qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>) -> Sc.Server<En.Engine, Lk.Patch>:
  match qs:
    case Nil{}: sv
    case Con{q, rest}: Run(rest, Turn.server(Sv.Server.step(sv, Sv.Cmd.read(q)), sv))

def Goes.on(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>) -> Bool:
  match t:
    case Sc.Turn.halt{_}: False{}
    case Sc.Turn.do{_, _}: True{}

def cut.on(k: Sc.Cut<Lk.Patch>, +st: En.Engine, +rev: U32) -> Yes(Goes.on(Sv.Server.cut(k, st, rev))):
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def compiled.on(c: En.Compiled, +ps: P.Pending(), +rev: U32) -> Yes(Goes.on(Sv.Server.compiled(c, ps, rev))):
  match c:
    case En.Compiled{+qs, +st, _}: cut.on(Sv.Patches.cut(Sv.Patches.enqueue(ps, qs), Sv.Reply.room(), Nil{}), st, rev)

def load.on(b: Maybe<Sp.Book()>, +st: En.Engine, +rev: U32, +ps: P.Pending()) -> Yes(Goes.on(Sv.Server.load(b, st, rev, ps))):
  match b:
    case Some{_}: {==}
    case None{}: {==}

def upsert.on(b: Maybe<Sp.Book()>, +st: En.Engine, +rev: U32, +ps: P.Pending()) -> Yes(Goes.on(Sv.Server.upsert(b, st, rev, ps))):
  match b:
    case Some{_}: {==}
    case None{}: {==}

# FACT: only a halt ends the session
def step.on(sv: Sc.Server<En.Engine, Lk.Patch>, c: Sc.Cmd, no: {Sp.Cmd.is_halt(c) == False{} : Bool}) -> Yes(Goes.on(Sv.Server.step(sv, c))):
  match sv c:
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.load{+p}: load.on(Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.upsert{+p}: upsert.on(Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Sc.Server{_, _, _} Sc.Cmd.remove{_}: {==}
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.compile{}: compiled.on(En.Engine.compile(st), ps, rev)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.next{}: cut.on(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev)
    case Sc.Server{_, _, _} Sc.Cmd.log{_, _}: {==}
    case Sc.Server{_, _, _} Sc.Cmd.work{}: {==}
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.halt{}: K.ft(Yes(Goes.on(Sv.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.halt{}))), no)
    case Sc.Server{_, _, _} Sc.Cmd.bad{}: {==}

# the replies after a turn that goes on
def rest.on(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +m: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, on: Yes(Goes.on(t))) -> {A.Turn.rest(t, qs, m) == A.Answers(qs, m, Turn.server(t, sv)) : A.List.of()}:
  match t:
    case Sc.Turn.halt{+r}: K.ff({A.Turn.rest(Sc.Turn.halt{r}, qs, m) == A.Answers(qs, m, Turn.server(Sc.Turn.halt{r}, sv)) : A.List.of()}, on)
    case Sc.Turn.do{_, _}: {==}

def Len(qs: A.List.of()) -> Nat: List.length(&2, Sp.Bytes(), qs)

# one reply more before the last ones
def done.con(qs: A.List.of(), t: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, +l: Sp.Bytes(), h: {A.some(qs) == True{} : Bool}, d: Yes(Sp.Replies.are_done(A.Answers(qs, t, sv)))) -> Yes(Sp.Replies.are_done(Con{l, A.Answers(qs, t, sv)})):
  match qs t:
    case Nil{} _: K.ff(Yes(Sp.Reply.is_last(l)), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 0n, sv), Con{Nil{}, A.Empties(rest)}, A.answers.none(q, rest, sv)) : Yes(Sp.Replies.are_done(Con{l, _}))
      (%A.answers.none(q, rest, sv) : Yes(Sp.Replies.are_done(_)); d)
    case Con{+q, +rest} 1n++m:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, m)}, A.answers.step(q, rest, m, sv)) : Yes(Sp.Replies.are_done(Con{l, _}))
      (%A.answers.step(q, rest, m, sv) : Yes(Sp.Replies.are_done(_)); d)

def some.app(xs: A.List.of(), +qs: A.List.of(), h: {A.some(qs) == True{} : Bool}) -> {A.some(List.append(&2, Sp.Bytes(), xs, qs)) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{_, _}: {==}

# FACT: the replies to the requests xs and then to qs end as those of the server after xs do
def run.done(xs: A.List.of(), +qs: A.List.of(), +t: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, +more: {A.some(qs) == True{} : Bool}, +on: {Sp.Requests.have_halt(xs) == False{} : Bool}, d: Yes(Sp.Replies.are_done(A.Answers(qs, Nat.add(Len(qs), t), Run(xs, sv))))) ->
  Yes(Sp.Replies.are_done(A.Answers(List.append(&2, Sp.Bytes(), xs, qs), Nat.add(Len(List.append(&2, Sp.Bytes(), xs, qs)), t), sv))):
  match xs:
    case Nil{}: d
    case Con{+q, +rest}:
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(sv, k)
      +ys = List.append(&2, Sp.Bytes(), rest, qs)
      +m = Nat.add(Len(ys), t)
      %Equal.sym(A.List.of(), A.Answers(Con{q, ys}, 1n+m, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, ys, m)}, A.answers.step(q, ys, m, sv)) : Yes(Sp.Replies.are_done(_))
      %Equal.sym(A.List.of(), A.Turn.rest(tn, ys, m), A.Answers(ys, m, Turn.server(tn, sv)), rest.on(tn, ys, m, sv, step.on(sv, k, Bo.or.f.l(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on)))) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), _}))
      done.con(ys, m, Turn.server(tn, sv), C.Turn.bytes(tn), some.app(rest, qs, more), run.done(rest, qs, t, Turn.server(tn, sv), more, Bo.or.f.r(Sp.Cmd.is_halt(k), Sp.Requests.have_halt(rest), on), d))

# FACT: a server that takes more requests answers these the same
def more.if(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +a: Nat, +b: Nat, go: @+sv: Sc.Server<En.Engine, Lk.Patch> -> {A.Answers(qs, a, sv) == A.Answers(qs, b, sv) : A.List.of()}) -> {A.Turn.rest(t, qs, a) == A.Turn.rest(t, qs, b) : A.List.of()}:
  match t:
    case Sc.Turn.halt{_}: {==}
    case Sc.Turn.do{_, +sv}: go(sv)

def more.same(qs: A.List.of(), +t: Nat, +u: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>) -> {A.Answers(qs, Nat.add(Len(qs), t), sv) == A.Answers(qs, Nat.add(Len(qs), u), sv) : A.List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      +a = Nat.add(Len(rest), t)
      +b = Nat.add(Len(rest), u)
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+a, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, a)}, A.answers.step(q, rest, a, sv)) : {_ == A.Answers(Con{q, rest}, 1n+b, sv) : A.List.of()}
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+b, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, b)}, A.answers.step(q, rest, b, sv)) : {Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, a)} == _ : A.List.of()}
      Equal.cong(A.List.of(), A.List.of(), x => Con{C.Turn.bytes(tn), x}, A.Turn.rest(tn, rest, a), A.Turn.rest(tn, rest, b), more.if(tn, rest, a, b, sw => more.same(rest, t, u, sw)))

# Parts
# -----

def Count(ps: P.Pending()) -> Nat: List.length(&2, Lk.Patch, P.Waiting(ps))

def Cut.rest(k: Sc.Cut<Lk.Patch>) -> P.Pending():
  match k:
    case Sc.Cut{_, ps}: ps

def Ready(rotations: Nat, back: P.Patches()) -> Data:
  match rotations back:
    case 0n Con{_, _}:
      Yes(False{})
    case _ _:
      Unit

def cut.le.go(rotations: Nat, front: P.Patches(), back: P.Patches(), room: Nat, +r: P.Patches()) ->
  Yes(Nat.is_le(Count(Cut.rest(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, rotations, front, back, room, r))), Count(Qu.Queue{front, back}))):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Lk.Patch, Con{p, ps}, Nil{})
      %K.app.nil(Lk.Patch, bs) :
        Yes(Nat.is_le(Count(Cut.rest(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, n, bs, Nil{}, left, r))), K.len(Lk.Patch, _)))
      cut.le.go(n, bs, Nil{}, left, r)
    case +n Con{+p, +rest} +tail 1n++m:
      +left = Nat.sub(1n+m, Lk.Patch.room(p))
      K.le.succ(Count(Cut.rest(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, n, rest, tail, left, Con{p, r}))),
        Count(Qu.Queue{rest, tail}), cut.le.go(n, rest, tail, left, Con{p, r}))
    case 1n+_ Nil{} Nil{} _:
      {==}
    case 0n Nil{} +ys _:
      K.le.refl(Count(Qu.Queue{Nil{}, ys}))
    case _ Con{+p, +xs} +ys 0n:
      K.le.refl(Count(Qu.Queue{Con{p, xs}, ys}))

def cut.le(ps: P.Pending(), +room: Nat, +r: P.Patches()) -> Yes(Nat.is_le(Count(Cut.rest(Sv.Patches.cut(ps, room, r))), Count(ps))):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.le.go(1n, f, b, room, r)

def ready.none(n: Nat) -> Ready(n, Nil{}):
  match n:
    case 0n: Unit{}
    case 1n+_: Unit{}

def cut.less.go(rotations: Nat, front: P.Patches(), back: P.Patches(), room: Nat, +k: Nat, pos: Yes(Nat.is_lt(0n, room)),
  h: Yes(Nat.is_le(Count(Qu.Queue{front, back}), 1n+k)), ok: Ready(rotations, back)) ->
  Yes(Nat.is_le(Count(Cut.rest(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, rotations, front, back, room, Nil{}))), k)):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Lk.Patch, Con{p, ps}, Nil{})
      cut.less.go(n, bs, Nil{}, left, k, pos,
        (%Equal.sym(P.Patches(), K.app(Lk.Patch, bs, Nil{}), bs, K.app.nil(Lk.Patch, bs)) : Yes(Nat.is_le(K.len(Lk.Patch, _), 1n+k)); h), ready.none(n))
    case +n Con{+p, +rest} +tail 1n++m:
      +left = Nat.sub(1n+m, Lk.Patch.room(p))
      K.le.trans(Count(Cut.rest(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, n, rest, tail, left, Con{p, Nil{}}))),
        Count(Qu.Queue{rest, tail}), k, cut.le.go(n, rest, tail, left, Con{p, Nil{}}), h)
    case 1n+_ Nil{} Nil{} _:
      K.le.of_zero(k)
    case 0n Nil{} Nil{} _:
      K.le.of_zero(k)
    case 0n Nil{} Con{+p, +ps} _:
      K.ff(Yes(Nat.is_le(Count(Qu.Queue{Nil{}, Con{p, ps}}), k)), ok)
    case _ Con{+p, +xs} +ys 0n:
      K.ff(Yes(Nat.is_le(Count(Qu.Queue{Con{p, xs}, ys}), k)), pos)

# FACT: a part takes a patch when there is one
def cut.less(ps: P.Pending(), +room: Nat, +k: Nat, pos: Yes(Nat.is_lt(0n, room)), h: Yes(Nat.is_le(Count(ps), 1n+k))) -> Yes(Nat.is_le(Count(Cut.rest(Sv.Patches.cut(ps, room, Nil{}))), k)):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.less.go(1n, f, b, room, k, pos, h, Unit{})

# FACT: a part that leaves nothing is a last one
def cut.end(k: Sc.Cut<Lk.Patch>, +st: En.Engine, +rev: U32) -> Yes(Bool.or(Bool.not(C.None.left(Cut.rest(k))), Sp.Reply.is_last(C.Turn.bytes(Sv.Server.cut(k, st, rev))))):
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def cut.server(k: Sc.Cut<Lk.Patch>, +st: En.Engine, +rev: U32, +qs: A.List.of(), +m: Nat) -> {A.Turn.rest(Sv.Server.cut(k, st, rev), qs, m) == A.Answers(qs, m, Sc.Server{st, rev, Cut.rest(k)}) : A.List.of()}:
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def Nexts(m: Nat) -> A.List.of(): List.replicate(Sp.Bytes(), m, Sp.Next())

def none.end(ps: P.Pending(), +l: Sp.Bytes(), h: Yes(Nat.is_le(Count(ps), 0n)), z: Yes(Bool.or(Bool.not(C.None.left(ps)), Sp.Reply.is_last(l)))) -> Yes(Sp.Reply.is_last(l)):
  match ps:
    case Qu.Queue{Nil{}, Nil{}}: z
    case Qu.Queue{Con{_, _}, _}: K.ff(Yes(Sp.Reply.is_last(l)), h)
    case Qu.Queue{Nil{}, Con{+p, +ps}}:
      K.ff(Yes(Sp.Reply.is_last(l)), (%K.rev.len(Lk.Patch, Con{p, ps}, Nil{}) : Yes(Nat.is_le(_, 0n)); h))

# FACT: as many N as patches wait. l: the reply before them
def parts.done(m: Nat, +t: Nat, +st: En.Engine, +rev: U32, +ps: P.Pending(), +l: Sp.Bytes(), +h: Yes(Nat.is_le(Count(ps), m)), +z: Yes(Bool.or(Bool.not(C.None.left(ps)), Sp.Reply.is_last(l)))) ->
  Yes(Sp.Replies.are_done(Con{l, A.Answers(Nexts(m), Nat.add(Len(Nexts(m)), t), Sc.Server{st, rev, ps})})):
  match m:
    case 0n:
      none.end(ps, l, h, z)
    case 1n++k:
      +c = Sv.Patches.cut(ps, Sv.Reply.room(), Nil{})
      +tn = Sv.Server.cut(c, st, rev)
      +n = Nat.add(Len(Nexts(k)), t)
      %Equal.sym(A.List.of(), A.Answers(Con{Sp.Next(), Nexts(k)}, 1n+n, Sc.Server{st, rev, ps}), Con{C.Turn.bytes(tn), A.Turn.rest(tn, Nexts(k), n)}, A.next.step(Nexts(k), n, st, rev, ps)) : Yes(Sp.Replies.are_done(Con{l, _}))
      %Equal.sym(A.List.of(), A.Turn.rest(tn, Nexts(k), n), A.Answers(Nexts(k), n, Sc.Server{st, rev, Cut.rest(c)}), cut.server(c, st, rev, Nexts(k), n)) : Yes(Sp.Replies.are_done(Con{l, Con{C.Turn.bytes(tn), _}}))
      parts.done(k, t, st, rev, Cut.rest(c), C.Turn.bytes(tn), cut.less(ps, Sv.Reply.room(), k, {==}, h), cut.end(c, st, rev))

# the patches that wait after the compile c
def Behind(ps: P.Pending(), c: En.Compiled) -> P.Pending():
  match c:
    case En.Compiled{qs, _, _}:
      Sv.Patches.enqueue(ps, qs)

def compiled.done(c: En.Compiled, +ps: P.Pending(), +rev: U32, +t: Nat) ->
  Yes(Sp.Replies.are_done(Con{C.Turn.bytes(Sv.Server.compiled(c, ps, rev)), A.Turn.rest(Sv.Server.compiled(c, ps, rev), Nexts(Count(Behind(ps, c))), Nat.add(Len(Nexts(Count(Behind(ps, c)))), t))})):
  match c:
    case En.Compiled{+qs, +st, _}:
      +as = Sv.Patches.enqueue(ps, qs)
      +k = Sv.Patches.cut(as, Sv.Reply.room(), Nil{})
      +m = Count(as)
      +n = Nat.add(Len(Nexts(m)), t)
      +tn = Sv.Server.cut(k, st, rev)
      %Equal.sym(A.List.of(), A.Turn.rest(tn, Nexts(m), n), A.Answers(Nexts(m), n, Sc.Server{st, rev, Cut.rest(k)}), cut.server(k, st, rev, Nexts(m), n)) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), _}))
      parts.done(m, t, st, rev, Cut.rest(k), C.Turn.bytes(tn), cut.le(as, Sv.Reply.room(), Nil{}), cut.end(k, st, rev))

# how many N are enough for the server sv
def More(sv: Sc.Server<En.Engine, Lk.Patch>) -> Nat:
  match sv:
    case Sc.Server{st, _, ps}:
      Count(Behind(ps, En.Engine.compile(st)))

# FACT: C, and then so many N
def whole.done(sv: Sc.Server<En.Engine, Lk.Patch>, +t: Nat) -> Yes(Sp.Replies.are_done(A.Answers(Con{Sp.Compile(), Nexts(More(sv))}, Nat.add(Len(Con{Sp.Compile(), Nexts(More(sv))}), t), sv))):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      +c = En.Engine.compile(st)
      +m = Count(Behind(ps, c))
      +n = Nat.add(Len(Nexts(m)), t)
      %Equal.sym(A.List.of(), A.Answers(Con{Sp.Compile(), Nexts(m)}, 1n+n, Sc.Server{st, rev, ps}), Con{C.Turn.bytes(Sv.Server.compiled(c, ps, rev)), A.Turn.rest(Sv.Server.compiled(c, ps, rev), Nexts(m), n)}, A.compile.step(Nexts(m), n, st, rev, ps)) : Yes(Sp.Replies.are_done(_))
      compiled.done(c, ps, rev, t)

# FACT: any requests but a halt, then C and so many N
def ends(+xs: A.List.of(), +t: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, +on: {Sp.Requests.have_halt(xs) == False{} : Bool}) ->
  Yes(Sp.Replies.are_done(A.Answers(Sp.Requests.whole(xs, More(Run(xs, sv))), Nat.add(Len(Sp.Requests.whole(xs, More(Run(xs, sv)))), t), sv))):
  run.done(xs, Con{Sp.Compile(), Nexts(More(Run(xs, sv)))}, t, sv, {==}, on, whole.done(Run(xs, sv), t))

