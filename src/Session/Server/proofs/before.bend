# The compile server: any requests, and then a compile
# ====================================================
#
# After any requests the engine is one of some operations and turns, as law 1 has it, and the
# pieces of the client with those that wait are the pieces of its turns (step.moved). So the
# next compile makes the module of a fresh compile (before.good).

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../impl.bend as Sv
import ../core.bend as Sc
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ./engine.bend as Eg
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/Wasm/tuning.bend as Tune

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# States
# ------

# the engine st has had the operations g and the turns us, and what waits (qs) and what the
# client has (c) are the pieces of these turns
def State(+st: En.Engine, +qs: P.Pending(), +c: P.Pieces(), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces()) -> Data:
  K.P2({st == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n) : En.Engine}, K.P2(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, g, us), K.P2({Is.Host.patches(P.Waiting(qs), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, K.P2(P.All.sized(P.Waiting(qs)), {Op.book(Ob.Obj, Lk.Linked, g) == ds : Sp.Book()}))))

# after the turn tn the engine has the book ds
def Moved(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +c: P.Pieces(), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> Data:
  match tn:
    case Sc.Turn.halt{r}:
      {Sp.Reply.is_last(Sv.Reply.put(r)) == False{} : Bool}
    case Sc.Turn.do{r, Sc.Server{+st, _, +qs}}:
      +c2 = Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)
      Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => Sigma<&2, &2, Tn.Turns(Ob.Obj, Ob.Obj), us => Sigma<&2, &2, P.Pieces(), bs => State(st, qs, c2, n, ds, g, us, bs)>>>

# one move more
def move.moved(+m: Mv.Move, +x: U32, +rev: U32, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces(), +ds: Sp.Book(), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(P.Waiting(ps)),
  eb: {Op.book(Ob.Obj, Lk.Linked, Con{Op.Op.move{m}, h}) == ds : Sp.Book()}) -> Moved(Sc.Turn.do{Sc.Reply.ack{x}, Sc.Server{Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), rev, ps}}, c, n, ds):
  (Con{Op.Op.move{m}, h}, (us, (bs, ({==}, (La.a_move_keeps_the_turns(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, m, us, kept), (e, (s, eb)))))))

# no move
def same.moved(+r: Sc.Reply<Sv.Made>, +rev: U32, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces(), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(P.Waiting(ps)), q: {Sp.Reply.pieces(Sv.Reply.put(r)) == Nil{} : P.Pieces()}) ->
  Moved(Sc.Turn.do{r, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}}, c, n, Op.book(Ob.Obj, Lk.Linked, h)):
  (h, (us, (bs, ({==}, (kept, ((%Equal.sym(P.Pieces(), Sp.Reply.pieces(Sv.Reply.put(r)), Nil{}, q) : {Is.Host.patches(P.Waiting(ps), Is.Host.pieces(_, c)) == Tn.Turns.pieces(us, bs) : P.Pieces()}; e), (s, {==})))))))

def load.moved(b: Maybe<Sp.Book()>, +rev: U32, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces(), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(P.Waiting(ps))) ->
  Moved(Sv.Server.load(b, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps), c, n, Sp.Book.loaded(b, Op.book(Ob.Obj, Lk.Linked, h))):
  match b:
    case Some{+es}:
      move.moved(Mv.Move.load{es}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, es, kept, e, s, {==})
    case None{}:
      same.moved(Sc.Reply.no_book{}, rev, n, h, us, bs, ps, c, kept, e, s, {==})

def takes.is(es: List<&2, Bk.Def>) -> {Sv.Defs.upserts(es) == Sp.Book.takes(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sv.Defs.upserts(rest), Sp.Book.takes(rest), takes.is(rest))

def upsert.moved(b: Maybe<Sp.Book()>, +rev: U32, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces(), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(P.Waiting(ps))) ->
  Moved(Sv.Server.upsert(b, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps), c, n, Sp.Book.upserted(b, Op.book(Ob.Obj, Lk.Linked, h))):
  match b:
    case Some{+es}:
      move.moved(Mv.Move.edit{Sv.Defs.upserts(es)}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, Sp.Book.upserted(Some{es}, Op.book(Ob.Obj, Lk.Linked, h)), kept, e, s, Equal.cong(List<&2, Inc.DefDelta>, Sp.Book(), x => Inc.Book.apply_deltas(Op.book(Ob.Obj, Lk.Linked, h), x), Sv.Defs.upserts(es), Sp.Book.takes(es), takes.is(es)))
    case None{}:
      same.moved(Sc.Reply.no_book{}, rev, n, h, us, bs, ps, c, kept, e, s, {==})

def sized.app(as: P.Patches(), +bs: P.Patches(), h: P.All.sized(as), g: P.All.sized(bs)) -> P.All.sized(List.append(&2, Lk.Patch, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      (x, y) = h
      (x, sized.app(rest, bs, y, g))

# a part of the patches ps goes out
def cut.moved(k: Sc.Cut<Lk.Patch>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), h: C.Goes(Sv.Server.cut(k, st, rev), ps, c), e1: {st == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n) : En.Engine}, kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, g, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, eb: {Op.book(Ob.Obj, Lk.Linked, g) == ds : Sp.Book()}) ->
  Moved(Sv.Server.cut(k, st, rev), c, n, ds):
  match k:
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Nil{}}}:
      (a, x) = h
      (s, _) = x
      (g, (us, (bs, (e1, (kept, (Equal.trans(P.Pieces(), Is.Host.patches(Nil{}, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(Sc.Reply.module{Sv.Patches.put(xs, Nil{})})), c)), Is.Host.patches(P.Waiting(ps), c), Tn.Turns.pieces(us, bs), a, e), (s, eb)))))))
    case Sc.Cut{+xs, Qu.Queue{Con{+p, +rest}, +bt}}:
      (a, x) = h
      (s, _) = x
      (g, (us, (bs, (e1, (kept, (Equal.trans(P.Pieces(), Is.Host.patches(P.Waiting(Qu.Queue{Con{p, rest}, bt}), Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(Sc.Reply.part{Sv.Patches.put(xs, Nil{})})), c)), Is.Host.patches(P.Waiting(ps), c), Tn.Turns.pieces(us, bs), a, e), (s, eb)))))))
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Con{+p, +rest}}}:
      (a, x) = h
      (s, _) = x
      (g, (us, (bs, (e1, (kept, (Equal.trans(P.Pieces(), Is.Host.patches(P.Waiting(Qu.Queue{Nil{}, Con{p, rest}}), Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(Sc.Reply.part{Sv.Patches.put(xs, Nil{})})), c)), Is.Host.patches(P.Waiting(ps), c), Tn.Turns.pieces(us, bs), a, e), (s, eb)))))))

# what the compile c gives goes behind the patches ps that wait
def Behind(ps: P.Pending(), c: En.Compiled) -> P.Pending():
  Sv.Patches.enqueue(ps, Eg.Patches.of(c))

def compiled.goes(c: En.Compiled, +ps: P.Pending(), +rev: U32, +cl: P.Pieces(), h: P.All.sized(P.Waiting(ps)), g: P.All.sized(Eg.Patches.of(c)), f: C.Small(C.Turn.bytes(Sv.Server.compiled(c, ps, rev)))) -> C.Goes(Sv.Server.compiled(c, ps, rev), Behind(ps, c), cl):
  match c:
    case En.Compiled{+qs, +st, _}:
      C.cut.goes(Sv.Patches.enqueue(ps, qs), Sv.Reply.room(), st, rev, cl, (
        %Equal.sym(P.Patches(), P.Waiting(Sv.Patches.enqueue(ps, qs)), K.app(Lk.Patch, P.Waiting(ps), qs), P.enqueue.is(ps, qs)) :
          P.All.sized(_)
        sized.app(P.Waiting(ps), qs, h, g)), f)

def compiled.moved(c: En.Compiled, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ps: P.Pending(), +rev: U32, +cl: P.Pieces(), +w: P.Pieces(), +e: {Is.Host.patches(P.Waiting(ps), cl) == w : P.Pieces()}, g: C.Goes(Sv.Server.compiled(c, ps, rev), Behind(ps, c), cl), good: Lc.Good(c, n, h, Op.book(Ob.Obj, Lk.Linked, h), w)) ->
  Moved(Sv.Server.compiled(c, ps, rev), cl, n, Op.book(Ob.Obj, Lk.Linked, h)):
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (_, x0) = good
      (+g2, x1) = x0
      (+us, x2) = x1
      (+bs, x3) = x2
      (+e1, x4) = x3
      (+ek, x5) = x4
      (+ep, k) = x5
      cut.moved(Sv.Patches.cut(Sv.Patches.enqueue(ps, qs), Sv.Reply.room(), Nil{}), st, rev, Sv.Patches.enqueue(ps, qs), cl, n, Op.book(Ob.Obj, Lk.Linked, h), g2, us, bs, g, e1, k, Equal.trans(P.Pieces(), Is.Host.patches(P.Waiting(Sv.Patches.enqueue(ps, qs)), cl), Is.Host.patches(qs, Is.Host.patches(P.Waiting(ps), cl)), Tn.Turns.pieces(us, bs), P.enqueue.host(ps, qs, cl), (%Equal.sym(P.Pieces(), Is.Host.patches(P.Waiting(ps), cl), w, e) : {Is.Host.patches(qs, _) == Tn.Turns.pieces(us, bs) : P.Pieces()}; ep)), ek)

# one type with two names, for variables: else Bend evaluates both sides
def as.bytes(-a: Sp.Bytes(), -b: Sp.Bytes(), h: {a == b : Se.Bytes()}) -> {a == b : Sp.Bytes()}:
  h

# the patches of the compile make the module of a fresh compile
def good.module(c: En.Compiled, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +w: P.Pieces(), good: Lc.Good(c, n, h, Op.book(Ob.Obj, Lk.Linked, h), w)) -> {Is.Host.join(Is.Host.patches(Eg.Patches.of(c), w)) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)) : Sp.Bytes()}:
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (a, _) = good
      %{{==} : {qs == Eg.Patches.of(En.Compiled{qs, st, ok}) : P.Patches()}} : {Is.Host.join(Is.Host.patches(_, w)) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)) : Sp.Bytes()}
      as.bytes(Is.Host.join(Is.Host.patches(qs, w)), Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)), a)

# and with those that wait too. p: that module, which Bend must not evaluate
def behind.module(+c: En.Compiled, +ps: P.Pending(), +cl: P.Pieces(), +w: P.Pieces(), +p: Sp.Bytes(), +e: {Is.Host.patches(P.Waiting(ps), cl) == w : P.Pieces()}, a: {Is.Host.join(Is.Host.patches(Eg.Patches.of(c), w)) == p : Sp.Bytes()}) -> {Is.Host.join(Is.Host.patches(P.Waiting(Behind(ps, c)), cl)) == p : Sp.Bytes()}:
  +qs = Eg.Patches.of(c)
  %Equal.sym(P.Pieces(), Is.Host.patches(P.Waiting(Sv.Patches.enqueue(ps, qs)), cl), Is.Host.patches(qs, Is.Host.patches(P.Waiting(ps), cl)), P.enqueue.host(ps, qs, cl)) : {Is.Host.join(_) == p : Sp.Bytes()}
  %Equal.sym(P.Pieces(), Is.Host.patches(P.Waiting(ps), cl), w, e) : {Is.Host.join(Is.Host.patches(qs, _)) == p : Sp.Bytes()}
  a

def Module(rs: A.List.of(), +c: P.Pieces()) -> Sp.Bytes():
  Is.Host.join(Sp.Client.pieces(rs, c))

# Module is that of after.bend, for variables
def as.module(-rs: A.List.of(), -c: P.Pieces(), -p: Sp.Bytes(), h: {A.Module(rs, c) == p : Sp.Bytes()}) -> {Module(rs, c) == p : Sp.Bytes()}:
  h

# Steps
# -----

# what is known of a server that goes on: its engine, what waits, and what the client has
def Held(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces()) -> Data:
  K.P2(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), K.P2({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps))))

# the runtime is an object of some functions, and fits into a module
def Base.of(+n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>) -> Data:
  K.P2({Op.Seed.runtime(Ob.Obj, n) == Ob.Obj.of(rs) : Ob.Obj}, Lc.Room(n))

def good.of(+n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), b: Base.of(n, rs), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us)) -> Lc.Good(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, Op.book(Ob.Obj, Lk.Linked, h), Tn.Turns.pieces(us, bs)):
  (_, room) = b
  Lc.compile.good(n, h, Op.book(Ob.Obj, Lk.Linked, h), us, bs, room, Ls.same.refl(Op.book(Ob.Obj, Lk.Linked, h)), kept)

def sized.of(+n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), b: Base.of(n, rs), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us)) -> P.All.sized(Eg.Patches.of(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))):
  (ew, _) = b
  Eg.compile.sized(n, h, us, rs, ew, kept)

def compile.goes(+n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), f: C.Small(C.Turn.bytes(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev)))) ->
  C.Goes(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev), Behind(ps, En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), c):
  (kept, x) = w
  (_, s) = x
  compiled.goes(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev, c, s, sized.of(n, rs, h, us, b, kept), f)

def compile.moved(+n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), f: C.Small(C.Turn.bytes(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev)))) ->
  Moved(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev), c, n, Op.book(Ob.Obj, Lk.Linked, h)):
  +g = {compile.goes(n, rs, h, us, bs, rev, ps, c, b, w, f) : C.Goes(Sv.Server.compiled(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), ps, rev), Behind(ps, En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), c)}
  +kept = {K.p2.fst(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), K.P2({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps))), w) : La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us)}
  +e = {K.p2.fst({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps)), K.p2.snd(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), K.P2({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps))), w)) : {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}}
  compiled.moved(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ps, rev, c, Tn.Turns.pieces(us, bs), e, g, good.of(n, rs, h, us, bs, b, kept))

def next.moved(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +w: Held(n, h, us, bs, ps, c), f: C.Small(C.Turn.bytes(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev)))) ->
  Moved(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev), c, n, Op.book(Ob.Obj, Lk.Linked, h)):
  (kept, x) = w
  (e, +s) = x
  cut.moved(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps, c, n, Op.book(Ob.Obj, Lk.Linked, h), h, us, bs, C.cut.goes(ps, Sv.Reply.room(), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, c, s, f), {==}, kept, e, {==})

def log.moved(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>, +rev: U32, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +ps: P.Pending(), +c: P.Pieces(), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), e: {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(P.Waiting(ps))) ->
  Moved(Sc.Turn.do{Sv.Reply.of(lg), Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}}, c, n, Op.book(Ob.Obj, Lk.Linked, h)):
  match lg:
    case Some{Some{+cs}}:
      same.moved(Sc.Reply.log{Some{cs}}, rev, n, h, us, bs, ps, c, kept, e, s, {==})
    case Some{None{}}:
      same.moved(Sc.Reply.log{None{}}, rev, n, h, us, bs, ps, c, kept, e, s, {==})
    case None{}:
      same.moved(Sc.Reply.unknown{}, rev, n, h, us, bs, ps, c, kept, e, s, {==})

# FACT: any command
def step.moved(k: Sc.Cmd, +n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), f: C.Small(C.Turn.bytes(Sv.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, k)))) ->
  Moved(Sv.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, k), c, n, Sp.Cmd.book(k, Op.book(Ob.Obj, Lk.Linked, h))):
  match k:
    case Sc.Cmd.load{+p}:
      (kept, x) = w
      (e, s) = x
      %Ss.share.same(Bk.Book.read(p)) : Moved(Sv.Server.load(Sh.Read.share(Bk.Book.read(p)), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps), c, n, Sp.Book.loaded(_, Op.book(Ob.Obj, Lk.Linked, h)))
      load.moved(Sh.Read.share(Bk.Book.read(p)), rev, n, h, us, bs, ps, c, kept, e, s)
    case Sc.Cmd.upsert{+p}:
      (kept, x) = w
      (e, s) = x
      %Ss.share.same(Bk.Book.read(p)) : Moved(Sv.Server.upsert(Sh.Read.share(Bk.Book.read(p)), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps), c, n, Sp.Book.upserted(_, Op.book(Ob.Obj, Lk.Linked, h)))
      upsert.moved(Sh.Read.share(Bk.Book.read(p)), rev, n, h, us, bs, ps, c, kept, e, s)
    case Sc.Cmd.remove{+k0}:
      (kept, x) = w
      (e, s) = x
      move.moved(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, Inc.Book.apply_deltas(Op.book(Ob.Obj, Lk.Linked, h), [Inc.DefDelta.remove{k0}]), kept, e, s, {==})
    case Sc.Cmd.compile{}:
      compile.moved(n, rs, h, us, bs, rev, ps, c, b, w, f)
    case Sc.Cmd.next{}:
      next.moved(n, h, us, bs, rev, ps, c, w, f)
    case Sc.Cmd.log{+s0, +k0}:
      (kept, x) = w
      (e, s) = x
      log.moved(En.Engine.log(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), s0, k0), rev, n, h, us, bs, ps, c, kept, e, s)
    case Sc.Cmd.work{}:
      (kept, x) = w
      (e, s) = x
      same.moved(Sc.Reply.made{Sv.Engine.made(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))}, rev, n, h, us, bs, ps, c, kept, e, s, {==})
    case Sc.Cmd.halt{}:
      {==}
    case Sc.Cmd.bad{}:
      (kept, x) = w
      (e, s) = x
      same.moved(Sc.Reply.no_command{}, rev, n, h, us, bs, ps, c, kept, e, s, {==})

# All requests
# ------------

# the turn tn, and then the requests qs
def turn.good(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +m: Nat, +c: P.Pieces(), +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +p: Sp.Bytes(), mv: Moved(tn, c, n, ds), +done: Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)})), +small: Yes(Sp.Replies.are_small(A.Turn.rest(tn, qs, m))),
  +more: {A.some(qs) == True{} : Bool},
  ih: @+g: Op.Ops(Ob.Obj, Lk.Linked) -> @+us: Tn.Turns(Ob.Obj, Ob.Obj) -> @+bs: P.Pieces() -> @+rev: U32 -> @+ps: P.Pending() -> @+c2: P.Pieces() -> @+w2: Held(n, g, us, bs, ps, c2) -> @+eb: {Op.book(Ob.Obj, Lk.Linked, g) == ds : Sp.Book()} ->
    @+d2: Yes(Sp.Replies.are_done(A.Answers(qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), rev, ps}))) -> @+s2: Yes(Sp.Replies.are_small(A.Answers(qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), rev, ps}))) -> {Module(A.Answers(qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), rev, ps}), c2) == p : Sp.Bytes()}) ->
  {Module(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}, c) == p : Sp.Bytes()}:
  match tn:
    case Sc.Turn.halt{+r}:
      K.ff({Module(Con{Sv.Reply.put(r), A.Empties(qs)}, c) == p : Sp.Bytes()}, (%A.empties.done(qs, Sv.Reply.put(r), mv) : Yes(_); done))
    case Sc.Turn.do{+r, Sc.Server{+st, +rev, +ps}}:
      (+g, x1) = mv
      (+us, x2) = x1
      (+bs, x3) = x2
      (+e1, x4) = x3
      (kept, x5) = x4
      (e, x6) = x5
      (s, eb) = x6
      %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), e1) : {Module(Con{Sv.Reply.put(r), A.Answers(qs, m, Sc.Server{_, rev, ps})}, c) == p : Sp.Bytes()}
      ih(g, us, bs, rev, ps, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c), (kept, (e, s)), eb,
        A.done.tail(qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), rev, ps}, Sv.Reply.put(r), more, (%e1 : Yes(Sp.Replies.are_done(Con{Sv.Reply.put(r), A.Answers(qs, m, Sc.Server{_, rev, ps})})); done)),
        (%e1 : Yes(Sp.Replies.are_small(A.Answers(qs, m, Sc.Server{_, rev, ps}))); small))

# the requests xs, then C, then after
def Asks(xs: A.List.of(), after: A.List.of()) -> A.List.of():
  List.append(&2, Sp.Bytes(), xs, Con{Sp.Compile(), after})

def asks.some(xs: A.List.of(), +after: A.List.of()) -> {A.some(Asks(xs, after)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# an answer too late is no answer
def late(-G: Data, +q: Sp.Bytes(), +rest: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, done: Yes(Sp.Replies.are_done(A.Answers(Con{q, rest}, 0n, sv)))) -> G:
  K.ff(G, (%A.empties.done(rest, Nil{}, {==}) : Yes(_); (%A.answers.none(q, rest, sv) : Yes(Sp.Replies.are_done(_)); done) : Yes(Sp.Replies.are_done(Con{Nil{}, A.Empties(rest)}))))

# the same for the requests as
def late.of(-G: Data, +q: Sp.Bytes(), +rest: A.List.of(), +as: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>, e: {as == Con{q, rest} : A.List.of()}, done: Yes(Sp.Replies.are_done(A.Answers(as, 0n, sv)))) -> G:
  late(G, q, rest, sv, (%e : Yes(Sp.Replies.are_done(A.Answers(_, 0n, sv))); done))

# C, when the engine has had the operations h
def compile.good(+after: A.List.of(), +m: Nat, +n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +done: Yes(Sp.Replies.are_done(A.Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}))), +small: Yes(Sp.Replies.are_small(A.Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})))) ->
  {Module(A.Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)) : Sp.Bytes()}:
  +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)
  +ce = En.Engine.compile(st)
  +tn = Sv.Server.compiled(ce, ps, rev)
  +a = {A.compile.step(after, m, st, rev, ps) : {A.Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{C.Turn.bytes(tn), A.Turn.rest(tn, after, m)} : A.List.of()}}
  +d = {(%a : Yes(Sp.Replies.are_done(_)); done) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), A.Turn.rest(tn, after, m)}))}
  +s = {(%a : Yes(Sp.Replies.are_small(_)); small) : Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), A.Turn.rest(tn, after, m)}))}
  +f = Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn)))
  +r = Sp.Replies.are_small(A.Turn.rest(tn, after, m))
  +g = {compile.goes(n, rs, h, us, bs, rev, ps, c, b, w, K.and.l(f, r, s)) : C.Goes(tn, Behind(ps, ce), c)}
  +kept = {K.p2.fst(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), K.P2({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps))), w) : La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us)}
  +e = {K.p2.fst({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps)), K.p2.snd(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, us), K.P2({Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(P.Waiting(ps))), w)) : {Is.Host.patches(P.Waiting(ps), c) == Tn.Turns.pieces(us, bs) : P.Pieces()}}
  %Equal.sym(A.List.of(), A.Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}), Con{C.Turn.bytes(tn), A.Turn.rest(tn, after, m)}, a) : {Module(_, c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)) : Sp.Bytes()}
  +p = Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h))
  as.module(Con{C.Turn.bytes(tn), A.Turn.rest(tn, after, m)}, c, p, A.turn.good(tn, after, m, Behind(ps, ce), c, p, behind.module(ce, ps, c, Tn.Turns.pieces(us, bs), p, e, good.module(ce, n, h, Tn.Turns.pieces(us, bs), good.of(n, rs, h, us, bs, b, kept))), g, d, K.and.r(f, r, s), st2 => rev2 => qs2 => c2 => l2 => e2 => h2 => z2 => d2 => s2 => A.after.good(after, m, st2, rev2, qs2, c2, l2, p, e2, h2, z2, once, d2, s2)))

# a small turn and what follows it, for any turn: else the kernel computes the turn
def small.turn(+tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +m: Nat, s: Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))) -> C.Small(C.Turn.bytes(tn)):
  K.and.l(Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn))), Sp.Replies.are_small(A.Turn.rest(tn, qs, m)), s)

def small.rest(+tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +m: Nat, s: Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))) -> Yes(Sp.Replies.are_small(A.Turn.rest(tn, qs, m))):
  K.and.r(Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn))), Sp.Replies.are_small(A.Turn.rest(tn, qs, m)), s)

# the same for the requests as and the book bk. These are names for Asks(xs, after) and
# Sp.Requests.book(xs, Op.book(h)): with those themselves in the claim, a checker computes the
# module on both sides, to compare the claim for Con{q, rest} with that of the step
def before.of(xs: A.List.of(), t: Nat, +as: A.List.of(), +bk: Sp.Book(), +after: A.List.of(), +n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +ea: {as == Asks(xs, after) : A.List.of()}, +eb: {Sp.Requests.book(xs, Op.book(Ob.Obj, Lk.Linked, h)) == bk : Sp.Book()}, +done: Yes(Sp.Replies.are_done(A.Answers(as, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}))), +small: Yes(Sp.Replies.are_small(A.Answers(as, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})))) ->
  {Module(A.Answers(as, t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), bk) : Sp.Bytes()}:
  match xs t:
    case Nil{} 0n:
      late.of({Module(A.Answers(as, 0n, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), bk) : Sp.Bytes()}, Sp.Compile(), after, as, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, ea, done)
    case Nil{} 1n++m:
      +a = {ea : {as == Con{Sp.Compile(), after} : A.List.of()}}
      %{eb : {Op.book(Ob.Obj, Lk.Linked, h) == bk : Sp.Book()}} : {Module(A.Answers(as, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), _) : Sp.Bytes()}
      %Equal.sym(A.List.of(), as, Con{Sp.Compile(), after}, a) : {Module(A.Answers(_, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Op.book(Ob.Obj, Lk.Linked, h)) : Sp.Bytes()}
      compile.good(after, m, n, rs, h, us, bs, rev, ps, c, b, w, once, (%a : Yes(Sp.Replies.are_done(A.Answers(_, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}))); done), (%a : Yes(Sp.Replies.are_small(A.Answers(_, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}))); small))
    case Con{+q, +rest} 0n:
      late.of({Module(A.Answers(as, 0n, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), bk) : Sp.Bytes()}, q, Asks(rest, after), as, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, ea, done)
    case Con{+q, +rest} 1n++m:
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}, k)
      +qs = Asks(rest, after)
      +e = {ea : {as == Con{q, qs} : A.List.of()}}
      +a = {(%Equal.sym(A.List.of(), as, Con{q, qs}, e) : {A.Answers(_, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}) == Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)} : A.List.of()}; A.answers.step(q, qs, m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})) : {A.Answers(as, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}) == Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)} : A.List.of()}}
      +d = {(%a : Yes(Sp.Replies.are_done(_)); done) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))}
      +s = {(%a : Yes(Sp.Replies.are_small(_)); small) : Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))}
      +ds = Sp.Cmd.book(k, Op.book(Ob.Obj, Lk.Linked, h))
      +p = Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), bk)
      %Equal.sym(A.List.of(), A.Answers(as, 1n+m, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}, a) : {Module(_, c) == p : Sp.Bytes()}
      turn.good(tn, qs, m, c, n, ds, p, step.moved(k, n, rs, h, us, bs, rev, ps, c, b, w, small.turn(tn, qs, m, s)), d, small.rest(tn, qs, m, s), asks.some(rest, after), g => us2 => bs2 => rev2 => ps2 => c2 => w2 => eg => d2 => s2 =>
          before.of(rest, m, qs, bk, after, n, rs, g, us2, bs2, rev2, ps2, c2, b, w2, once, {==}, (%Equal.sym(Sp.Book(), Op.book(Ob.Obj, Lk.Linked, g), ds, eg) : {Sp.Requests.book(rest, _) == bk : Sp.Book()}; {eb : {Sp.Requests.book(rest, ds) == bk : Sp.Book()}}), d2, s2))

# FACT: any requests, then C, then any others but C
def before.good(+xs: A.List.of(), +t: Nat, +after: A.List.of(), +n: Op.Seed<Ob.Obj>, +rs: List<&2, Nt.Fun>, +h: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: P.Pieces(), +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +done: Yes(Sp.Replies.are_done(A.Answers(Asks(xs, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}))), +small: Yes(Sp.Replies.are_small(A.Answers(Asks(xs, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps})))) ->
  {Module(A.Answers(Asks(xs, after), t, Sc.Server{Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), Sp.Requests.book(xs, Op.book(Ob.Obj, Lk.Linked, h))) : Sp.Bytes()}:
  before.of(xs, t, Asks(xs, after), Sp.Requests.book(xs, Op.book(Ob.Obj, Lk.Linked, h)), after, n, rs, h, us, bs, rev, ps, c, b, w, once, {==}, {==}, done, small)
