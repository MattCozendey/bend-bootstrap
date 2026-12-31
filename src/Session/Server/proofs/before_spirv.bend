# The SPIR-V compile server: any requests, and then a compile
# ===========================================================
#
# After any requests the engine and the host of the incremental law go on as law 1 has it (He.Held), and the pieces of the
# client with those that wait are the pieces of that host (step.moved). So the next compile makes a program that is that of a
# fresh compile, moved (before.good). Of the linker this takes S6 to S8 (Targets/Spirv/Link/proofs/border_laws.bend).

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/steps.bend as Is
import ../../../Incremental/Engine/proofs/moves.bend as Mv
import ../../../Incremental/Engine/proofs/law_steps.bend as Ls
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Incremental/Engine/proofs/host_spirv.bend as He
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/edits.bend as E
import ../../../Targets/Spirv/Build/impl.bend as Bui
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/host.bend as J
import ../../../Targets/Spirv/Link/proofs/border.bend as Bo
import ../../../Targets/Spirv/Link/proofs/border_laws.bend as Bw
import ../../../Targets/Spirv/Link/proofs/host_pieces.bend as Hp
import ../../../Targets/Spirv/Link/proofs/letters.bend as Le
import ../../pieces.bend as H
import ../core.bend as Sc
import ../contract.bend as G
import ../share.bend as Sh
import ../spirv.bend as Ss
import ./share.bend as Share
import ./parts.bend as Pa
import ./spirv_words.bend as W
import ./packets.bend as Pk
import ./packets_spirv.bend as P
import ./client_spirv.bend as C
import ./after_spirv.bend as A

def Yes(b: Bool) -> Data: {b == True{} : Bool}

# States
# ------

# what waits (ps) and what the client has (c) are the pieces of the patches xs, and the host h has them too
def Has(+ps: P.Pending(), +c: Pa.Pieces(), +h: J.Host, +xs: Hp.Patches()) -> Data:
  K.P2({Pk.Host.patches(P.Waiting(ps), c) == Hp.Pieces.of(xs) : Pa.Pieces()}, K.P2({Hp.Host.of(xs) == h : J.Host}, K.P2(Hp.All.nice(xs), P.All.sized(P.Waiting(ps)))))

def State(+st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +n: He.Seed(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches()) -> Data:
  K.P2(He.Held(st, h, n, ds), Has(ps, c, h, xs))

# after the turn tn the engine has the book ds
def Moved(tn: W.Turn(), +c: Pa.Pieces(), +n: He.Seed(), +ds: G.Book()) -> Data:
  match tn:
    case Sc.Turn.halt{r}:
      {G.Reply.is_last(W.Reply.put(r)) == False{} : Bool}
    case Sc.Turn.do{r, Sc.Server{+st, _, +qs}}:
      +c2 = H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c)
      Sigma<&2, &2, J.Host, h => Sigma<&2, &2, Hp.Patches(), xs => State(st, qs, c2, n, ds, h, xs)>>

# one move more
def move.moved(+m: Mv.Move, +x: U32, +rev: U32, +n: He.Seed(), +st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) ->
  Moved(Sc.Turn.do{Sc.Reply.ack{x}, Sc.Server{Mv.Move.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, m, st), rev, ps}}, c, n, He.Move.book(m, ds)):
  (q, w) = s
  (h, (xs, (He.held.move(m, st, h, n, ds, q), w)))

# no move
def same.moved(+r: Sc.Reply<Sc.Made>, +rev: U32, +n: He.Seed(), +st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs),
  q: {H.Reply.pieces(W.Reply.put(r)) == Nil{} : Pa.Pieces()}) -> Moved(Sc.Turn.do{r, Sc.Server{st, rev, ps}}, c, n, ds):
  (k, (e, w)) = s
  (h, (xs, (k, ((%Equal.sym(Pa.Pieces(), H.Reply.pieces(W.Reply.put(r)), Nil{}, q) : {Pk.Host.patches(P.Waiting(ps), H.Host.pieces(_, c)) == Hp.Pieces.of(xs) : Pa.Pieces()}; e), w))))

def load.moved(b: Maybe<G.Book()>, +rev: U32, +n: He.Seed(), +st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) ->
  Moved(W.Server.load(b, st, rev, ps), c, n, G.Book.loaded(b, ds)):
  match b:
    case Some{+es}:
      move.moved(Mv.Move.load{es}, U32.inc(rev), U32.inc(rev), n, st, ps, c, ds, h, xs, s)
    case None{}:
      same.moved(Sc.Reply.no_book{}, rev, n, st, ps, c, ds, h, xs, s, {==})

def takes.is(es: List<&2, Bk.Def>) -> {Sc.Defs.upserts(es) == G.Book.takes(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sc.Defs.upserts(rest), G.Book.takes(rest), takes.is(rest))

def upsert.moved(b: Maybe<G.Book()>, +rev: U32, +n: He.Seed(), +st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) ->
  Moved(W.Server.upsert(b, st, rev, ps), c, n, G.Book.upserted(b, ds)):
  match b:
    case Some{+es}:
      %takes.is(es) : Moved(W.Server.upsert(Some{es}, st, rev, ps), c, n, Inc.Book.apply_deltas(ds, _))
      move.moved(Mv.Move.edit{Sc.Defs.upserts(es)}, U32.inc(rev), U32.inc(rev), n, st, ps, c, ds, h, xs, s)
    case None{}:
      same.moved(Sc.Reply.no_book{}, rev, n, st, ps, c, ds, h, xs, s, {==})

# a part of the packets ps goes out
def cut.moved(k: Sc.Cut<Ed.Packet>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +n: He.Seed(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), g: C.Goes(W.Server.cut(k, st, rev), ps, c), s: State(st, ps, c, n, ds, h, xs)) ->
  Moved(W.Server.cut(k, st, rev), c, n, ds):
  match k:
    case Sc.Cut{+ys, Qu.Queue{Nil{}, Nil{}}}:
      (a, (z, _)) = g
      (q, (e, (eh, (nice, _)))) = s
      (h, (xs, (q, (Equal.trans(Pa.Pieces(), Pk.Host.patches(Nil{}, H.Host.pieces(H.Reply.pieces(W.Reply.put(Sc.Reply.module{Pk.Patches.put(ys, Nil{})})), c)), Pk.Host.patches(P.Waiting(ps), c), Hp.Pieces.of(xs), a, e), (eh, (nice, z))))))
    case Sc.Cut{+ys, Qu.Queue{Con{+p, +rest}, +bt}}:
      (a, (z, _)) = g
      (q, (e, (eh, (nice, _)))) = s
      (h, (xs, (q, (Equal.trans(Pa.Pieces(), Pk.Host.patches(P.Waiting(Qu.Queue{Con{p, rest}, bt}), H.Host.pieces(H.Reply.pieces(W.Reply.put(Sc.Reply.part{Pk.Patches.put(ys, Nil{})})), c)), Pk.Host.patches(P.Waiting(ps), c), Hp.Pieces.of(xs), a, e), (eh, (nice, z))))))
    case Sc.Cut{+ys, Qu.Queue{Nil{}, Con{+p, +rest}}}:
      (a, (z, _)) = g
      (q, (e, (eh, (nice, _)))) = s
      (h, (xs, (q, (Equal.trans(Pa.Pieces(), Pk.Host.patches(P.Waiting(Qu.Queue{Nil{}, Con{p, rest}}), H.Host.pieces(H.Reply.pieces(W.Reply.put(Sc.Reply.part{Pk.Patches.put(ys, Nil{})})), c)), Pk.Host.patches(P.Waiting(ps), c), Hp.Pieces.of(xs), a, e), (eh, (nice, z))))))

# More patches
# ------------

def Rev(qs: Hp.Patches(), xs: Hp.Patches()) -> Hp.Patches():
  K.rev(Ed.Patch, qs, xs)

def more.pieces(qs: Hp.Patches(), +xs: Hp.Patches()) -> {Pk.Host.patches(Ed.Packets.of(qs), Hp.Pieces.of(xs)) == Hp.Pieces.of(Rev(qs, xs)) : Pa.Pieces()}:
  match qs:
    case Nil{}:
      {==}
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      more.pieces(rest, Con{Ed.Patch{k, i, ws}, xs})

def more.host(qs: Hp.Patches(), +xs: Hp.Patches()) -> {Hp.Host.of(Rev(qs, xs)) == J.Host.applies(qs, Hp.Host.of(xs)) : J.Host}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      more.host(rest, Con{q, xs})

def more.nice(qs: Hp.Patches(), +xs: Hp.Patches(), a: Hp.All.nice(qs), b: Hp.All.nice(xs)) -> Hp.All.nice(Rev(qs, xs)):
  match qs:
    case Nil{}:
      b
    case Con{+q, +rest}:
      (x, y) = a
      more.nice(rest, Con{q, xs}, y, (x, b))

def sized.app(as: P.Patches(), +bs: P.Patches(), h: P.All.sized(as), g: P.All.sized(bs)) -> P.All.sized(List.append(&2, Ed.Packet, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      (x, y) = h
      (x, sized.app(rest, bs, y, g))

# The patches of a compile
# ------------------------

def turn.nice(t: Bo.Turn(), +us: Bo.Turns(), +rt: Ed.Runtime) -> Hp.All.nice(Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, rt))):
  match t:
    case Tu.Turn{+r, +es, +ks, +os}:
      Le.step(Tu.Turns.linked(~Ed.Runtime, ~Bo.O(), ~Ed.Linked, ~Ed.Patch, ~Bo.Link.none, ~Es.Link.step, us, rt), r, es, Bui.Locals.few())

def nice.if(ok: Bool, +qs: Hp.Patches(), +st: Es.Engine(), +n: He.Seed(), +g: He.Ops(), +la: Co.Last<Es.Obj(), Ed.Linked>, e1: {st == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la) : Es.Engine()}, a: Hp.All.nice(qs)) ->
  Hp.All.nice(He.Patches(Wf.end(Co.Compiled{qs, st, ok}))):
  match ok:
    case True{}:
      a
    case False{}:
      +t = Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n))
      +kn = Co.Engine.known(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n))
      %Equal.sym(Hp.Patches(), He.Patches(Wf.end(Co.Compiled{qs, st, False{}})), Ed.Plain.patches(He.Rt(n), t, kn), He.false.patches(qs, st, n, g, la, e1)) : Hp.All.nice(_)
      Le.plain(He.Rt(n), t, kn)

def nice.ends(c: He.Tried(), +n: He.Seed(), +h: He.Ops(), +ds: G.Book(), +ts: Bo.Turns(), e: He.Ends(c, n, h, ds, ts)) -> Hp.All.nice(He.Patches(Wf.end(c))):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, (+la, (+t, (+us, (e1, (_, (_, (eq, _)))))))) = e
      nice.if(ok, qs, st, n, g, la, e1,
        (%Equal.sym(Hp.Patches(), qs, Tu.Out.patches(Ed.Linked, Ed.Patch, Bo.Out(t, us, He.Rt(n))), (%He.out.is(t, us, He.Rt(n)) : {qs == Tu.Out.patches(Ed.Linked, Ed.Patch, _) : Hp.Patches()}; eq)) : Hp.All.nice(_); turn.nice(t, us, He.Rt(n))))

def compile.nice(+st: Es.Engine(), +h: J.Host, +n: He.Seed(), +ds: G.Book(), q: He.Held(st, h, n, ds)) -> Hp.All.nice(He.Patches(Es.Engine.compile(st))):
  (+g, (+us, (_, (e, (kept, _))))) = q
  %Equal.sym(Es.Engine(), st, Wf.run(g, n), e) : Hp.All.nice(He.Patches(Es.Engine.compile(_)))
  %Wf.compile.is(Wf.run(g, n)) : Hp.All.nice(He.Patches(_))
  nice.ends(Wf.try(Wf.run(g, n)), n, g, He.book(g), us, He.turned(n, g, He.book(g), us, Ls.same.refl(He.book(g)), kept))

# A compile
# ---------

# what the compile c gives goes behind the packets ps that wait
def Behind(ps: P.Pending(), c: Es.Compiled()) -> P.Pending():
  W.Patches.enqueue(ps, Ed.Packets.of(He.Patches(c)))

def behind.has(+c: Es.Compiled(), +ps: P.Pending(), +cl: Pa.Pieces(), +h: J.Host, +xs: Hp.Patches(), a: Hp.All.nice(He.Patches(c)), s: Has(ps, cl, h, xs)) -> Has(Behind(ps, c), cl, He.Next(c, h), Rev(He.Patches(c), xs)):
  (e, (eh, (nice, z))) = s
  +qs = He.Patches(c)
  +na = {a : Hp.All.nice(qs)}
  +ys = Ed.Packets.of(qs)
  ((%Equal.sym(Pa.Pieces(), Pk.Host.patches(P.Waiting(W.Patches.enqueue(ps, ys)), cl), Pk.Host.patches(ys, Pk.Host.patches(P.Waiting(ps), cl)), P.enqueue.host(ps, ys, cl)) : {_ == Hp.Pieces.of(Rev(qs, xs)) : Pa.Pieces()};
    %Equal.sym(Pa.Pieces(), Pk.Host.patches(P.Waiting(ps), cl), Hp.Pieces.of(xs), e) : {Pk.Host.patches(ys, _) == Hp.Pieces.of(Rev(qs, xs)) : Pa.Pieces()};
    more.pieces(qs, xs)),
    ((%eh : {Hp.Host.of(Rev(qs, xs)) == J.Host.applies(qs, _) : J.Host}; more.host(qs, xs)),
      (more.nice(qs, xs, na, nice),
        (%Equal.sym(P.Patches(), P.Waiting(W.Patches.enqueue(ps, ys)), K.app(Ed.Packet, P.Waiting(ps), ys), P.enqueue.is(ps, ys)) : P.All.sized(_);
          sized.app(P.Waiting(ps), ys, z, P.sized.of(qs, na))))))

def compiled.goes(c: Es.Compiled(), +ps: P.Pending(), +rev: U32, +cl: Pa.Pieces(), h: P.All.sized(P.Waiting(Behind(ps, c))), f: C.Small(W.Turn.bytes(Ss.Server.compiled(c, ps, rev)))) -> C.Goes(Ss.Server.compiled(c, ps, rev), Behind(ps, c), cl):
  match c:
    case Co.Compiled{+qs, +st, _}:
      C.cut.goes(W.Patches.enqueue(ps, Ed.Packets.of(qs)), Sc.Reply.room(), st, rev, cl, h, f)

def compiled.moved(c: Es.Compiled(), +n: He.Seed(), +ps: P.Pending(), +rev: U32, +cl: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), g: C.Goes(Ss.Server.compiled(c, ps, rev), Behind(ps, c), cl),
  s: State(Wf.Compiled.engine(c), Behind(ps, c), cl, n, ds, h, xs)) -> Moved(Ss.Server.compiled(c, ps, rev), cl, n, ds):
  match c:
    case Co.Compiled{+qs, +st, _}:
      cut.moved(W.Patches.cut(W.Patches.enqueue(ps, Ed.Packets.of(qs)), Sc.Reply.room(), Nil{}), st, rev, W.Patches.enqueue(ps, Ed.Packets.of(qs)), cl, n, ds, h, xs, g, s)

# all that is known once the engine st has compiled
def After(+st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +h: J.Host, +xs: Hp.Patches()) -> Data:
  Has(Behind(ps, Es.Engine.compile(st)), c, He.Next(Es.Engine.compile(st), h), Rev(He.Patches(Es.Engine.compile(st)), xs))

def compile.has(+st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +n: He.Seed(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) -> After(st, ps, c, h, xs):
  (q, w) = s
  behind.has(Es.Engine.compile(st), ps, c, h, xs, compile.nice(st, h, n, ds, q), w)

def has.sized(-ps: P.Pending(), -c: Pa.Pieces(), -h: J.Host, -xs: Hp.Patches(), s: Has(ps, c, h, xs)) -> P.All.sized(P.Waiting(ps)):
  (_, (_, (_, z))) = s
  z

def compile.goes(+st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +h: J.Host, +xs: Hp.Patches(), a: After(st, ps, c, h, xs), f: C.Small(W.Turn.bytes(Ss.Server.compiled(Es.Engine.compile(st), ps, rev)))) ->
  C.Goes(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), Behind(ps, Es.Engine.compile(st)), c):
  compiled.goes(Es.Engine.compile(st), ps, rev, c, has.sized(Behind(ps, Es.Engine.compile(st)), c, He.Next(Es.Engine.compile(st), h), Rev(He.Patches(Es.Engine.compile(st)), xs), a), f)

def compile.moved(+st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +n: He.Seed(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), +s: State(st, ps, c, n, ds, h, xs), f: C.Small(W.Turn.bytes(Ss.Server.compiled(Es.Engine.compile(st), ps, rev)))) ->
  Moved(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), c, n, ds):
  (+q, +w) = s
  +a = {compile.has(st, ps, c, n, ds, h, xs, (q, w)) : After(st, ps, c, h, xs)}
  compiled.moved(Es.Engine.compile(st), n, ps, rev, c, ds, He.Next(Es.Engine.compile(st), h), Rev(He.Patches(Es.Engine.compile(st)), xs), compile.goes(st, rev, ps, c, h, xs, a, f), (He.held.compile(st, h, n, ds, q), a))

# Steps
# -----

def log.moved(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>, +rev: U32, +n: He.Seed(), +st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) ->
  Moved(Sc.Turn.do{W.Reply.of(lg), Sc.Server{st, rev, ps}}, c, n, ds):
  match lg:
    case Some{Some{+cs}}:
      same.moved(Sc.Reply.log{Some{cs}}, rev, n, st, ps, c, ds, h, xs, s, {==})
    case Some{None{}}:
      same.moved(Sc.Reply.log{None{}}, rev, n, st, ps, c, ds, h, xs, s, {==})
    case None{}:
      same.moved(Sc.Reply.unknown{}, rev, n, st, ps, c, ds, h, xs, s, {==})

def state.sized(-st: Es.Engine(), -ps: P.Pending(), -c: Pa.Pieces(), -n: He.Seed(), -ds: G.Book(), -h: J.Host, -xs: Hp.Patches(), s: State(st, ps, c, n, ds, h, xs)) -> P.All.sized(P.Waiting(ps)):
  (_, (_, (_, (_, z)))) = s
  z

# FACT: any command
def step.moved(k: Sc.Cmd, +n: He.Seed(), +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +ds: G.Book(), +h: J.Host, +xs: Hp.Patches(), +s: State(st, ps, c, n, ds, h, xs), f: C.Small(W.Turn.bytes(Ss.Server.step(Sc.Server{st, rev, ps}, k)))) ->
  Moved(Ss.Server.step(Sc.Server{st, rev, ps}, k), c, n, G.Cmd.book(k, ds)):
  match k:
    case Sc.Cmd.load{+p}:
      %Share.share.same(Bk.Book.read(p)) : Moved(W.Server.load(Sh.Read.share(Bk.Book.read(p)), st, rev, ps), c, n, G.Book.loaded(_, ds))
      load.moved(Sh.Read.share(Bk.Book.read(p)), rev, n, st, ps, c, ds, h, xs, s)
    case Sc.Cmd.upsert{+p}:
      %Share.share.same(Bk.Book.read(p)) : Moved(W.Server.upsert(Sh.Read.share(Bk.Book.read(p)), st, rev, ps), c, n, G.Book.upserted(_, ds))
      upsert.moved(Sh.Read.share(Bk.Book.read(p)), rev, n, st, ps, c, ds, h, xs, s)
    case Sc.Cmd.remove{+k0}:
      move.moved(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, U32.inc(rev), U32.inc(rev), n, st, ps, c, ds, h, xs, s)
    case Sc.Cmd.compile{}:
      compile.moved(st, rev, ps, c, n, ds, h, xs, s, f)
    case Sc.Cmd.next{}:
      cut.moved(W.Patches.cut(ps, Sc.Reply.room(), Nil{}), st, rev, ps, c, n, ds, h, xs, C.cut.goes(ps, Sc.Reply.room(), st, rev, c, state.sized(st, ps, c, n, ds, h, xs, s), f), s)
    case Sc.Cmd.log{+s0, +k0}:
      log.moved(Es.Engine.log(st, s0, k0), rev, n, st, ps, c, ds, h, xs, s)
    case Sc.Cmd.work{}:
      same.moved(Sc.Reply.made{Ss.Engine.made(st)}, rev, n, st, ps, c, ds, h, xs, s, {==})
    case Sc.Cmd.halt{}:
      {==}
    case Sc.Cmd.bad{}:
      same.moved(Sc.Reply.no_command{}, rev, n, st, ps, c, ds, h, xs, s, {==})

# All requests
# ------------

# the bytes of the client are the program of a fresh compile of ds2, moved
def Good(+o: Bd.Own, +f: Nat, +ds2: G.Book(), +rs: W.List.of(), +c: Pa.Pieces()) -> Type:
  He.Same(o, f, ds2, A.Module(rs, c))

# the turn tn, and then the requests qs
def turn.good(tn: W.Turn(), +qs: W.List.of(), +m: Nat, +c: Pa.Pieces(), +o: Bd.Own, +f: Nat, +ds: G.Book(), +ds2: G.Book(), mv: Moved(tn, c, He.Seeded(o, f), ds), +done: Yes(G.Replies.are_done(Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)})),
  +small: Yes(G.Replies.are_small(W.Turn.rest(tn, qs, m))), +more: {W.some(qs) == True{} : Bool},
  ih: @+st: Es.Engine() -> @+rev: U32 -> @+ps: P.Pending() -> @+c2: Pa.Pieces() -> @+h: J.Host -> @+xs: Hp.Patches() -> @+s: State(st, ps, c2, He.Seeded(o, f), ds, h, xs) ->
    @+d2: Yes(G.Replies.are_done(W.Answers(qs, m, Sc.Server{st, rev, ps}))) -> @+s2: Yes(G.Replies.are_small(W.Answers(qs, m, Sc.Server{st, rev, ps}))) -> Good(o, f, ds2, W.Answers(qs, m, Sc.Server{st, rev, ps}), c2)) ->
  Good(o, f, ds2, Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}, c):
  match tn:
    case Sc.Turn.halt{+r}:
      Empty.absurd(Good(o, f, ds2, Con{W.Reply.put(r), W.Empties(qs)}, c), K.ff(Empty, (%A.empties.done(qs, W.Reply.put(r), mv) : Yes(_); done)))
    case Sc.Turn.do{+r, Sc.Server{+st, +rev, +ps}}:
      (+h, (+xs, s)) = mv
      ih(st, rev, ps, H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c), h, xs, s, A.done.tail(qs, m, Sc.Server{st, rev, ps}, W.Reply.put(r), more, done), small)

# the requests xs, then C, then after
def Asks(xs: W.List.of(), after: W.List.of()) -> W.List.of():
  List.append(&2, G.Bytes(), xs, Con{G.Compile(), after})

def asks.some(xs: W.List.of(), +after: W.List.of()) -> {W.some(Asks(xs, after)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# an answer too late is no answer
def late(+q: G.Bytes(), +rest: W.List.of(), +as: W.List.of(), +sv: W.Server(), e: {as == Con{q, rest} : W.List.of()}, done: Yes(G.Replies.are_done(W.Answers(as, 0n, sv)))) -> Empty:
  +d = {(%e : Yes(G.Replies.are_done(W.Answers(_, 0n, sv))); done) : Yes(G.Replies.are_done(W.Answers(Con{q, rest}, 0n, sv)))}
  K.ff(Empty, (%A.empties.done(rest, Nil{}, {==}) : Yes(_); (%W.answers.none(q, rest, sv) : Yes(G.Replies.are_done(_)); d) : Yes(G.Replies.are_done(Con{Nil{}, W.Empties(rest)}))))

# the pieces after a compile make a program of a fresh compile, moved
def module.good(+st: Es.Engine(), +ps: P.Pending(), +c: Pa.Pieces(), +o: Bd.Own, +f: Nat, +ds: G.Book(), +ds2: G.Book(), same: Is.Books.same(ds2, ds), +h: J.Host, +xs: Hp.Patches(), q: He.Held(st, h, He.Seeded(o, f), ds), a: After(st, ps, c, h, xs), s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  He.Same(o, f, ds2, E.Client.join(Pk.Host.patches(P.Waiting(Behind(ps, Es.Engine.compile(st))), c))):
  (e, (eh, (nice, _))) = a
  +ys = Rev(He.Patches(Es.Engine.compile(st)), xs)
  +w = Behind(ps, Es.Engine.compile(st))
  +h2 = He.Next(Es.Engine.compile(st), h)
  %Equal.sym(Pa.Pieces(), Pk.Host.patches(P.Waiting(w), c), Hp.Pieces.of(ys), e) : He.Same(o, f, ds2, E.Client.join(_))
  %Equal.sym(G.Bytes(), E.Client.join(Hp.Pieces.of(ys)), J.Host.bytes(Hp.Host.of(ys)), Hp.join.is(ys, nice)) : He.Same(o, f, ds2, _)
  %Equal.sym(J.Host, Hp.Host.of(ys), h2, eh) : He.Same(o, f, ds2, J.Host.bytes(_))
  He.good(st, h, o, f, ds, ds2, same, q, s6, s7, s8)

def small.turn(+tn: W.Turn(), +qs: W.List.of(), +m: Nat, s: Yes(G.Replies.are_small(Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}))) -> C.Small(W.Turn.bytes(tn)):
  K.and.l(Nt.Nat.fits(List.length(&2, Word(8n), W.Turn.bytes(tn))), G.Replies.are_small(W.Turn.rest(tn, qs, m)), s)

def small.rest(+tn: W.Turn(), +qs: W.List.of(), +m: Nat, s: Yes(G.Replies.are_small(Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}))) -> Yes(G.Replies.are_small(W.Turn.rest(tn, qs, m))):
  K.and.r(Nt.Nat.fits(List.length(&2, Word(8n), W.Turn.bytes(tn))), G.Replies.are_small(W.Turn.rest(tn, qs, m)), s)

# C, when the engine has the book ds
def compile.good(+after: W.List.of(), +m: Nat, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +o: Bd.Own, +f: Nat, +ds: G.Book(), +ds2: G.Book(), +same: Is.Books.same(ds2, ds), +h: J.Host, +xs: Hp.Patches(), +s: State(st, ps, c, He.Seeded(o, f), ds, h, xs),
  +once: {G.Requests.have_compile(after) == False{} : Bool}, +done: Yes(G.Replies.are_done(W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}))), +small: Yes(G.Replies.are_small(W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}))),
  s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) -> Good(o, f, ds2, W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}), c):
  +ce = Es.Engine.compile(st)
  +tn = Ss.Server.compiled(ce, ps, rev)
  +w = Behind(ps, ce)
  +e = {A.compile.step(after, m, st, rev, ps) : {W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{W.Turn.bytes(tn), W.Turn.rest(tn, after, m)} : W.List.of()}}
  +d = {(%e : Yes(G.Replies.are_done(_)); done) : Yes(G.Replies.are_done(Con{W.Turn.bytes(tn), W.Turn.rest(tn, after, m)}))}
  +z = {(%e : Yes(G.Replies.are_small(_)); small) : Yes(G.Replies.are_small(Con{W.Turn.bytes(tn), W.Turn.rest(tn, after, m)}))}
  +a = {compile.has(st, ps, c, He.Seeded(o, f), ds, h, xs, s) : After(st, ps, c, h, xs)}
  +g = {compile.goes(st, rev, ps, c, h, xs, a, small.turn(tn, after, m, z)) : C.Goes(tn, w, c)}
  +q = {K.p2.fst(He.Held(st, h, He.Seeded(o, f), ds), Has(ps, c, h, xs), s) : He.Held(st, h, He.Seeded(o, f), ds)}
  +p = E.Client.join(Pk.Host.patches(P.Waiting(w), c))
  %Equal.sym(W.List.of(), W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}), Con{W.Turn.bytes(tn), W.Turn.rest(tn, after, m)}, e) : Good(o, f, ds2, _, c)
  %Equal.sym(G.Bytes(), A.Module(Con{W.Turn.bytes(tn), W.Turn.rest(tn, after, m)}, c), p, A.turn.good(tn, after, m, w, c, p, {==}, g, d, small.rest(tn, after, m, z),
      st2 => rev2 => qs2 => c2 => l2 => e2 => h2 => z2 => d2 => s2 => A.after.good(after, m, st2, rev2, qs2, c2, l2, p, e2, h2, z2, once, d2, s2))) : He.Same(o, f, ds2, _)
  module.good(st, ps, c, o, f, ds, ds2, same, h, xs, q, a, s6, s7, s8)

# the same for the requests as, a name for Asks(xs, after): else a checker computes the replies
def before.of(xs: W.List.of(), t: Nat, +as: W.List.of(), +after: W.List.of(), +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +o: Bd.Own, +f: Nat, +ds: G.Book(), +ds2: G.Book(), +same: Is.Books.same(ds2, G.Requests.book(xs, ds)), +h: J.Host, +ys: Hp.Patches(),
  +s: State(st, ps, c, He.Seeded(o, f), ds, h, ys), +once: {G.Requests.have_compile(after) == False{} : Bool}, +ea: {as == Asks(xs, after) : W.List.of()},
  +done: Yes(G.Replies.are_done(W.Answers(as, t, Sc.Server{st, rev, ps}))), +small: Yes(G.Replies.are_small(W.Answers(as, t, Sc.Server{st, rev, ps}))), s6: Bw.S6(), s7: Bw.S7(), s8: Bw.S8()) ->
  Good(o, f, ds2, W.Answers(as, t, Sc.Server{st, rev, ps}), c):
  match xs t:
    case Nil{} 0n:
      Empty.absurd(Good(o, f, ds2, W.Answers(as, 0n, Sc.Server{st, rev, ps}), c), late(G.Compile(), after, as, Sc.Server{st, rev, ps}, ea, done))
    case Nil{} 1n++m:
      +a = {ea : {as == Con{G.Compile(), after} : W.List.of()}}
      %Equal.sym(W.List.of(), as, Con{G.Compile(), after}, a) : Good(o, f, ds2, W.Answers(_, 1n+m, Sc.Server{st, rev, ps}), c)
      compile.good(after, m, st, rev, ps, c, o, f, ds, ds2, same, h, ys, s, once, (%a : Yes(G.Replies.are_done(W.Answers(_, 1n+m, Sc.Server{st, rev, ps}))); done), (%a : Yes(G.Replies.are_small(W.Answers(_, 1n+m, Sc.Server{st, rev, ps}))); small), s6, s7, s8)
    case Con{+q, +rest} 0n:
      Empty.absurd(Good(o, f, ds2, W.Answers(as, 0n, Sc.Server{st, rev, ps}), c), late(q, Asks(rest, after), as, Sc.Server{st, rev, ps}, ea, done))
    case Con{+q, +rest} 1n++m:
      +k = Sc.Cmd.read(q)
      +tn = Ss.Server.step(Sc.Server{st, rev, ps}, k)
      +qs = Asks(rest, after)
      +e = {ea : {as == Con{q, qs} : W.List.of()}}
      +a = {(%Equal.sym(W.List.of(), as, Con{q, qs}, e) : {W.Answers(_, 1n+m, Sc.Server{st, rev, ps}) == Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)} : W.List.of()}; W.answers.step(q, qs, m, Sc.Server{st, rev, ps})) :
        {W.Answers(as, 1n+m, Sc.Server{st, rev, ps}) == Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)} : W.List.of()}}
      +d = {(%a : Yes(G.Replies.are_done(_)); done) : Yes(G.Replies.are_done(Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}))}
      +z = {(%a : Yes(G.Replies.are_small(_)); small) : Yes(G.Replies.are_small(Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}))}
      %Equal.sym(W.List.of(), W.Answers(as, 1n+m, Sc.Server{st, rev, ps}), Con{W.Turn.bytes(tn), W.Turn.rest(tn, qs, m)}, a) : Good(o, f, ds2, _, c)
      turn.good(tn, qs, m, c, o, f, G.Cmd.book(k, ds), ds2, step.moved(k, He.Seeded(o, f), st, rev, ps, c, ds, h, ys, s, small.turn(tn, qs, m, z)), d, small.rest(tn, qs, m, z), asks.some(rest, after),
        st2 => rev2 => ps2 => c2 => h2 => ys2 => w2 => d2 => s2 =>
          before.of(rest, m, qs, after, st2, rev2, ps2, c2, o, f, G.Cmd.book(k, ds), ds2, same, h2, ys2, w2, once, {==}, d2, s2, s6, s7, s8))
