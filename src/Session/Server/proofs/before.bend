# The compile server: any requests, and then a compile
# ====================================================
#
# After any requests the engine is one of some operations and turns, as law 1 has it, and the
# pieces of the client with those that wait are the pieces of its turns (step.moved). So the
# next compile makes the module of a fresh compile (before.good).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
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
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ./engine.bend as Eg
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# after the turn tn the engine has the book ds
def Moved(tn: Sv.Turn, +c: P.Pieces(), +n: Op.Seed, +ds: Sp.Book()) -> Data:
  match tn:
    case Sv.Turn.halt{r}:
      {Sp.Reply.is_last(Sv.Reply.put(r)) == False{} : Bool}
    case Sv.Turn.do{r, Sv.Server{+st, _, +qs}}:
      +c2 = Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)
      Sigma<&2, &2, Op.Ops(), g => Sigma<&2, &2, Tn.Turns(), us => Sigma<&2, &2, P.Pieces(), bs => K.P2({st == Op.run(g, n) : En.Engine}, K.P2(La.Kept(n, g, us), K.P2({Is.Host.patches(qs, c2) == Tn.Turns.pieces(us, bs) : P.Pieces()}, K.P2(P.All.sized(qs), {Op.book(g) == ds : Sp.Book()}))))>>>

# one move more
def move.moved(+m: Mv.Move, +x: U32, +rev: U32, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +ps: P.Patches(), +c: P.Pieces(), +ds: Sp.Book(), kept: La.Kept(n, h, us), e: {Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(ps),
  eb: {Op.book(Con{Op.Op.move{m}, h}) == ds : Sp.Book()}) -> Moved(Sv.Turn.do{Sv.Reply.ack{x}, Sv.Server{Mv.Move.run(m, Op.run(h, n)), rev, ps}}, c, n, ds):
  (Con{Op.Op.move{m}, h}, (us, (bs, ({==}, (La.a_move_keeps_the_turns(n, h, m, us, kept), (e, (s, eb)))))))

# no move
def same.moved(+r: Sv.Reply, +rev: U32, +n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +ps: P.Patches(), +c: P.Pieces(), kept: La.Kept(n, h, us), e: {Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, s: P.All.sized(ps), q: {Sp.Reply.pieces(Sv.Reply.put(r)) == Nil{} : P.Pieces()}) ->
  Moved(Sv.Turn.do{r, Sv.Server{Op.run(h, n), rev, ps}}, c, n, Op.book(h)):
  (h, (us, (bs, ({==}, (kept, ((%Equal.sym(P.Pieces(), Sp.Reply.pieces(Sv.Reply.put(r)), Nil{}, q) : {Is.Host.patches(ps, Is.Host.pieces(_, c)) == Tn.Turns.pieces(us, bs) : P.Pieces()}; e), (s, {==})))))))

def takes.is(es: List<&2, Bk.Def>) -> {Sv.Defs.upserts(es) == Sp.Book.takes(es) : List<&2, Inc.DefDelta>}:
  match es:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(List<&2, Inc.DefDelta>, List<&2, Inc.DefDelta>, x => Con{Inc.DefDelta.upsert{d}, x}, Sv.Defs.upserts(rest), Sp.Book.takes(rest), takes.is(rest))

def sized.app(as: P.Patches(), +bs: P.Patches(), h: P.All.sized(as), g: P.All.sized(bs)) -> P.All.sized(List.append(&2, Lk.Patch, as, bs)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      (x, y) = h
      (x, sized.app(rest, bs, y, g))

# a part of the patches ps goes out
def cut.moved(k: Sv.Cut, +st: En.Engine, +rev: U32, +ps: P.Patches(), +c: P.Pieces(), +n: Op.Seed, +ds: Sp.Book(), +g: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), h: C.Goes(Sv.Server.cut(k, st, rev), ps, c), e1: {st == Op.run(g, n) : En.Engine}, kept: La.Kept(n, g, us), e: {Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, eb: {Op.book(g) == ds : Sp.Book()}) ->
  Moved(Sv.Server.cut(k, st, rev), c, n, ds):
  match k:
    case Sv.Cut{+xs, Nil{}}:
      (a, x) = h
      (s, _) = x
      (g, (us, (bs, (e1, (kept, (Equal.trans(P.Pieces(), Is.Host.patches(Nil{}, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(Sv.Reply.module{Sv.Patches.put(xs, Nil{})})), c)), Is.Host.patches(ps, c), Tn.Turns.pieces(us, bs), a, e), (s, eb)))))))
    case Sv.Cut{+xs, Con{+p, +rest}}:
      (a, x) = h
      (s, _) = x
      (g, (us, (bs, (e1, (kept, (Equal.trans(P.Pieces(), Is.Host.patches(Con{p, rest}, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(Sv.Reply.part{Sv.Patches.put(xs, Nil{})})), c)), Is.Host.patches(ps, c), Tn.Turns.pieces(us, bs), a, e), (s, eb)))))))

# what the compile c gives goes behind the patches ps that wait
def Behind(ps: P.Patches(), c: En.Compiled) -> P.Patches():
  List.append(&2, Lk.Patch, ps, Eg.Patches.of(c))

def Module(rs: A.List.of(), +c: P.Pieces()) -> Sp.Bytes():
  Is.Host.join(Sp.Client.pieces(rs, c))

# Steps
# -----

# what is known of a server that goes on: its engine, what waits, and what the client has
def Held(+n: Op.Seed, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +ps: P.Patches(), +c: P.Pieces()) -> Data:
  K.P2(La.Kept(n, h, us), K.P2({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps)))

# the runtime is an object of some functions, and fits into a module
def Base.of(+n: Op.Seed, +rs: List<&2, Nt.Fun>) -> Data:
  K.P2({Op.Seed.runtime(n) == Ob.Obj.of(rs) : Ob.Obj}, Lc.Room(n))

def good.of(+n: Op.Seed, +rs: List<&2, Nt.Fun>, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), b: Base.of(n, rs), kept: La.Kept(n, h, us)) -> Lc.Good(En.Engine.compile(Op.run(h, n)), n, h, Op.book(h), Tn.Turns.pieces(us, bs)):
  (_, room) = b
  Lc.compile.good(n, h, Op.book(h), us, bs, room, Ls.same.refl(Op.book(h)), kept)

def compile.goes(+n: Op.Seed, +rs: List<&2, Nt.Fun>, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +rev: U32, +ps: P.Patches(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), f: C.Small(C.Turn.bytes(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev)))) ->
  C.Goes(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Behind(ps, En.Engine.compile(Op.run(h, n))), c):
  (kept, x) = w
  (_, s) = x
  {\{En.Compiled: +qs => +st => _ => g2 => f2 => C.cut.goes(List.append(&2, Lk.Patch, ps, qs), Sv.Reply.room(), st, rev, c, sized.app(ps, qs, s, g2), f2); \{}} : @c2: En.Compiled -> @g2: P.All.sized(Eg.Patches.of(c2)) -> @f2: C.Small(C.Turn.bytes(Sv.Server.compiled(c2, ps, rev))) -> C.Goes(Sv.Server.compiled(c2, ps, rev), Behind(ps, c2), c)}(En.Engine.compile(Op.run(h, n)), {\{Tuple: ew => _ => Eg.compile.sized(n, h, us, rs, ew, kept); \{}} : @b2: Base.of(n, rs) -> P.All.sized(Eg.Patches.of(En.Engine.compile(Op.run(h, n))))}(b), f)

# the requests xs, then C, then after
def Asks(xs: A.List.of(), after: A.List.of()) -> A.List.of():
  List.append(&2, Sp.Bytes(), xs, Con{Sp.Compile(), after})

# the same for the requests as
def late.of(-G: Data, +q: Sp.Bytes(), +rest: A.List.of(), +as: A.List.of(), +sv: Sv.Server, e: {as == Con{q, rest} : A.List.of()}, done: Yes(Sp.Replies.are_done(A.Answers(as, 0n, sv)))) -> G:
  K.ff(G, (%A.empties.done(rest, Nil{}, {==}) : Yes(_); (%A.answers.none(q, rest, sv) : Yes(Sp.Replies.are_done(_)); (%e : Yes(Sp.Replies.are_done(A.Answers(_, 0n, sv))); done)) : Yes(Sp.Replies.are_done(Con{Nil{}, A.Empties(rest)}))))

# the same for the requests as and the book bk. These are names for Asks(xs, after) and
# Sp.Requests.book(xs, Op.book(h)): with those themselves in the claim, a checker computes the
# module on both sides, to compare the claim for Con{q, rest} with that of the step
def before.of(xs: A.List.of(), t: Nat, +as: A.List.of(), +bk: Sp.Book(), +after: A.List.of(), +n: Op.Seed, +rs: List<&2, Nt.Fun>, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +rev: U32, +ps: P.Patches(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +ea: {as == Asks(xs, after) : A.List.of()}, +eb: {Sp.Requests.book(xs, Op.book(h)) == bk : Sp.Book()}, +done: Yes(Sp.Replies.are_done(A.Answers(as, t, Sv.Server{Op.run(h, n), rev, ps}))), +small: Yes(Sp.Replies.are_small(A.Answers(as, t, Sv.Server{Op.run(h, n), rev, ps})))) ->
  {Module(A.Answers(as, t, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), bk) : Sp.Bytes()}:
  match xs t:
    case Nil{} 0n:
      late.of({Module(A.Answers(as, 0n, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), bk) : Sp.Bytes()}, Sp.Compile(), after, as, Sv.Server{Op.run(h, n), rev, ps}, ea, done)
    case Nil{} 1n++m:
      +a = {ea : {as == Con{Sp.Compile(), after} : A.List.of()}}
      %{eb : {Op.book(h) == bk : Sp.Book()}} : {Module(A.Answers(as, 1n+m, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), _) : Sp.Bytes()}
      %Equal.sym(A.List.of(), as, Con{Sp.Compile(), after}, a) : {Module(A.Answers(_, 1n+m, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Op.book(h)) : Sp.Bytes()}
      +st4 = Op.run(h, n)
      +ce = En.Engine.compile(st4)
      +tn3 = Sv.Server.compiled(ce, ps, rev)
      +a3 = {A.compile.step(after, m, st4, rev, ps) : {A.Answers(Con{Sp.Compile(), after}, 1n+m, Sv.Server{st4, rev, ps}) == Con{C.Turn.bytes(tn3), A.Turn.rest(tn3, after, m)} : A.List.of()}}
      +d3 = {(%a3 : Yes(Sp.Replies.are_done(_)); (%a : Yes(Sp.Replies.are_done(A.Answers(_, 1n+m, Sv.Server{Op.run(h, n), rev, ps}))); done)) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn3), A.Turn.rest(tn3, after, m)}))}
      +s5 = {(%a3 : Yes(Sp.Replies.are_small(_)); (%a : Yes(Sp.Replies.are_small(A.Answers(_, 1n+m, Sv.Server{Op.run(h, n), rev, ps}))); small)) : Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn3), A.Turn.rest(tn3, after, m)}))}
      +f = Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn3)))
      +r2 = Sp.Replies.are_small(A.Turn.rest(tn3, after, m))
      +g = {compile.goes(n, rs, h, us, bs, rev, ps, c, b, w, K.and.l(f, r2, s5)) : C.Goes(tn3, Behind(ps, ce), c)}
      +kept5 = {K.p2.fst(La.Kept(n, h, us), K.P2({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps)), w) : La.Kept(n, h, us)}
      +e6 = {K.p2.fst({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps), K.p2.snd(La.Kept(n, h, us), K.P2({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps)), w)) : {Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}}
      %Equal.sym(A.List.of(), A.Answers(Con{Sp.Compile(), after}, 1n+m, Sv.Server{st4, rev, ps}), Con{C.Turn.bytes(tn3), A.Turn.rest(tn3, after, m)}, a3) : {Module(_, c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Op.book(h)) : Sp.Bytes()}
      +p3 = Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Op.book(h))
      A.turn.good(tn3, after, m, Behind(ps, ce), c, p3, (+qs3 = Eg.Patches.of(ce); %Equal.sym(P.Pieces(), Is.Host.patches(List.append(&2, Lk.Patch, ps, qs3), c), Is.Host.patches(qs3, Is.Host.patches(ps, c)), P.patches.app(ps, qs3, c)) : {Is.Host.join(_) == p3 : Sp.Bytes()}; %Equal.sym(P.Pieces(), Is.Host.patches(ps, c), Tn.Turns.pieces(us, bs), e6) : {Is.Host.join(Is.Host.patches(qs3, _)) == p3 : Sp.Bytes()}; {\{En.Compiled: +qs4 => +st3 => +ok => \{Tuple: a2 => _ => (%{{==} : {qs4 == Eg.Patches.of(En.Compiled{qs4, st3, ok}) : P.Patches()}} : {Is.Host.join(Is.Host.patches(_, Tn.Turns.pieces(us, bs))) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Op.book(h)) : Sp.Bytes()}; a2); \{}}; \{}} : @c3: En.Compiled -> @good22: Lc.Good(c3, n, h, Op.book(h), Tn.Turns.pieces(us, bs)) -> {Is.Host.join(Is.Host.patches(Eg.Patches.of(c3), Tn.Turns.pieces(us, bs))) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Op.book(h)) : Sp.Bytes()}}(ce, good.of(n, rs, h, us, bs, b, kept5))), g, d3, K.and.r(f, r2, s5), st22 => rev2 => qs22 => c2 => l2 => e22 => h2 => z2 => d2 => s2 => A.after.good(after, m, st22, rev2, qs22, c2, l2, p3, e22, h2, z2, once, d2, s2))
    case Con{+q, +rest} 0n:
      late.of({Module(A.Answers(as, 0n, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), bk) : Sp.Bytes()}, q, Asks(rest, after), as, Sv.Server{Op.run(h, n), rev, ps}, ea, done)
    case Con{+q, +rest} 1n++m:
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k)
      +qs = Asks(rest, after)
      +e = {ea : {as == Con{q, qs} : A.List.of()}}
      +a = {(%Equal.sym(A.List.of(), as, Con{q, qs}, e) : {A.Answers(_, 1n+m, Sv.Server{Op.run(h, n), rev, ps}) == Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)} : A.List.of()}; A.answers.step(q, qs, m, Sv.Server{Op.run(h, n), rev, ps})) : {A.Answers(as, 1n+m, Sv.Server{Op.run(h, n), rev, ps}) == Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)} : A.List.of()}}
      +d = {(%a : Yes(Sp.Replies.are_done(_)); done) : Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))}
      +s = {(%a : Yes(Sp.Replies.are_small(_)); small) : Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}))}
      +ds = Sp.Cmd.book(k, Op.book(h))
      +p = Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), bk)
      %Equal.sym(A.List.of(), A.Answers(as, 1n+m, Sv.Server{Op.run(h, n), rev, ps}), Con{C.Turn.bytes(tn), A.Turn.rest(tn, qs, m)}, a) : {Module(_, c) == p : Sp.Bytes()}
      {\{Sv.Turn.halt: +r => mv2 => +done2 => +small2 => K.ff({Module(Con{Sv.Reply.put(r), A.Empties(qs)}, c) == p : Sp.Bytes()}, (%A.empties.done(qs, Sv.Reply.put(r), mv2) : Yes(_); done2)); \{Sv.Turn.do: +r => \{Sv.Server: +st2 => +rev3 => +ps3 => \{Tuple: +g5 => \{Tuple: +us3 => \{Tuple: +bs3 => \{Tuple: +e12 => \{Tuple: kept4 => \{Tuple: e5 => \{Tuple: s4 => eb2 => +done2 => +small2 => (%Equal.sym(En.Engine, st2, Op.run(g5, n), e12) : {Module(Con{Sv.Reply.put(r), A.Answers(qs, m, Sv.Server{_, rev3, ps3})}, c) == p : Sp.Bytes()}; before.of(rest, m, qs, bk, after, n, rs, g5, us3, bs3, rev3, ps3, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c), b, (kept4, (e5, s4)), once, {==}, (%Equal.sym(Sp.Book(), Op.book(g5), ds, eb2) : {Sp.Requests.book(rest, _) == bk : Sp.Book()}; {eb : {Sp.Requests.book(rest, ds) == bk : Sp.Book()}}), A.done.tail(qs, m, Sv.Server{Op.run(g5, n), rev3, ps3}, Sv.Reply.put(r), {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @xs2: A.List.of() -> {A.some(Asks(xs2, after)) == True{} : Bool}}(rest), (%e12 : Yes(Sp.Replies.are_done(Con{Sv.Reply.put(r), A.Answers(qs, m, Sv.Server{_, rev3, ps3})})); done2)), (%e12 : Yes(Sp.Replies.are_small(A.Answers(qs, m, Sv.Server{_, rev3, ps3}))); small2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @tn2: Sv.Turn -> @mv2: Moved(tn2, c, n, ds) -> @+done2: Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn2), A.Turn.rest(tn2, qs, m)})) -> @+small2: Yes(Sp.Replies.are_small(A.Turn.rest(tn2, qs, m))) -> {Module(Con{C.Turn.bytes(tn2), A.Turn.rest(tn2, qs, m)}, c) == p : Sp.Bytes()}}(tn, {\{Sv.Cmd.load: +p2 => \{Tuple: kept => \{Tuple: e4 => s3 => f2 => (%Ss.share.same(Bk.Book.read(p2)) : Moved(Sv.Server.load(Sh.Read.share(Bk.Book.read(p2)), Op.run(h, n), rev, ps), c, n, Sp.Book.loaded(_, Op.book(h))); {\{Some: +es => move.moved(Mv.Move.load{es}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, es, kept, e4, s3, {==}); \{None: same.moved(Sv.Reply.no_book{}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}} : @b2: Maybe<Sp.Book()> -> Moved(Sv.Server.load(b2, Op.run(h, n), rev, ps), c, n, Sp.Book.loaded(b2, Op.book(h)))}(Sh.Read.share(Bk.Book.read(p2)))); \{}}; \{}}; \{Sv.Cmd.upsert: +p2 => \{Tuple: kept => \{Tuple: e4 => s3 => f2 => (%Ss.share.same(Bk.Book.read(p2)) : Moved(Sv.Server.upsert(Sh.Read.share(Bk.Book.read(p2)), Op.run(h, n), rev, ps), c, n, Sp.Book.upserted(_, Op.book(h))); {\{Some: +es2 => move.moved(Mv.Move.edit{Sv.Defs.upserts(es2)}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, Sp.Book.upserted(Some{es2}, Op.book(h)), kept, e4, s3, Equal.cong(List<&2, Inc.DefDelta>, Sp.Book(), x2 => Inc.Book.apply_deltas(Op.book(h), x2), Sv.Defs.upserts(es2), Sp.Book.takes(es2), takes.is(es2))); \{None: same.moved(Sv.Reply.no_book{}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}} : @b3: Maybe<Sp.Book()> -> Moved(Sv.Server.upsert(b3, Op.run(h, n), rev, ps), c, n, Sp.Book.upserted(b3, Op.book(h)))}(Sh.Read.share(Bk.Book.read(p2)))); \{}}; \{}}; \{Sv.Cmd.remove: +k0 => \{Tuple: kept => \{Tuple: e4 => s3 => f2 => move.moved(Mv.Move.edit{[Inc.DefDelta.remove{k0}]}, U32.inc(rev), U32.inc(rev), n, h, us, bs, ps, c, Inc.Book.apply_deltas(Op.book(h), [Inc.DefDelta.remove{k0}]), kept, e4, s3, {==}); \{}}; \{}}; \{Sv.Cmd.compile: +w3 => f2 => (+g4 = {compile.goes(n, rs, h, us, bs, rev, ps, c, b, w3, f2) : C.Goes(Sv.Server.compiled(En.Engine.compile(Op.run(h, n)), ps, rev), Behind(ps, En.Engine.compile(Op.run(h, n))), c)}; +kept2 = {K.p2.fst(La.Kept(n, h, us), K.P2({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps)), w3) : La.Kept(n, h, us)}; +e2 = {K.p2.fst({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps), K.p2.snd(La.Kept(n, h, us), K.P2({Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}, P.All.sized(ps)), w3)) : {Is.Host.patches(ps, c) == Tn.Turns.pieces(us, bs) : P.Pieces()}}; {\{En.Compiled: +qs2 => +st => _ => g3 => \{Tuple: _ => \{Tuple: +g2 => \{Tuple: +us22 => \{Tuple: +bs22 => \{Tuple: +e1 => \{Tuple: +ek => \{Tuple: +ep => k2 => cut.moved(Sv.Patches.cut(List.append(&2, Lk.Patch, ps, qs2), Sv.Reply.room(), Nil{}), st, rev, List.append(&2, Lk.Patch, ps, qs2), c, n, Op.book(h), g2, us22, bs22, g3, e1, k2, Equal.trans(P.Pieces(), Is.Host.patches(List.append(&2, Lk.Patch, ps, qs2), c), Is.Host.patches(qs2, Is.Host.patches(ps, c)), Tn.Turns.pieces(us22, bs22), P.patches.app(ps, qs2, c), (%Equal.sym(P.Pieces(), Is.Host.patches(ps, c), Tn.Turns.pieces(us, bs), e2) : {Is.Host.patches(qs2, _) == Tn.Turns.pieces(us22, bs22) : P.Pieces()}; ep)), ek); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c22: En.Compiled -> @g3: C.Goes(Sv.Server.compiled(c22, ps, rev), Behind(ps, c22), c) -> @good2: Lc.Good(c22, n, h, Op.book(h), Tn.Turns.pieces(us, bs)) -> Moved(Sv.Server.compiled(c22, ps, rev), c, n, Op.book(h))}(En.Engine.compile(Op.run(h, n)), g4, good.of(n, rs, h, us, bs, b, kept2))); \{Sv.Cmd.next: \{Tuple: kept3 => \{Tuple: e3 => +s22 => f2 => cut.moved(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), Op.run(h, n), rev, ps, c, n, Op.book(h), h, us, bs, C.cut.goes(ps, Sv.Reply.room(), Op.run(h, n), rev, c, s22, f2), {==}, kept3, e3, {==}); \{}}; \{}}; \{Sv.Cmd.log: +s0 => +k0 => \{Tuple: kept => \{Tuple: e4 => s3 => f2 => {\{Some: \{Some: +cs => same.moved(Sv.Reply.log{Some{cs}}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{None: same.moved(Sv.Reply.log{None{}}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}}; \{None: same.moved(Sv.Reply.unknown{}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}} : @lg2: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>> -> Moved(Sv.Turn.do{Sv.Reply.of(lg2), Sv.Server{Op.run(h, n), rev, ps}}, c, n, Op.book(h))}(En.Engine.log(Op.run(h, n), s0, k0)); \{}}; \{}}; \{Sv.Cmd.work: \{Tuple: kept => \{Tuple: e4 => s3 => f2 => same.moved(Sv.Reply.made{Sv.Engine.made(Op.run(h, n))}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}; \{}}; \{Sv.Cmd.halt: +w3 => f2 => {==}; \{Sv.Cmd.bad: \{Tuple: kept => \{Tuple: e4 => s3 => f2 => same.moved(Sv.Reply.no_command{}, rev, n, h, us, bs, ps, c, kept, e4, s3, {==}); \{}}; \{}}; \{}}}}}}}}}} : @k3: Sv.Cmd -> @+w3: Held(n, h, us, bs, ps, c) -> @f2: C.Small(C.Turn.bytes(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k3))) -> Moved(Sv.Server.step(Sv.Server{Op.run(h, n), rev, ps}, k3), c, n, Sp.Cmd.book(k3, Op.book(h)))}(k, w, K.and.l(Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn))), Sp.Replies.are_small(A.Turn.rest(tn, qs, m)), s)), d, K.and.r(Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn))), Sp.Replies.are_small(A.Turn.rest(tn, qs, m)), s))

# FACT: any requests, then C, then any others but C
def before.good(+xs: A.List.of(), +t: Nat, +after: A.List.of(), +n: Op.Seed, +rs: List<&2, Nt.Fun>, +h: Op.Ops(), +us: Tn.Turns(), +bs: P.Pieces(), +rev: U32, +ps: P.Patches(), +c: P.Pieces(), +b: Base.of(n, rs), +w: Held(n, h, us, bs, ps, c), +once: {Sp.Requests.have_compile(after) == False{} : Bool},
  +done: Yes(Sp.Replies.are_done(A.Answers(Asks(xs, after), t, Sv.Server{Op.run(h, n), rev, ps}))), +small: Yes(Sp.Replies.are_small(A.Answers(Asks(xs, after), t, Sv.Server{Op.run(h, n), rev, ps})))) ->
  {Module(A.Answers(Asks(xs, after), t, Sv.Server{Op.run(h, n), rev, ps}), c) == Bui.Book.build(Op.Seed.runtime(n), Op.Seed.fuel(n), Sp.Requests.book(xs, Op.book(h))) : Sp.Bytes()}:
  before.of(xs, t, Asks(xs, after), Sp.Requests.book(xs, Op.book(h)), after, n, rs, h, us, bs, rev, ps, c, b, w, once, {==}, {==}, done, small)
