# The SPIR-V compile server: after a compile
# ==========================================
#
# after.bend for the packets of SPIR-V.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Targets/Spirv/edits.bend as E
import ../../pieces.bend as H
import ../core.bend as Sc
import ../contract.bend as G
import ../spirv.bend as Ss
import ./parts.bend as Pa
import ./spirv_words.bend as W
import ./packets.bend as Pk
import ./packets_spirv.bend as P
import ./client_spirv.bend as C

# The replies of a server
# -----------------------

# FACT: an empty reply is no last part
def empties.done(qs: W.List.of(), +l: G.Bytes(), no: {G.Reply.is_last(l) == False{} : Bool}) -> {G.Replies.are_done(Con{l, W.Empties(qs)}) == False{} : Bool}:
  match qs:
    case Nil{}: no
    case Con{+q, Nil{}}: {==}
    case Con{+q, Con{+x, +rest}}: empties.done(Con{x, rest}, Nil{}, {==})

# After a compile
# ---------------

def Module(rs: W.List.of(), +c: Pa.Pieces()) -> G.Bytes():
  E.Client.join(H.Client.pieces(rs, c))

# after a last part nothing waits
def end.good(ps: P.Pending(), +c: Pa.Pieces(), +l: G.Bytes(), +p: G.Bytes(), e: {E.Client.join(Pk.Host.patches(P.Waiting(ps), c)) == p : G.Bytes()}, z: Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(l)), C.None.left(ps))), done: Pa.Yes(G.Reply.is_last(l))) -> {E.Client.join(c) == p : G.Bytes()}:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}: e
    case Qu.Queue{Nil{}, Con{_, _}}:
      K.ff({E.Client.join(c) == p : G.Bytes()}, (%done : Pa.Yes(Bool.or(Bool.not(_), False{})); z : Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(l)), False{}))))
    case Qu.Queue{Con{_, _}, _}:
      K.ff({E.Client.join(c) == p : G.Bytes()}, (%done : Pa.Yes(Bool.or(Bool.not(_), False{})); z : Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(l)), False{}))))

# the turn tn, and then the requests rest
def turn.good(tn: W.Turn(), +rest: W.List.of(), +m: Nat, +ps: P.Pending(), +c: Pa.Pieces(), +p: G.Bytes(), +e: {E.Client.join(Pk.Host.patches(P.Waiting(ps), c)) == p : G.Bytes()}, g: C.Goes(tn, ps, c), +done: Pa.Yes(G.Replies.are_done(Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)})), +small: Pa.Yes(G.Replies.are_small(W.Turn.rest(tn, rest, m))),
  ih: @+st: Es.Engine() -> @+rev: U32 -> @+qs: P.Pending() -> @+c2: Pa.Pieces() -> @+l: G.Bytes() -> @+e2: {E.Client.join(Pk.Host.patches(P.Waiting(qs), c2)) == p : G.Bytes()} -> @+h2: P.All.sized(P.Waiting(qs)) -> @+z2: Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(l)), C.None.left(qs))) ->
    @+d2: Pa.Yes(G.Replies.are_done(Con{l, W.Answers(rest, m, Sc.Server{st, rev, qs})})) -> @+s2: Pa.Yes(G.Replies.are_small(W.Answers(rest, m, Sc.Server{st, rev, qs}))) -> {Module(W.Answers(rest, m, Sc.Server{st, rev, qs}), c2) == p : G.Bytes()}) ->
  {Module(Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}, c) == p : G.Bytes()}:
  match tn:
    case Sc.Turn.halt{+r}:
      K.ff({Module(Con{W.Reply.put(r), W.Empties(rest)}, c) == p : G.Bytes()}, (%empties.done(rest, W.Reply.put(r), g) : Pa.Yes(_); done))
    case Sc.Turn.do{+r, Sc.Server{+st, +rev, +qs}}:
      (e1, x) = g
      (h2, z2) = x
      ih(st, rev, qs, H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c), W.Reply.put(r), Equal.trans(G.Bytes(), E.Client.join(Pk.Host.patches(P.Waiting(qs), H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c))), E.Client.join(Pk.Host.patches(P.Waiting(ps), c)), p,
        Equal.cong(Pa.Pieces(), G.Bytes(), y => E.Client.join(y), Pk.Host.patches(P.Waiting(qs), H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c)), Pk.Host.patches(P.Waiting(ps), c), e1), e), h2, z2, done, small)

# FACT: when all patches together make the module p, a client that has got a last part has p.
# l: the last reply so far
def after.good(qs: W.List.of(), t: Nat, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), +l: G.Bytes(), +p: G.Bytes(), +e: {E.Client.join(Pk.Host.patches(P.Waiting(ps), c)) == p : G.Bytes()}, +h: P.All.sized(P.Waiting(ps)), +z: Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(l)), C.None.left(ps))),
  +once: {G.Requests.have_compile(qs) == False{} : Bool}, +done: Pa.Yes(G.Replies.are_done(Con{l, W.Answers(qs, t, Sc.Server{st, rev, ps})})), +small: Pa.Yes(G.Replies.are_small(W.Answers(qs, t, Sc.Server{st, rev, ps})))) ->
  {Module(W.Answers(qs, t, Sc.Server{st, rev, ps}), c) == p : G.Bytes()}:
  match qs t:
    case Nil{} _: end.good(ps, c, l, p, e, z, done)
    case Con{+q, +rest} 0n:
      K.ff({Module(W.Answers(Con{q, rest}, 0n, Sc.Server{st, rev, ps}), c) == p : G.Bytes()},
        (%empties.done(rest, Nil{}, {==}) : Pa.Yes(_); (%W.answers.none(q, rest, Sc.Server{st, rev, ps}) : Pa.Yes(G.Replies.are_done(Con{l, _})); done) : Pa.Yes(G.Replies.are_done(Con{l, Con{Nil{}, W.Empties(rest)}}))))
    case Con{+q, +rest} 1n++m:
      +sv = {Sc.Server{st, rev, ps} : W.Server()}
      +k = Sc.Cmd.read(q)
      +tn = Ss.Server.step(sv, k)
      +a = {W.answers.step(q, rest, m, sv) : {W.Answers(Con{q, rest}, 1n+m, sv) == Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)} : W.List.of()}}
      +d = {(%a : Pa.Yes(G.Replies.are_done(Con{l, _})); done) : Pa.Yes(G.Replies.are_done(Con{l, Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}}))}
      +s = {(%a : Pa.Yes(G.Replies.are_small(_)); small) : Pa.Yes(G.Replies.are_small(Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}))}
      +f = Nt.Nat.fits(List.length(&2, Word(8n), W.Turn.bytes(tn)))
      +r = G.Replies.are_small(W.Turn.rest(tn, rest, m))
      %Equal.sym(W.List.of(), W.Answers(Con{q, rest}, 1n+m, sv), Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}, a) : {Module(_, c) == p : G.Bytes()}
      turn.good(tn, rest, m, ps, c, p, e, C.step.goes(k, st, rev, ps, c, h, Bo.or.f.l(G.Cmd.is_compile(k), G.Requests.have_compile(rest), once), K.and.l(f, r, s)), d, K.and.r(f, r, s),
        st2 => rev2 => qs2 => c2 => l2 => e2 => h2 => z2 => d2 => s2 => after.good(rest, m, st2, rev2, qs2, c2, l2, p, e2, h2, z2, Bo.or.f.r(G.Cmd.is_compile(k), G.Requests.have_compile(rest), once), d2, s2))

# FACT: when there are more requests, the last reply is one of theirs
def done.tail(qs: W.List.of(), t: Nat, +sv: W.Server(), +l: G.Bytes(), h: {W.some(qs) == True{} : Bool}, d: Pa.Yes(G.Replies.are_done(Con{l, W.Answers(qs, t, sv)}))) -> Pa.Yes(G.Replies.are_done(W.Answers(qs, t, sv))):
  match qs t:
    case Nil{} _:
      K.ff(Pa.Yes(G.Replies.are_done(Nil{})), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(W.List.of(), W.Answers(Con{q, rest}, 0n, sv), Con{Nil{}, W.Empties(rest)}, W.answers.none(q, rest, sv)) : Pa.Yes(G.Replies.are_done(_))
      (%W.answers.none(q, rest, sv) : Pa.Yes(G.Replies.are_done(Con{l, _})); d)
    case Con{+q, +rest} 1n++m:
      +tn = Ss.Server.step(sv, Sc.Cmd.read(q))
      %Equal.sym(W.List.of(), W.Answers(Con{q, rest}, 1n+m, sv), Con{W.Turn.bytes(tn), W.Turn.rest(tn, rest, m)}, W.answers.step(q, rest, m, sv)) : Pa.Yes(G.Replies.are_done(_))
      (%W.answers.step(q, rest, m, sv) : Pa.Yes(G.Replies.are_done(Con{l, _})); d)

# the replies to C and to what comes after it
def compile.step(+after: W.List.of(), +m: Nat, +st: Es.Engine(), +rev: U32, +ps: P.Pending()) ->
  {W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{W.Turn.bytes(Ss.Server.compiled(Es.Engine.compile(st), ps, rev)), W.Turn.rest(Ss.Server.compiled(Es.Engine.compile(st), ps, rev), after, m)} : W.List.of()}:
  %W.read.compile() : {W.Answers(Con{G.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{W.Turn.bytes(Ss.Server.step(Sc.Server{st, rev, ps}, _)), W.Turn.rest(Ss.Server.step(Sc.Server{st, rev, ps}, _), after, m)} : W.List.of()}
  W.answers.step(G.Compile(), after, m, Sc.Server{st, rev, ps})
