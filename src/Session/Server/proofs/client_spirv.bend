# The SPIR-V compile server: a client after one step
# ==================================================
#
# client.bend for the packets of SPIR-V.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/limits.bend as Li
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../pieces.bend as H
import ../core.bend as Sc
import ../contract.bend as G
import ../share.bend as Sh
import ../spirv.bend as Ss
import ./parts.bend as Pa
import ./spirv_words.bend as W
import ./packets.bend as Pk
import ./packets_spirv.bend as P

def None.left(ps: P.Pending()) -> Bool:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}:
      True{}
    case _:
      False{}

def Small(b: G.Bytes()) -> Data:
  Pa.Yes(Nt.Nat.fits(List.length(&2, Word(8n), b)))

# the turn t, when the patches ps waited and the client had the pieces c. The last part of a
# module leaves no patch
def Goes(t: W.Turn(), +ps: P.Pending(), +c: Pa.Pieces()) -> Data:
  match t:
    case Sc.Turn.halt{r}:
      {G.Reply.is_last(W.Reply.put(r)) == False{} : Bool}
    case Sc.Turn.do{+r, Sc.Server{_, _, +qs}}:
      K.P2({Pk.Host.patches(P.Waiting(qs), H.Host.pieces(H.Reply.pieces(W.Reply.put(r)), c)) == Pk.Host.patches(P.Waiting(ps), c) : Pa.Pieces()},
        K.P2(P.All.sized(P.Waiting(qs)), Pa.Yes(Bool.or(Bool.not(G.Reply.is_last(W.Reply.put(r))), None.left(qs)))))

# Cuts
# ----

def Cut.sized(k: Sc.Cut<Ed.Packet>) -> Data:
  match k:
    case Sc.Cut{xs, ps}:
      K.P2(P.All.sized(xs), P.All.sized(P.Waiting(ps)))

def cut.sized.go(rotations: Nat, front: P.Patches(), back: P.Patches(), room: Nat, +r: P.Patches(),
  h: P.All.sized(P.Waiting(Qu.Queue{front, back})), g: P.All.sized(r)) ->
  Cut.sized(Sc.Patches.drain(~Ed.Packet, ~Ed.Packet.room, rotations, front, back, room, r)):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Ed.Packet, Con{p, ps}, Nil{})
      cut.sized.go(n, bs, Nil{}, left, r,
        (%Equal.sym(P.Patches(), K.app(Ed.Packet, bs, Nil{}), bs, K.app.nil(Ed.Packet, bs)) : P.All.sized(_); h), g)
    case +n Con{+p, +rest} +tail 1n++m:
      (a, b) = h
      cut.sized.go(n, rest, tail, Nat.sub(1n+m, Ed.Packet.room(p)), Con{p, r}, b, (a, g))
    case 1n+_ Nil{} Nil{} _:
      (g, h)
    case 0n Nil{} _ _:
      (g, h)
    case _ Con{_, _} _ 0n:
      (g, h)

def cut.sized(ps: P.Pending(), +room: Nat, +r: P.Patches(), h: P.All.sized(P.Waiting(ps)), g: P.All.sized(r)) -> Cut.sized(W.Patches.cut(ps, room, r)):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.sized.go(1n, f, b, room, r, h, g)

def small.tail(+b: Word(8n), +p: G.Bytes(), h: Small(Con{b, p})) -> Pa.Yes(N.fits(Nu.n32(), Pa.Len(p))):
  N.fits.pred(Nu.n32(), Pa.Len(p), (%Li.fits.eq(1n+Pa.Len(p)) : Pa.Yes(_); h))

# what a client reads out of the part of the patches xs, with the letter l
def part.pieces(+xs: P.Patches(), +c: Pa.Pieces(), +h: P.All.sized(xs), +f: Pa.Yes(N.fits(Nu.n32(), Pa.Len(Pk.Patches.put(xs, Nil{}))))) ->
  {H.Host.pieces(H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})), c) == P.Host(xs, c) : Pa.Pieces()}:
  %Equal.sym(Pa.Pieces(), H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})), P.All(xs, Nil{}), P.part.read(xs, h, f)) : {H.Host.pieces(_, c) == P.Host(xs, c) : Pa.Pieces()}
  P.host.all(xs, Nil{}, c)

def cut.of(k: Sc.Cut<Ed.Packet>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), h: Cut.sized(k), e: {P.Cut.host(k, c) == Pk.Host.patches(P.Waiting(ps), c) : Pa.Pieces()}, f: Small(W.Turn.bytes(W.Server.cut(k, st, rev)))) -> Goes(W.Server.cut(k, st, rev), ps, c):
  match k:
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Nil{}}}:
      (+a, _) = h
      ((%Equal.sym(Pa.Pieces(), H.Host.pieces(H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(77), Pk.Patches.put(xs, Nil{}), f))) :
          {_ == Pk.Host.patches(P.Waiting(ps), c) : Pa.Pieces()}; e), (Unit{}, {==}))
    case Sc.Cut{+xs, Qu.Queue{Con{+p, +rest}, +bt}}:
      (+a, b) = h
      ((%Equal.sym(Pa.Pieces(), H.Host.pieces(H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(84), Pk.Patches.put(xs, Nil{}), f))) :
          {Pk.Host.patches(P.Waiting(Qu.Queue{Con{p, rest}, bt}), _) == Pk.Host.patches(P.Waiting(ps), c) : Pa.Pieces()}; e), (b, {==}))
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Con{+p, +rest}}}:
      (+a, b) = h
      ((%Equal.sym(Pa.Pieces(), H.Host.pieces(H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(84), Pk.Patches.put(xs, Nil{}), f))) :
          {Pk.Host.patches(P.Waiting(Qu.Queue{Nil{}, Con{p, rest}}), _) == Pk.Host.patches(P.Waiting(ps), c) : Pa.Pieces()}; e), (b, {==}))

# FACT: a part of the patches ps
def cut.goes(+ps: P.Pending(), +room: Nat, +st: Es.Engine(), +rev: U32, +c: Pa.Pieces(), h: P.All.sized(P.Waiting(ps)), f: Small(W.Turn.bytes(W.Server.cut(W.Patches.cut(ps, room, Nil{}), st, rev)))) -> Goes(W.Server.cut(W.Patches.cut(ps, room, Nil{}), st, rev), ps, c):
  cut.of(W.Patches.cut(ps, room, Nil{}), st, rev, ps, c, cut.sized(ps, room, Nil{}, h, Unit{}), P.cut.host(ps, room, Nil{}, c), f)

# Steps
# -----

# a reply without a letter of a part leaves all as it was
def Same(+r: Sc.Reply<Sc.Made>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces()) -> Data:
  Goes(Sc.Turn.do{r, Sc.Server{st, rev, ps}}, ps, c)

def ack.goes(+x: U32, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Same(Sc.Reply.ack{x}, st, rev, ps, c):
  ({==}, (h, {==}))

def load.goes(ds: Maybe<List<&2, Bk.Def>>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Goes(W.Server.load(ds, st, rev, ps), ps, c):
  match ds:
    case Some{+es}:
      ack.goes(U32.inc(rev), Es.Engine.load(es, st), U32.inc(rev), ps, c, h)
    case None{}:
      ({==}, (h, {==}))

def upsert.goes(ds: Maybe<List<&2, Bk.Def>>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Goes(W.Server.upsert(ds, st, rev, ps), ps, c):
  match ds:
    case Some{+es}:
      ack.goes(U32.inc(rev), Es.Engine.edit(Sc.Defs.upserts(es), st), U32.inc(rev), ps, c, h)
    case None{}:
      ({==}, (h, {==}))

def log.goes(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +c: Pa.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Same(W.Reply.of(lg), st, rev, ps, c):
  match lg:
    case Some{Some{+cs}}:
      ({==}, (h, {==}))
    case Some{None{}}:
      ({==}, (h, {==}))
    case None{}:
      ({==}, (h, {==}))

# FACT: any step but a compile
def step.goes(c: Sc.Cmd, +st: Es.Engine(), +rev: U32, +ps: P.Pending(), +cl: Pa.Pieces(), h: P.All.sized(P.Waiting(ps)), no: {G.Cmd.is_compile(c) == False{} : Bool}, f: Small(W.Turn.bytes(Ss.Server.step(Sc.Server{st, rev, ps}, c)))) -> Goes(Ss.Server.step(Sc.Server{st, rev, ps}, c), ps, cl):
  match c:
    case Sc.Cmd.load{+p}:
      load.goes(Sh.Read.share(Bk.Book.read(p)), st, rev, ps, cl, h)
    case Sc.Cmd.upsert{+p}:
      upsert.goes(Sh.Read.share(Bk.Book.read(p)), st, rev, ps, cl, h)
    case Sc.Cmd.remove{+k}:
      ack.goes(U32.inc(rev), Es.Engine.edit([Inc.DefDelta.remove{k}], st), U32.inc(rev), ps, cl, h)
    case Sc.Cmd.compile{}:
      K.ft(Goes(Ss.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.compile{}), ps, cl), no)
    case Sc.Cmd.next{}:
      cut.goes(ps, Sc.Reply.room(), st, rev, cl, h, f)
    case Sc.Cmd.log{+s, +k}:
      log.goes(Es.Engine.log(st, s, k), st, rev, ps, cl, h)
    case Sc.Cmd.work{}:
      ({==}, (h, {==}))
    case Sc.Cmd.halt{}:
      {==}
    case Sc.Cmd.bad{}:
      ({==}, (h, {==}))

