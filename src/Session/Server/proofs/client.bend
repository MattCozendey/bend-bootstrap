# The compile server: a client after one step
# ===========================================
#
# Of the patches that wait, a client has some; the others are still at the server. A step that
# is no compile changes nothing in both together (step.goes).

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Compiler/Native/proofs/limits.bend as Li
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../core.bend as Sc
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ../../../Shared/proofs/nums.bend as Nu

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def None.left(ps: P.Pending()) -> Bool:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}:
      True{}
    case _:
      False{}

def Small(b: Sp.Bytes()) -> Data:
  Yes(Nt.Nat.fits(List.length(&2, Word(8n), b)))

# the bytes of the reply of a turn
def Turn.bytes(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>) -> Sp.Bytes():
  match t:
    case Sc.Turn.halt{r}:
      Sv.Reply.put(r)
    case Sc.Turn.do{r, _}:
      Sv.Reply.put(r)

# the turn t, when the patches ps waited and the client had the pieces c. The last part of a
# module leaves no patch
def Goes(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +ps: P.Pending(), +c: P.Pieces()) -> Data:
  match t:
    case Sc.Turn.halt{r}:
      {Sp.Reply.is_last(Sv.Reply.put(r)) == False{} : Bool}
    case Sc.Turn.do{+r, Sc.Server{_, _, +qs}}:
      K.P2({Is.Host.patches(P.Waiting(qs), Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)) == Is.Host.patches(P.Waiting(ps), c) : P.Pieces()},
        K.P2(P.All.sized(P.Waiting(qs)), Yes(Bool.or(Bool.not(Sp.Reply.is_last(Sv.Reply.put(r))), None.left(qs)))))

# Cuts
# ----

def Cut.sized(k: Sc.Cut<Lk.Patch>) -> Data:
  match k:
    case Sc.Cut{xs, ps}:
      K.P2(P.All.sized(xs), P.All.sized(P.Waiting(ps)))

def cut.sized.go(rotations: Nat, front: P.Patches(), back: P.Patches(), room: Nat, +r: P.Patches(),
  h: P.All.sized(P.Waiting(Qu.Queue{front, back})), g: P.All.sized(r)) ->
  Cut.sized(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, rotations, front, back, room, r)):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Lk.Patch, Con{p, ps}, Nil{})
      cut.sized.go(n, bs, Nil{}, left, r,
        (%Equal.sym(P.Patches(), K.app(Lk.Patch, bs, Nil{}), bs, K.app.nil(Lk.Patch, bs)) : P.All.sized(_); h), g)
    case +n Con{+p, +rest} +tail 1n++m:
      (a, b) = h
      cut.sized.go(n, rest, tail, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}, b, (a, g))
    case 1n+_ Nil{} Nil{} _:
      (g, h)
    case 0n Nil{} _ _:
      (g, h)
    case _ Con{_, _} _ 0n:
      (g, h)

def cut.sized(ps: P.Pending(), +room: Nat, +r: P.Patches(), h: P.All.sized(P.Waiting(ps)), g: P.All.sized(r)) -> Cut.sized(Sv.Patches.cut(ps, room, r)):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.sized.go(1n, f, b, room, r, h, g)

def small.tail(+b: Word(8n), +p: Sp.Bytes(), h: Small(Con{b, p})) -> Yes(N.fits(Nu.n32(), P.Len(p))):
  N.fits.pred(Nu.n32(), P.Len(p), (%Li.fits.eq(1n+P.Len(p)) : Yes(_); h))

# what a client reads out of the part of the patches xs, with the letter l
def part.pieces(+xs: P.Patches(), +c: P.Pieces(), +h: P.All.sized(xs), +f: Yes(N.fits(Nu.n32(), P.Len(Sv.Patches.put(xs, Nil{}))))) ->
  {Is.Host.pieces(Sp.Pieces.read(P.Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), c) == P.Host(xs, c) : P.Pieces()}:
  %Equal.sym(P.Pieces(), Sp.Pieces.read(P.Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), P.All(xs, Nil{}), P.part.read(xs, h, f)) : {Is.Host.pieces(_, c) == P.Host(xs, c) : P.Pieces()}
  P.host.all(xs, Nil{}, c)

def cut.of(k: Sc.Cut<Lk.Patch>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), h: Cut.sized(k), e: {P.Cut.host(k, c) == Is.Host.patches(P.Waiting(ps), c) : P.Pieces()}, f: Small(Turn.bytes(Sv.Server.cut(k, st, rev)))) -> Goes(Sv.Server.cut(k, st, rev), ps, c):
  match k:
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Nil{}}}:
      (+a, _) = h
      ((%Equal.sym(P.Pieces(), Is.Host.pieces(Sp.Pieces.read(P.Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(77), Sv.Patches.put(xs, Nil{}), f))) :
          {_ == Is.Host.patches(P.Waiting(ps), c) : P.Pieces()}; e), (Unit{}, {==}))
    case Sc.Cut{+xs, Qu.Queue{Con{+p, +rest}, +bt}}:
      (+a, b) = h
      ((%Equal.sym(P.Pieces(), Is.Host.pieces(Sp.Pieces.read(P.Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(84), Sv.Patches.put(xs, Nil{}), f))) :
          {Is.Host.patches(P.Waiting(Qu.Queue{Con{p, rest}, bt}), _) == Is.Host.patches(P.Waiting(ps), c) : P.Pieces()}; e), (b, {==}))
    case Sc.Cut{+xs, Qu.Queue{Nil{}, Con{+p, +rest}}}:
      (+a, b) = h
      ((%Equal.sym(P.Pieces(), Is.Host.pieces(Sp.Pieces.read(P.Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), c), P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(84), Sv.Patches.put(xs, Nil{}), f))) :
          {Is.Host.patches(P.Waiting(Qu.Queue{Nil{}, Con{p, rest}}), _) == Is.Host.patches(P.Waiting(ps), c) : P.Pieces()}; e), (b, {==}))

# FACT: a part of the patches ps
def cut.goes(+ps: P.Pending(), +room: Nat, +st: En.Engine, +rev: U32, +c: P.Pieces(), h: P.All.sized(P.Waiting(ps)), f: Small(Turn.bytes(Sv.Server.cut(Sv.Patches.cut(ps, room, Nil{}), st, rev)))) -> Goes(Sv.Server.cut(Sv.Patches.cut(ps, room, Nil{}), st, rev), ps, c):
  cut.of(Sv.Patches.cut(ps, room, Nil{}), st, rev, ps, c, cut.sized(ps, room, Nil{}, h, Unit{}), P.cut.host(ps, room, Nil{}, c), f)

# Steps
# -----

# a reply without a letter of a part leaves all as it was
def Same(+r: Sc.Reply<Sv.Made>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces()) -> Data:
  Goes(Sc.Turn.do{r, Sc.Server{st, rev, ps}}, ps, c)

def ack.goes(+x: U32, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Same(Sc.Reply.ack{x}, st, rev, ps, c):
  ({==}, (h, {==}))

def load.goes(ds: Maybe<List<&2, Bk.Def>>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Goes(Sv.Server.load(ds, st, rev, ps), ps, c):
  match ds:
    case Some{+es}:
      ack.goes(U32.inc(rev), En.Engine.load(es, st), U32.inc(rev), ps, c, h)
    case None{}:
      ({==}, (h, {==}))

def upsert.goes(ds: Maybe<List<&2, Bk.Def>>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Goes(Sv.Server.upsert(ds, st, rev, ps), ps, c):
  match ds:
    case Some{+es}:
      ack.goes(U32.inc(rev), En.Engine.edit(Sv.Defs.upserts(es), st), U32.inc(rev), ps, c, h)
    case None{}:
      ({==}, (h, {==}))

def log.goes(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), h: P.All.sized(P.Waiting(ps))) -> Same(Sv.Reply.of(lg), st, rev, ps, c):
  match lg:
    case Some{Some{+cs}}:
      ({==}, (h, {==}))
    case Some{None{}}:
      ({==}, (h, {==}))
    case None{}:
      ({==}, (h, {==}))

# FACT: any step but a compile
def step.goes(c: Sc.Cmd, +st: En.Engine, +rev: U32, +ps: P.Pending(), +cl: P.Pieces(), h: P.All.sized(P.Waiting(ps)), no: {Sp.Cmd.is_compile(c) == False{} : Bool}, f: Small(Turn.bytes(Sv.Server.step(Sc.Server{st, rev, ps}, c)))) -> Goes(Sv.Server.step(Sc.Server{st, rev, ps}, c), ps, cl):
  match c:
    case Sc.Cmd.load{+p}:
      load.goes(Sh.Read.share(Bk.Book.read(p)), st, rev, ps, cl, h)
    case Sc.Cmd.upsert{+p}:
      upsert.goes(Sh.Read.share(Bk.Book.read(p)), st, rev, ps, cl, h)
    case Sc.Cmd.remove{+k}:
      ack.goes(U32.inc(rev), En.Engine.edit([Inc.DefDelta.remove{k}], st), U32.inc(rev), ps, cl, h)
    case Sc.Cmd.compile{}:
      K.ft(Goes(Sv.Server.step(Sc.Server{st, rev, ps}, Sc.Cmd.compile{}), ps, cl), no)
    case Sc.Cmd.next{}:
      cut.goes(ps, Sv.Reply.room(), st, rev, cl, h, f)
    case Sc.Cmd.log{+s, +k}:
      log.goes(En.Engine.log(st, s, k), st, rev, ps, cl, h)
    case Sc.Cmd.work{}:
      ({==}, (h, {==}))
    case Sc.Cmd.halt{}:
      {==}
    case Sc.Cmd.bad{}:
      ({==}, (h, {==}))
