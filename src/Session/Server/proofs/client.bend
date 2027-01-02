# The compile server: a client after one step
# ===========================================
#
# Of the patches that wait, a client has some; the others are still at the server. A step that
# is no compile changes nothing in both together (step.goes).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/limits.bend as Li
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Incremental/impl.bend as Inc
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../share.bend as Sh
import ./share.bend as Ss
import ../spec.bend as Sp
import ./parts.bend as P
import ./wire.bend as Wir
import ../../../Compiler/Spirv/Link/proofs/terms.bend as Te


def None.left(ps: P.Patches()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Small(b: Sp.Bytes()) -> Data:
  K.Yes(Te.fits.of2(b))

# the bytes of the reply of a turn
def Turn.bytes(t: Sv.Turn) -> Sp.Bytes():
  match t:
    case Sv.Turn.halt{r}:
      Sv.Reply.put(r)
    case Sv.Turn.do{r, _}:
      Sv.Reply.put(r)

# the turn t, when the patches ps waited and the client had the pieces c. The last part of a
# module leaves no patch
def Goes(t: Sv.Turn, +ps: P.Patches(), +c: P.Pieces()) -> Data:
  match t:
    case Sv.Turn.halt{r}:
      K.No(Sp.Reply.is_last(Sv.Reply.put(r)))
    case Sv.Turn.do{+r, Sv.Server{_, _, +qs}}:
      K.P2({Is.Host.patches(qs, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)) == Is.Host.patches(ps, c) : P.Pieces()},
        K.P2(P.All.sized(qs), K.Yes(Bool.or(Bool.not(Sp.Reply.is_last(Sv.Reply.put(r))), None.left(qs)))))

# Cuts
# ----

def Cut.sized(k: Sv.Cut) -> Data:
  match k:
    case Sv.Cut{xs, ps}:
      K.P2(P.All.sized(xs), P.All.sized(ps))

def cut.sized(ps: P.Patches(), room: Nat, +r: P.Patches(), h: P.All.sized(ps), g: P.All.sized(r)) -> Cut.sized(Sv.Patches.cut(ps, room, r)):
  match ps room:
    case Nil{} _:
      (g, h)
    case Con{_, _} 0n:
      (g, h)
    case Con{+p, +rest} 1n++m:
      (a, b) = h
      cut.sized(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}, b, (a, g))

def small.tail(+b: Word(8n), +p: Sp.Bytes(), h: Small(Con{b, p})) -> K.Yes(N.fits(32n, Sd.Name.len(p))):
  N.fits.pred(32n, Sd.Name.len(p), (%Li.fits.eq(1n+Sd.Name.len(p)) : K.Yes(_); h))

# what a client reads out of the part of the patches xs, with the letter l
def part.pieces(+xs: P.Patches(), +c: P.Pieces(), +h: P.All.sized(xs), +f: K.Yes(N.fits(32n, Sd.Name.len(Sv.Patches.put(xs, Nil{}))))) ->
  {Is.Host.pieces(Sp.Pieces.read(Sd.Name.len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})), c) == P.Host(xs, c) : P.Pieces()}:
  -t2 = Sv.Patches.put(xs, Nil{})
  +t1 = P.All(xs, Nil{})
  +t3 = Lk.Pieces.put(t1, Nil{})
  %Equal.sym(P.Pieces(), Sp.Pieces.read(Sd.Name.len(t2), t2), t1, (+e = {P.patches.put(xs, Nil{}, h) : {t2 == t3 : Sp.Bytes()}}; %Equal.sym(Sp.Bytes(), t2, t3, e) : {Sp.Pieces.read(Sd.Name.len(_), _) == t1 : P.Pieces()}; Wir.pieces.read(t1, Sd.Name.len(t3), P.short.all(t1, P.letters.all(xs, Nil{}, Unit{}), (%e : K.Yes(N.fits(32n, Sd.Name.len(_))); f)), P.count.le(t1)))) : {Is.Host.pieces(_, c) == P.Host(xs, c) : P.Pieces()}
  P.host.all(xs, Nil{}, c)

# FACT: a part of the patches ps
def cut.goes(+ps: P.Patches(), +room: Nat, +st: En.Engine, +rev: U32, +c: P.Pieces(), h: P.All.sized(ps), f: Small(Turn.bytes(Sv.Server.cut(Sv.Patches.cut(ps, room, Nil{}), st, rev)))) -> Goes(Sv.Server.cut(Sv.Patches.cut(ps, room, Nil{}), st, rev), ps, c):
  -t3 = Is.Host.patches(ps, c)
  {\{Sv.Cut: +xs => (+t1 = Sv.Patches.put(xs, Nil{}); -t2 = Is.Host.pieces(Sp.Pieces.read(Sd.Name.len(t1), t1), c); \{Nil: \{Tuple: a => _ => e2 => f2 => ((%Equal.sym(P.Pieces(), t2, P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(77), t1, f2))) : {_ == t3 : P.Pieces()}; e2), (Unit{}, {==})); \{}}; \{Con: p => rest => \{Tuple: a => b => e2 => f2 => ((%Equal.sym(P.Pieces(), t2, P.Host(xs, c), part.pieces(xs, c, a, small.tail(Sd.Byte.from_u32(84), t1, f2))) : {Is.Host.patches(Con{p, rest}, _) == t3 : P.Pieces()}; e2), (b, {==})); \{}}; \{}}}); \{}} : @k2: Sv.Cut -> @h2: Cut.sized(k2) -> @e2: {P.Cut.host(k2, c) == t3 : P.Pieces()} -> @f2: Small(Turn.bytes(Sv.Server.cut(k2, st, rev))) -> Goes(Sv.Server.cut(k2, st, rev), ps, c)}(Sv.Patches.cut(ps, room, Nil{}), cut.sized(ps, room, Nil{}, h, Unit{}), P.cut.host(ps, room, Nil{}, c), f)

# Steps
# -----

# a reply without a letter of a part leaves all as it was
def Same(+r: Sv.Reply, +st: En.Engine, +rev: U32, +ps: P.Patches(), +c: P.Pieces()) -> Data:
  Goes(Sv.Turn.do{r, Sv.Server{st, rev, ps}}, ps, c)

def ack.goes(+x: U32, +st: En.Engine, +rev: U32, +ps: P.Patches(), +c: P.Pieces(), h: P.All.sized(ps)) -> Same(Sv.Reply.ack{x}, st, rev, ps, c):
  ({==}, (h, {==}))

# FACT: any step but a compile
def step.goes(c: Sv.Cmd, +st: En.Engine, +rev: U32, +ps: P.Patches(), +cl: P.Pieces(), h: P.All.sized(ps), no: K.No(Sp.Cmd.is_compile(c)), f: Small(Turn.bytes(Sv.Server.step(Sv.Server{st, rev, ps}, c)))) -> Goes(Sv.Server.step(Sv.Server{st, rev, ps}, c), ps, cl):
  match c:
    case Sv.Cmd.load{+p}:
      {\{Some: es => ack.goes(U32.inc(rev), En.Engine.load(es, st), U32.inc(rev), ps, cl, h); \{None: ({==}, (h, {==})); \{}}} : @ds2: Maybe<List<&2, Bk.Def>> -> Goes(Sv.Server.load(ds2, st, rev, ps), ps, cl)}(Sh.Read.share(Bk.Book.read(p)))
    case Sv.Cmd.upsert{+p}:
      {\{Some: es2 => ack.goes(U32.inc(rev), En.Engine.edit(Sv.Defs.upserts(es2), st), U32.inc(rev), ps, cl, h); \{None: ({==}, (h, {==})); \{}}} : @ds3: Maybe<List<&2, Bk.Def>> -> Goes(Sv.Server.upsert(ds3, st, rev, ps), ps, cl)}(Sh.Read.share(Bk.Book.read(p)))
    case Sv.Cmd.remove{+k}:
      ack.goes(U32.inc(rev), En.Engine.edit([Inc.DefDelta.remove{k}], st), U32.inc(rev), ps, cl, h)
    case Sv.Cmd.compile{}:
      K.ft(Goes(Sv.Server.step(Sv.Server{st, rev, ps}, c), ps, cl), no)
    case Sv.Cmd.next{}:
      cut.goes(ps, Sv.Reply.room(), st, rev, cl, h, f)
    case Sv.Cmd.log{+s, +k}:
      {\{Some: \{Some: _ => ({==}, (h, {==})); \{None: ({==}, (h, {==})); \{}}}; \{None: ({==}, (h, {==})); \{}}} : @lg2: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>> -> Same(Sv.Reply.of(lg2), st, rev, ps, cl)}(En.Engine.log(st, s, k))
    case Sv.Cmd.work{}:
      ({==}, (h, {==}))
    case Sv.Cmd.halt{}:
      {==}
    case Sv.Cmd.bad{}:
      ({==}, (h, {==}))
