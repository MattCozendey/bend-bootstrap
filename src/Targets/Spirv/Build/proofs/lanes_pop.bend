# The run of Pop
# ==============
#
# Pop of ../../Machine/group.bend, after Back found the last frame that the lane watches, with Top after it. c1: how many entries there are, c: one less; rl: where the links of the slice are;
# rc, f: the record of the last entry and its phase, as its slice says them; bk: the bank of this dispatch; rd: which entries have their value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp

def Known(+c1: U32, +rl: U32, +rd: U32, +bk: U32) -> Le.Sets():
  [Le.Known{G.Ent(), c1}, Le.Known{G.Rel(), rl}, Le.Known{G.Ready(), rd}, Le.Known{G.Bank(), bk}]

# the number of the last entry
def Index() -> Sh.Exp:
  Ma.Sub(G.V(G.Ent()), G.K(1))

def Ask() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Entry.phase(Index()), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(Index()), G.K(0)), Ma.Eq(G.Entry.done(Index()), G.K(0))))

# whether the entry i has its value
def Done(+rd: U32, +i: U32) -> U32:
  U32.and(O.Right(rd, Wo.Bits(i)), 1)

# whether somebody is told that nobody needs the value any more
def Tells(+rc: U32, +f: U32, +rd: U32, +i: U32) -> Bool:
  Bool.and(U32.is_ne(f, 3), Bool.and(U32.is_ne(rc, 0), U32.is_eq(Done(rd, i), 0)))

# the word y of the entry i in the slice
def At(+rl: U32, +y: U32, +i: U32) -> U32:
  U32.add(rl, U32.add(y, O.Left(i, 1n)))

def word(+y: U32, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +i: U32, +x: U32, hr: T.Ev(G.V(G.Rel()), us, vs, Nil{}, v, rl), hi: T.Ev(Index(), us, vs, Nil{}, v, i), h: {Me.Read(v, 0, At(rl, y, i)) == Some{x} : Maybe<&2, U32>}) ->
  T.Ev(G.M(Ma.Add(G.K(y), Ma.Shl(Index(), 1))), us, vs, Nil{}, v, x):
  T.ev.at(0, Ma.Add(G.V(G.Rel()), Ma.Add(G.K(y), Ma.Shl(Index(), 1))), us, vs, Nil{}, v, At(rl, y, i), x,
    T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), Ma.Add(G.K(y), Ma.Shl(Index(), 1)), us, vs, Nil{}, v, rl, U32.add(y, O.Left(i, 1n)), At(rl, y, i), hr,
      T.ev.op(Sh.Bin.add{}, G.K(y), Ma.Shl(Index(), 1), us, vs, Nil{}, v, y, O.Left(i, 1n), U32.add(y, O.Left(i, 1n)), {==}, T.ev.op(Sh.Bin.shl{}, Index(), G.K(1), us, vs, Nil{}, v, i, 1, O.Left(i, 1n), hi, {==}, Wo.shl(i, 1)), {==}), {==}), h)

def index(+c1: U32, +rl: U32, +rd: U32, +bk: U32, +vs: List<&2, U32>, +v: Mm.Buffers) -> T.Ev(Index(), Known(c1, rl, rd, bk), vs, Nil{}, v, U32.sub(c1, 1)):
  {==}

def done(+c1: U32, +rl: U32, +rd: U32, +bk: U32, +vs: List<&2, U32>, +v: Mm.Buffers) -> T.Ev(G.Entry.done(Index()), Known(c1, rl, rd, bk), vs, Nil{}, v, Done(rd, U32.sub(c1, 1))):
  +us = {Known(c1, rl, rd, bk) : Le.Sets()}
  +i = U32.sub(c1, 1)
  T.ev.op(Sh.Bin.and{}, Ma.Shift(Sh.Bin.shr{}, G.V(G.Ready()), Index()), G.K(1), us, vs, Nil{}, v, O.Right(rd, Wo.Bits(i)), 1, Done(rd, i),
    T.ev.op(Sh.Bin.shr{}, G.V(G.Ready()), Ma.And(Index(), G.K(31)), us, vs, Nil{}, v, rd, U32.and(i, 31), O.Right(rd, Wo.Bits(i)), {==}, {==}, Wo.shr(rd, i)), {==}, {==})

def asked(+c1: U32, +rl: U32, +rd: U32, +bk: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +rc: U32, +f: U32, +hc: {Me.Read(v, 0, At(rl, 64, U32.sub(c1, 1))) == Some{rc} : Maybe<&2, U32>}, +hf: {Me.Read(v, 0, At(rl, 65, U32.sub(c1, 1))) == Some{f} : Maybe<&2, U32>}) ->
  T.Ev(Ask(), Known(c1, rl, rd, bk), vs, Nil{}, v, Me.Bit(Tells(rc, f, rd, U32.sub(c1, 1)))):
  +us = {Known(c1, rl, rd, bk) : Le.Sets()}
  +i = U32.sub(c1, 1)
  +n1 = U32.is_ne(f, 3)
  +n2 = U32.is_ne(rc, 0)
  +n3 = U32.is_eq(Done(rd, i), 0)
  T.ev.op(Sh.Bin.and{}, Ma.Ne(G.Entry.phase(Index()), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(Index()), G.K(0)), Ma.Eq(G.Entry.done(Index()), G.K(0))), us, vs, Nil{}, v, Me.Bit(n1), Me.Bit(Bool.and(n2, n3)), Me.Bit(Tells(rc, f, rd, i)),
    T.ev.op(Sh.Bin.ne{}, G.Entry.phase(Index()), G.K(3), us, vs, Nil{}, v, f, 3, Me.Bit(n1), word(65, us, vs, v, rl, i, f, {==}, {==}, hf), {==}, {==}),
    T.ev.op(Sh.Bin.and{}, Ma.Ne(G.Entry.rec(Index()), G.K(0)), Ma.Eq(G.Entry.done(Index()), G.K(0)), us, vs, Nil{}, v, Me.Bit(n2), Me.Bit(n3), Me.Bit(Bool.and(n2, n3)),
      T.ev.op(Sh.Bin.ne{}, G.Entry.rec(Index()), G.K(0), us, vs, Nil{}, v, rc, 0, Me.Bit(n2), word(64, us, vs, v, rl, i, rc, {==}, {==}, hc), {==}, {==}),
      T.ev.op(Sh.Bin.eq{}, G.Entry.done(Index()), G.K(0), us, vs, Nil{}, v, Done(rd, i), 0, Me.Bit(n3), done(c1, rl, rd, bk, vs, v), {==}, {==}), Nr.both(n2, n3)), Nr.both(n1, Bool.and(n2, n3)))

# what Drop writes: j is the word 9 or 10 of the record
def Told(q: Bool, +j: U32) -> St.Stores():
  match q:
    case True{}:
      [St.Store{1, j, 1}]
    case False{}:
      Nil{}

# LEMMA
def drop(q: Bool, +c1: U32, +rl: U32, +rd: U32, +bk: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +rc: U32, +f: U32, +rw: U32, +j: U32, +room: Le.Room(vs), +hc: {Me.Read(v, 0, At(rl, 64, U32.sub(c1, 1))) == Some{rc} : Maybe<&2, U32>}, +hf: {Me.Read(v, 0, At(rl, 65, U32.sub(c1, 1))) == Some{f} : Maybe<&2, U32>},
  +e: {Tells(rc, f, rd, U32.sub(c1, 1)) == q : Bool}, +hw: {Me.Bin.eval(Sh.Bin.shr{}, rc, 2) == Some{rw} : Maybe<&2, U32>}, +ej: {U32.add(rw, U32.add(9, J.Other(bk))) == j : U32}, +i: St.There(Told(q, j), v)) ->
  T.Go(G.Drop(Index()), Known(c1, rl, rd, bk), vs, Nil{}, v, Tp.End(Known(c1, rl, rd, bk), vs, Told(q, j), v)):
  match q:
    case True{}:
      +us = {Known(c1, rl, rd, bk) : Le.Sets()}
      +fin = Tp.End(us, vs, [St.Store{1, j, 1}], v)
      T.go.yes(Ask(), G.Rec.put(G.Entry.rec(Index()), Ma.Add(G.K(9), G.Later()), G.K(1), Ma.End()), us, vs, Nil{}, v, Me.Bit(Tells(rc, f, rd, U32.sub(c1, 1))), fin, room, {==}, Unit{}, asked(c1, rl, rd, bk, vs, v, rc, f, hc, hf), Wo.bit.yes(Tells(rc, f, rd, U32.sub(c1, 1)), e),
        T.go.put(1, Ma.Add(Ma.Shr(G.Entry.rec(Index()), 2), Ma.Add(G.K(9), G.Later())), G.K(1), Ma.End(), us, vs, Nil{}, v, j, 1, fin, room, {==}, Unit{},
          (%ej : T.Ev(Ma.Add(Ma.Shr(G.Entry.rec(Index()), 2), Ma.Add(G.K(9), G.Later())), us, vs, Nil{}, v, _);
            T.ev.op(Sh.Bin.add{}, Ma.Shr(G.Entry.rec(Index()), 2), Ma.Add(G.K(9), G.Later()), us, vs, Nil{}, v, rw, U32.add(9, J.Other(bk)), U32.add(rw, U32.add(9, J.Other(bk))),
              T.ev.op(Sh.Bin.shr{}, G.Entry.rec(Index()), G.K(2), us, vs, Nil{}, v, rc, 2, rw, word(64, us, vs, v, rl, U32.sub(c1, 1), rc, {==}, {==}, hc), {==}, hw), {==}, {==})), {==}, K.p2.fst(W.In(v, 1, j), Unit, i), {==}))
    case False{}:
      +us = {Known(c1, rl, rd, bk) : Le.Sets()}
      T.go.no(Ask(), G.Rec.put(G.Entry.rec(Index()), Ma.Add(G.K(9), G.Later()), G.K(1), Ma.End()), us, vs, Nil{}, v, Me.Bit(Tells(rc, f, rd, U32.sub(c1, 1))), room, {==}, Unit{}, asked(c1, rl, rd, bk, vs, v, rc, f, hc, hf), Wo.bit.no(Tells(rc, f, rd, U32.sub(c1, 1)), e))

# Pop
# ---

def Less(+c: U32) -> Le.Sets():
  [Le.Known{G.Ent(), c}]

# after Pop: the lane has c entries, and Top is still to come
def Popped(+vs: List<&2, U32>, +c: U32, +u: Mm.Buffers) -> R.End():
  Some{Me.St{Me.With(U32, Le.Puts(Less(c), vs), G.Again(), 0, 1), u}}

def after(+vs: List<&2, U32>, +c1: U32, +u: Mm.Buffers, he: S.Vars.has(vs, G.Ent(), c1)) -> {Me.Code.run(Ma.Let(G.Ent(), Index(), G.Tops()), 0, 0, 0, vs, u) == Popped(vs, U32.sub(c1, 1), u) : R.End()}:
  R.set(x => {x == Popped(vs, U32.sub(c1, 1), u) : R.End()}, G.Ent(), Index(), G.Tops(), 0, 0, vs, u, U32.sub(c1, 1), R.bin(Sh.Bin.sub{}, G.V(G.Ent()), G.K(1), vs, u, c1, 1, U32.sub(c1, 1), he, {==}, {==}), {==})

# LEMMA: the last entry is in no phase, so nobody is told
def pop.quiet(+vs: List<&2, U32>, +v: Mm.Buffers, +c1: U32, he: S.Vars.has(vs, G.Ent(), c1), hp: S.Vars.has(vs, G.Phase(), 0)) -> {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Popped(vs, U32.sub(c1, 1), v) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Me.Code.run(Ma.Let(G.Ent(), Index(), G.Tops()), 0, 0, 0, vs, v), Popped(vs, U32.sub(c1, 1), v),
    Le.seq(G.When(G.V(G.Phase()), G.Drop(Index())), Ma.Let(G.Ent(), Index(), G.Tops()), 0, vs, v, vs, v, R.if.no(x => {x == Some{Me.St{vs, v}} : R.End()}, G.V(G.Phase()), G.Drop(Index()), Ma.End(), Ma.End(), 0, 0, vs, v, 0, hp, {==}, {==})), after(vs, c1, v, he))

# LEMMA: it is in the phase x
def pop(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +c1: U32, +x: U32, he: S.Vars.has(vs, G.Ent(), c1), hp: S.Vars.has(vs, G.Phase(), x), ne: {U32.is_ne(x, 0) == True{} : Bool}, hd: {Me.Code.run(G.Drop(Index()), 0, 0, 0, vs, v) == Some{Me.St{vs, u}} : R.End()}) ->
  {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Popped(vs, U32.sub(c1, 1), u) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Me.Code.run(Ma.Let(G.Ent(), Index(), G.Tops()), 0, 0, 0, vs, u), Popped(vs, U32.sub(c1, 1), u),
    Le.seq(G.When(G.V(G.Phase()), G.Drop(Index())), Ma.Let(G.Ent(), Index(), G.Tops()), 0, vs, v, vs, u, R.if.yes(y => {y == Some{Me.St{vs, u}} : R.End()}, G.V(G.Phase()), G.Drop(Index()), Ma.End(), Ma.End(), 0, 0, vs, v, x, hp, ne,
      Equal.trans(R.End(), R.Then(Me.Code.run(G.Drop(Index()), 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(G.Drop(Index()), 0, 0, 0, vs, v), Some{Me.St{vs, u}}, Jp.nothing(Me.Code.run(G.Drop(Index()), 0, 0, 0, vs, v), 0, 0), hd))), after(vs, c1, u, he))

# Back, when the frame is the last one that the lane watches, and it is not an offer that another lane has, nor the own work
def back(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +x: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l), +hp: S.Vars.has(vs, G.Phase(), x), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}) ->
  {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Me.Code.run(G.Pop(), 0, 0, 0, vs, v) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(Jp.Hit(), 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Jp.hit(vs, v, l, hj, hl, hw),
    R.if.no(e => {e == Me.Code.run(G.Pop(), 0, 0, 0, vs, v) : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Jp.inner(), Ma.End(), 0, 0, vs, v, 0, Jp.eq(G.Phase(), G.K(1), vs, v, x, 1, False{}, hp, {==}, n1), {==},
      Equal.trans(R.End(), R.Then(Me.Code.run(Jp.inner(), 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(Jp.inner(), 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Jp.nothing(Me.Code.run(Jp.inner(), 0, 0, 0, vs, v), 0, 0),
        R.if.no(e => {e == Me.Code.run(G.Pop(), 0, 0, 0, vs, v) : R.End()}, Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End(), 0, 0, vs, v, 0, Jp.eq(G.Phase(), G.K(3), vs, v, x, 3, False{}, hp, {==}, n3), {==}, Jp.nothing(Me.Code.run(G.Pop(), 0, 0, 0, vs, v), 0, 0)))))

# LEMMA: then Top runs, with one entry less
def then(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +c: U32, ha: S.Vars.has(Le.Puts(Less(c), vs), G.Again(), 0), hb: {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Popped(vs, c, u) : R.End()}) ->
  {Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Less(c), vs), u) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, Me.With(U32, Le.Puts(Less(c), vs), G.Again(), 0, 1), u), Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Less(c), vs), u),
    Le.seq(G.Back(), G.Top.late(), 0, vs, v, Me.With(U32, Le.Puts(Less(c), vs), G.Again(), 0, 1), u, hb), Nr.late(Le.Puts(Less(c), vs), u, ha))
