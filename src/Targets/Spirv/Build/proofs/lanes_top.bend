# The run of Top
# ==============
#
# Top of ../../Machine/group.bend: what the last entry of a lane is, after a change of them. e: how many entries there are now; b: the word of the cells where the memory of the lane starts;
# z, z2: where the collector reads how many frames are watched, and how many words it may keep.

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
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr

# what Top reads
def Known(+e: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32) -> Le.Sets():
  [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), k}, Le.Known{G.Me(), me}, Le.Known{G.Mode(), md}, Le.Known{G.Aged(), a}, Le.Known{G.Ripe(), rp}, Le.Known{G.Spec(), sp}, Le.Known{G.Ready(), rd}, Le.Known{G.Rel(), rl}]

# how many words a collection may keep, less than 64
def Cap.exp() -> Sh.Exp:
  G.Pick(Ma.Join(G.V(G.Me()), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.stop())), Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new()))))), G.K(0), G.K(24))

def Cap(+me: U32, +md: U32) -> U32:
  Me.Pick(U32.or(me, U32.or(Me.Bit(U32.is_eq(md, G.Mode.many())), U32.or(Me.Bit(U32.is_eq(md, G.Mode.stop())), Me.Bit(U32.is_eq(md, G.Mode.new()))))), 0, 24)

def Wrote(+e: U32, +x: U32, +z: U32, +z2: U32) -> St.Stores():
  [St.Store{1, z2, x}, St.Store{1, z, e}]

def One(+e: U32, +z: U32) -> St.Stores():
  [St.Store{1, z, e}]

# the smaller one of e and the variable i
def Min(+e: U32, +x: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(e, x)), e, x)

def Spec.exp() -> Sh.Exp:
  Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec()))

def Spec(+e: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers) -> U32:
  Nr.Val(Spec.exp(), Known(e, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v)

# the sets of Top before it reads the last entry
def Sets5(+e: U32, +k: U32, +a: U32, +rp: U32, +rd: U32, +sv: U32, us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Ready(), U32.and(rd, Nr.Mask(e))}, Con{Le.Known{G.Spec(), sv}, Con{Le.Known{G.Ripe(), Min(e, rp)}, Con{Le.Known{G.Fc(), Min(e, k)}, Con{Le.Known{G.Aged(), Min(e, a)}, us}}}}}

def Sets7(+e: U32, +k: U32, +a: U32, +rp: U32, +rd: U32, +sv: U32, us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Phase(), 0}, Con{Le.Known{G.Watch(), 4294967295}, Sets5(e, k, a, rp, rd, sv, us)}}

def Ends9() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()))

def Ends8() -> Sh.Code:
  Ma.Let(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, Ends9())

def Ends7() -> Sh.Code:
  G.When(G.V(G.Ent()), Ends8())

# a place before the memory of the lane
def place(+x: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +r: U32, +b: U32, hr: {St.Get(cs, v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, hb: Nr.Reg.shr(r, b)) -> T.Ev(Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(x)), us, vs, cs, v, U32.sub(b, x)):
  T.ev.op(Sh.Bin.sub{}, Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(x), us, vs, cs, v, b, x, U32.sub(b, x),
    T.ev.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), us, vs, cs, v, r, 2, b, T.ev.at(0, G.K(G.Reg.base()), us, vs, cs, v, G.Reg.base(), r, {==}, hr), {==}, hb), {==}, {==})

# LEMMA: up to the last entry
def start(+e: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +z: U32, +z2: U32, +fin: R.End(), +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b),
  +ez: {U32.sub(b, 1920) == z : U32}, +e2: {U32.sub(b, 2) == z2 : U32}, +i1: W.In(v, 1, z), +i2: W.In(v, 1, z2),
  next: T.Go(Ends7(), Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl)), vs, Wrote(e, Cap(me, md), z, z2), v, fin)) -> T.Go(G.Top(), Known(e, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v, fin):
  +u0 = {Known(e, k, me, md, a, rp, sp, rd, rl) : Le.Sets()}
  +sv = Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v)
  +c1 = {One(e, z) : St.Stores()}
  +c2 = {Wrote(e, Cap(me, md), z, z2) : St.Stores()}
  +t1 = {(i1, Unit{}) : St.There(c1, v)}
  +t2 = {(i2, t1) : St.There(c2, v)}
  +d6 = {Ma.Let(G.Watch(), G.None32(), Ma.Let(G.Phase(), G.K(0), Ends7())) : Sh.Code}
  +d5 = {Ma.Let(G.Ready(), Nr.Masks(), d6) : Sh.Code}
  +d4 = {Ma.Let(G.Spec(), Spec.exp(), d5) : Sh.Code}
  +d3 = {Ma.Let(G.Ripe(), Nr.Less(G.Ripe()), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Fc(), Nr.Less(G.Fc()), d3) : Sh.Code}
  +d1 = {Ma.Let(G.Aged(), Nr.Less(G.Aged()), d2) : Sh.Code}
  +u1 = {Con{Le.Known{G.Aged(), Min(e, a)}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.Fc(), Min(e, k)}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Ripe(), Min(e, rp)}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.Spec(), sv}, u3} : Le.Sets()}
  +u5 = {Sets5(e, k, a, rp, rd, sv, u0) : Le.Sets()}
  T.go.put(1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), G.V(G.Ent()), Ma.Put(1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(2)), Cap.exp(), d1), u0, vs, Nil{}, v, z, e, fin, room, {==}, Unit{},
    (%ez : T.Ev(Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), u0, vs, Nil{}, v, _); place(1920, u0, vs, Nil{}, v, r, b, hr, hb)), {==}, i1,
  T.go.put(1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(2)), Cap.exp(), d1, u0, vs, c1, v, z2, Cap(me, md), fin, room, {==}, t1,
    (%e2 : T.Ev(Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(2)), u0, vs, c1, v, _); place(2, u0, vs, c1, v, r, b, hr, hb)), {==}, i2,
  T.go.set(G.Aged(), Nr.Less(G.Aged()), d2, u0, vs, c2, v, Min(e, a), fin, room, {==}, t2, {==},
  T.go.set(G.Fc(), Nr.Less(G.Fc()), d3, u1, vs, c2, v, Min(e, k), fin, room, {==}, t2, {==},
  T.go.set(G.Ripe(), Nr.Less(G.Ripe()), d4, u2, vs, c2, v, Min(e, rp), fin, room, {==}, t2, {==},
  T.go.set(G.Spec(), Spec.exp(), d5, u3, vs, c2, v, sv, fin, room, {==}, t2, {==},
  T.go.set(G.Ready(), Nr.Masks(), d6, u4, vs, c2, v, U32.and(rd, Nr.Mask(e)), fin, room, {==}, t2, Nr.mask(u4, vs, c2, v, rd, e, {==}, {==}),
  T.go.set(G.Watch(), G.None32(), Ma.Let(G.Phase(), G.K(0), Ends7()), u5, vs, c2, v, 4294967295, fin, room, {==}, t2, {==},
  T.go.set(G.Phase(), G.K(0), Ends7(), Con{Le.Known{G.Watch(), 4294967295}, u5}, vs, c2, v, 0, fin, room, {==}, t2, {==}, next)))))))))

# The last entry
# --------------

def End(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers) -> R.End():
  Some{Me.St{Le.Puts(us, vs), St.After(cs, v)}}

# LEMMA: there is none
def none(+k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +z: U32, +z2: U32, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b),
  +ez: {U32.sub(b, 1920) == z : U32}, +e2: {U32.sub(b, 2) == z2 : U32}, +i1: W.In(v, 1, z), +i2: W.In(v, 1, z2)) ->
  T.Go(G.Top(), Known(0, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v, End(Sets7(0, k, a, rp, rd, Spec(0, k, me, md, a, rp, sp, rd, rl, vs, v), Known(0, k, me, md, a, rp, sp, rd, rl)), vs, Wrote(0, Cap(me, md), z, z2), v)):
  +us = {Sets7(0, k, a, rp, rd, Spec(0, k, me, md, a, rp, sp, rd, rl, vs, v), Known(0, k, me, md, a, rp, sp, rd, rl)) : Le.Sets()}
  +c2 = {Wrote(0, Cap(me, md), z, z2) : St.Stores()}
  start(0, k, me, md, a, rp, sp, rd, rl, vs, v, r, b, z, z2, End(us, vs, c2, v), room, hr, hb, ez, e2, i1, i2, T.go.no(G.V(G.Ent()), Ends8(), us, vs, c2, v, 0, room, {==}, (i2, (i1, Unit{})), {==}, {==}))

# with the frame w of the last entry, which stands at p. e0: how many are before it
def Sets8(+w: U32, us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Watch(), w}, us}

def more(+e: U32, +e0: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +z: U32, +z2: U32, +p: U32, +w: U32, +fin: R.End(), +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b),
  +ez: {U32.sub(b, 1920) == z : U32}, +e2: {U32.sub(b, 2) == z2 : U32}, +i1: W.In(v, 1, z), +i2: W.In(v, 1, z2), +ne: {U32.is_ne(e, 0) == True{} : Bool}, +ee: {U32.sub(e, 1) == e0 : U32}, +ep: {Nr.At.root(b, e0) == p : U32}, +hw: {St.Get(Wrote(e, Cap(me, md), z, z2), v, 1, p) == Some{w} : Maybe<&2, U32>},
  next: T.Go(Ends9(), Sets8(w, Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl))), vs, Wrote(e, Cap(me, md), z, z2), v, fin)) -> T.Go(G.Top(), Known(e, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v, fin):
  +us = {Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl)) : Le.Sets()}
  +c2 = {Wrote(e, Cap(me, md), z, z2) : St.Stores()}
  +t2 = {(i2, (i1, Unit{})) : St.There(c2, v)}
  start(e, k, me, md, a, rp, sp, rd, rl, vs, v, r, b, z, z2, fin, room, hr, hb, ez, e2, i1, i2,
    T.go.yes(G.V(G.Ent()), Ends8(), us, vs, c2, v, e, fin, room, {==}, t2, {==}, ne,
      T.go.set(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, Ends9(), us, vs, c2, v, w, fin, room, {==}, t2,
        T.ev.at(1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), us, vs, c2, v, p, w, (%ep : T.Ev(G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), us, vs, c2, v, _); Nr.root(Ma.Sub(G.V(G.Ent()), G.K(1)), us, vs, c2, v, r, b, e0, hr, hb, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(e, 1), e0, ee))), hw), next)))

# LEMMA: the last one is noted and no offer
def noted(+e: U32, +e0: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +z: U32, +z2: U32, +p: U32, +w: U32, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b),
  +ez: {U32.sub(b, 1920) == z : U32}, +e2: {U32.sub(b, 2) == z2 : U32}, +i1: W.In(v, 1, z), +i2: W.In(v, 1, z2), +ne: {U32.is_ne(e, 0) == True{} : Bool}, +ee: {U32.sub(e, 1) == e0 : U32}, +ep: {Nr.At.root(b, e0) == p : U32}, +hw: {St.Get(Wrote(e, Cap(me, md), z, z2), v, 1, p) == Some{w} : Maybe<&2, U32>},
  +no: {U32.is_eq(e, Min(e, k)) == False{} : Bool}) ->
  T.Go(G.Top(), Known(e, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v, End(Sets8(w, Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl))), vs, Wrote(e, Cap(me, md), z, z2), v)):
  +us = {Sets8(w, Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl))) : Le.Sets()}
  +c2 = {Wrote(e, Cap(me, md), z, z2) : St.Stores()}
  more(e, e0, k, me, md, a, rp, sp, rd, rl, vs, v, r, b, z, z2, p, w, End(us, vs, c2, v), room, hr, hb, ez, e2, i1, i2, ne, ee, ep, hw,
    T.go.no(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), us, vs, c2, v, Me.Bit(U32.is_eq(e, Min(e, k))), room, {==}, (i2, (i1, Unit{})), {==}, Wo.bit.no(U32.is_eq(e, Min(e, k)), no)))

def shl1.is(x: U32) -> {O.Left(x, 1n) == U32.shln(x, 1n) : U32}:
  match x:
    case U32{_}:
      {==}

def shl1(+x: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, 1) == Some{U32.shln(x, 1n)} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, O.Left(x, 1n), U32.shln(x, 1n), shl1.is(x))

# LEMMA: the last one is an offer or the own work, in the phase f
def entry(+e: U32, +e0: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +z: U32, +z2: U32, +p: U32, +w: U32, +f: U32, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, b),
  +ez: {U32.sub(b, 1920) == z : U32}, +e2: {U32.sub(b, 2) == z2 : U32}, +i1: W.In(v, 1, z), +i2: W.In(v, 1, z2), +ne: {U32.is_ne(e, 0) == True{} : Bool}, +ee: {U32.sub(e, 1) == e0 : U32}, +ep: {Nr.At.root(b, e0) == p : U32}, +hw: {St.Get(Wrote(e, Cap(me, md), z, z2), v, 1, p) == Some{w} : Maybe<&2, U32>},
  +yes: {U32.is_eq(e, Min(e, k)) == True{} : Bool}, +hf: {Me.Read(v, 0, U32.add(rl, U32.add(63, U32.shln(e, 1n)))) == Some{f} : Maybe<&2, U32>}) ->
  T.Go(G.Top(), Known(e, k, me, md, a, rp, sp, rd, rl), vs, Nil{}, v, End(Con{Le.Known{G.Phase(), f}, Sets8(w, Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl)))}, vs, Wrote(e, Cap(me, md), z, z2), v)):
  +us = {Sets8(w, Sets7(e, k, a, rp, rd, Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v), Known(e, k, me, md, a, rp, sp, rd, rl))) : Le.Sets()}
  +c2 = {Wrote(e, Cap(me, md), z, z2) : St.Stores()}
  +t2 = {(i2, (i1, Unit{})) : St.There(c2, v)}
  +fin = End(Con{Le.Known{G.Phase(), f}, us}, vs, c2, v)
  more(e, e0, k, me, md, a, rp, sp, rd, rl, vs, v, r, b, z, z2, p, w, fin, room, hr, hb, ez, e2, i1, i2, ne, ee, ep, hw,
    T.go.yes(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), us, vs, c2, v, Me.Bit(U32.is_eq(e, Min(e, k))), fin, room, {==}, t2, {==}, Wo.bit.yes(U32.is_eq(e, Min(e, k)), yes),
      T.go.set(G.Phase(), G.M(G.Last(1)), Ma.End(), us, vs, c2, v, f, fin, room, {==}, t2,
        T.ev.at(0, Ma.Add(G.V(G.Rel()), G.Last(1)), us, vs, c2, v, U32.add(rl, U32.add(63, U32.shln(e, 1n))), f,
          T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.Last(1), us, vs, c2, v, rl, U32.add(63, U32.shln(e, 1n)), U32.add(rl, U32.add(63, U32.shln(e, 1n))), {==},
            T.ev.op(Sh.Bin.add{}, G.K(63), Ma.Shl(G.V(G.Ent()), 1), us, vs, c2, v, 63, U32.shln(e, 1n), U32.add(63, U32.shln(e, 1n)), {==}, T.ev.op(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), us, vs, c2, v, e, 1, U32.shln(e, 1n), {==}, {==}, shl1(e)), {==}), {==}), hf), {==})))
