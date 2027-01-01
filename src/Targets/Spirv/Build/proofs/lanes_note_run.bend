# The run of Note
# ===============
#
# The code of ../../Machine/group.bend, Note, with Top after it. e: how many entries there are; k: how many of them can be offered; l, h: the frame; p: where its pointer goes; z: where the
# collector reads how many frames are watched; b: the word where the memory of the lane starts.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/numop.bend as Q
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
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T

def Vals(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32) -> Le.Sets():
  [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), k}, Le.Known{G.KL(), l}, Le.Known{G.KH(), h}, Le.Known{G.Watch(), w}, Le.Known{G.On(), 1}, Le.Known{G.Mode(), md}, Le.Known{G.Aged(), a}, Le.Known{G.Ripe(), rp}, Le.Known{G.Spec(), sp}, Le.Known{G.Ready(), rd}]

# The question
# ------------

def Ask() -> Sh.Exp:
  Ma.And(Ma.And(G.Flags(G.V(G.KL())), G.K(1)), Ma.And(Ma.Ne(G.V(G.KL()), G.V(G.Watch())), Ma.And(Ma.And(G.V(G.On()), Ma.Ne(G.V(G.Mode()), G.K(G.Mode.off()))), Ma.And(Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice()))))

# its answer, when the flags of the frame are g
def Notes(+g: U32, +e: U32, +l: U32, +w: U32, +md: U32) -> Bool:
  Bool.and(Uw.Bit(g), Bool.and(U32.is_ne(l, w), Bool.and(Bool.and(True{}, U32.is_ne(md, G.Mode.off())), Bool.and(U32.is_lt(e, G.Entries.most()), True{}))))

# the bit of the forks in the flags g
def Flag(+g: U32) -> Bool:
  Uw.Bit(g)

def both(+a: Bool, +b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(a), Me.Bit(b)) == Some{Me.Bit(Bool.and(a, b))} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(Me.Bit(a), Me.Bit(b)), Me.Bit(Bool.and(a, b)), Wo.bit.and(a, b))

def bit.of(b: Bool) -> {Bool.to_u32(b) == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one(+g: U32) -> {Me.Bin.eval(Sh.Bin.and{}, g, 1) == Some{Me.Bit(Uw.Bit(g))} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(g, 1), Me.Bit(Uw.Bit(g)), Equal.trans(U32, U32.and(g, 1), Bool.to_u32(Uw.Bit(g)), Me.Bit(Uw.Bit(g)), Uw.and.one(g), bit.of(Uw.Bit(g))))

def asked(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, f: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> T.Ev(Ask(), Vals(e, k, l, h, w, md, a, rp, sp, rd), vs, Nil{}, v, Me.Bit(Notes(g, e, l, w, md))):
  +us = {Vals(e, k, l, h, w, md, a, rp, sp, rd) : Le.Sets()}
  +n1 = U32.is_ne(l, w)
  +n2 = U32.is_ne(md, G.Mode.off())
  +n3 = U32.is_lt(e, G.Entries.most())
  T.ev.op(Sh.Bin.and{}, Ma.And(G.Flags(G.V(G.KL())), G.K(1)), Ma.And(Ma.Ne(G.V(G.KL()), G.V(G.Watch())), Ma.And(Ma.And(G.V(G.On()), Ma.Ne(G.V(G.Mode()), G.K(G.Mode.off()))), Ma.And(Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice()))), us, vs, Nil{}, v,
    Me.Bit(Uw.Bit(g)), Me.Bit(Bool.and(n1, Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{})))), Me.Bit(Notes(g, e, l, w, md)),
    T.ev.op(Sh.Bin.and{}, G.Flags(G.V(G.KL())), G.K(1), us, vs, Nil{}, v, g, 1, Me.Bit(Uw.Bit(g)),
      T.ev.at(1, Ma.Add(Ma.Shr(G.V(G.KL()), 2), G.K(1)), us, vs, Nil{}, v, U32.add(U32.shrn(l, 2n), 1), g,
        T.ev.op(Sh.Bin.add{}, Ma.Shr(G.V(G.KL()), 2), G.K(1), us, vs, Nil{}, v, U32.shrn(l, 2n), 1, U32.add(U32.shrn(l, 2n), 1), T.ev.op(Sh.Bin.shr{}, G.V(G.KL()), G.K(2), us, vs, Nil{}, v, l, 2, U32.shrn(l, 2n), {==}, {==}, T.shr(l)), {==}, {==}), f), {==}, one(g)),
    T.ev.op(Sh.Bin.and{}, Ma.Ne(G.V(G.KL()), G.V(G.Watch())), Ma.And(Ma.And(G.V(G.On()), Ma.Ne(G.V(G.Mode()), G.K(G.Mode.off()))), Ma.And(Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice())), us, vs, Nil{}, v,
      Me.Bit(n1), Me.Bit(Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{}))), Me.Bit(Bool.and(n1, Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{})))), {==},
      T.ev.op(Sh.Bin.and{}, Ma.And(G.V(G.On()), Ma.Ne(G.V(G.Mode()), G.K(G.Mode.off()))), Ma.And(Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice()), us, vs, Nil{}, v, Me.Bit(Bool.and(True{}, n2)), Me.Bit(Bool.and(n3, True{})), Me.Bit(Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{}))),
        T.ev.op(Sh.Bin.and{}, G.V(G.On()), Ma.Ne(G.V(G.Mode()), G.K(G.Mode.off())), us, vs, Nil{}, v, 1, Me.Bit(n2), Me.Bit(Bool.and(True{}, n2)), {==}, {==}, both(True{}, n2)),
        T.ev.op(Sh.Bin.and{}, Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice(), us, vs, Nil{}, v, Me.Bit(n3), 1, Me.Bit(Bool.and(n3, True{})), {==}, {==}, both(n3, True{})), both(Bool.and(True{}, n2), Bool.and(n3, True{}))),
      both(n1, Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{})))),
    both(Uw.Bit(g), Bool.and(n1, Bool.and(Bool.and(True{}, n2), Bool.and(n3, True{})))))

# The writes
# ----------

# b: the word of the buffer of the cells where the memory of the lane starts; r: the register that says it
def At.root(+b: U32, +e: U32) -> U32:
  U32.sub(U32.add(b, O.Left(e, 1n)), 1918)

def Us1(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +p: U32) -> Le.Sets():
  Con{Le.Known{G.Ent(), U32.add(e, 1)}, Con{Le.Known{G.U0(), p}, Vals(e, k, l, h, w, md, a, rp, sp, rd)}}

def Cs2(+l: U32, +h: U32, +p: U32) -> St.Stores():
  [St.Store{1, U32.add(p, 1), h}, St.Store{1, p, l}]

def Cs3(+e: U32, +l: U32, +h: U32, +p: U32, +z: U32) -> St.Stores():
  Con{St.Store{1, z, U32.add(e, 1)}, Cs2(l, h, p)}

def Reg.shr(+r: U32, +b: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shr{}, r, 2) == Some{b} : Maybe<&2, U32>}

# the value of the place of the entry i
def root(+i: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +r: U32, +b: U32, +x: U32, hr: {St.Get(cs, v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, hb: Reg.shr(r, b), hi: T.Ev(i, us, vs, cs, v, x)) -> T.Ev(G.Root(i), us, vs, cs, v, At.root(b, x)):
  T.ev.op(Sh.Bin.sub{}, Ma.Add(Ma.Shr(G.Reg(G.Reg.base()), 2), Ma.Shl(i, 1)), G.K(1918), us, vs, cs, v, U32.add(b, O.Left(x, 1n)), 1918, At.root(b, x),
    T.ev.op(Sh.Bin.add{}, Ma.Shr(G.Reg(G.Reg.base()), 2), Ma.Shl(i, 1), us, vs, cs, v, b, O.Left(x, 1n), U32.add(b, O.Left(x, 1n)),
      T.ev.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), us, vs, cs, v, r, 2, b, T.ev.at(0, G.K(G.Reg.base()), us, vs, cs, v, G.Reg.base(), r, {==}, hr), {==}, hb),
      T.ev.op(Sh.Bin.shl{}, i, G.K(1), us, vs, cs, v, x, 1, O.Left(x, 1n), hi, {==}, Wo.shl(x, 1)), {==}), {==}, {==})

def Noted.st(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +p: U32) -> R.End():
  Some{Me.St{Me.With(U32, Le.Puts(Us1(e, k, l, h, w, md, a, rp, sp, rd, p), vs), G.Again(), 0, 1), St.After(Cs2(l, h, p), v)}}

def writes(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +r: U32, +b: U32, +p: U32, +room: Le.Room(vs), f: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, q: {Notes(g, e, l, w, md) == True{} : Bool},
  hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, hb: Reg.shr(r, b), ep: {At.root(b, e) == p : U32}, +i1: W.In(v, 1, p), +i2: W.In(v, 1, U32.add(p, 1))) -> T.Go(G.Note(), Vals(e, k, l, h, w, md, a, rp, sp, rd), vs, Nil{}, v, Noted.st(e, k, l, h, w, md, a, rp, sp, rd, vs, v, p)):
  +us = {Vals(e, k, l, h, w, md, a, rp, sp, rd) : Le.Sets()}
  +up = {Con{Le.Known{G.U0(), p}, us} : Le.Sets()}
  +fin = Noted.st(e, k, l, h, w, md, a, rp, sp, rd, vs, v, p)
  +c3 = {Ma.Let(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), G.Tops()) : Sh.Code}
  +c2 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.KH()), c3) : Sh.Code}
  T.go.yes(Ask(), G.Root.put(G.V(G.Ent()), G.V(G.KL()), G.V(G.KH()), c3), us, vs, Nil{}, v, Me.Bit(Notes(g, e, l, w, md)), fin, room, {==}, Unit{}, asked(e, k, l, h, w, md, a, rp, sp, rd, vs, v, g, f), Wo.bit.yes(Notes(g, e, l, w, md), q),
    T.go.set(G.U0(), G.Root(G.V(G.Ent())), Ma.Put(1, G.V(G.U0()), G.V(G.KL()), c2), us, vs, Nil{}, v, p, fin, room, {==}, Unit{}, (%ep : T.Ev(G.Root(G.V(G.Ent())), us, vs, Nil{}, v, _); root(G.V(G.Ent()), us, vs, Nil{}, v, r, b, e, hr, hb, {==})),
      T.go.put(1, G.V(G.U0()), G.V(G.KL()), c2, up, vs, Nil{}, v, p, l, fin, room, {==}, Unit{}, {==}, {==}, i1,
        T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.KH()), c3, up, vs, [St.Store{1, p, l}], v, U32.add(p, 1), h, fin, room, {==}, (i1, Unit{}), {==}, {==}, i2,
          T.go.set(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), G.Tops(), up, vs, Cs2(l, h, p), v, U32.add(e, 1), fin, room, {==}, (i2, (i1, Unit{})), {==}, {==})))))

# Top
# ---

def Val(+a: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers) -> U32:
  Maybe.default(&2, U32, Ro.Ev(a, 0, us, vs, cs, v), 0)

def Less(+i: U32) -> Sh.Exp:
  G.Pick(Ma.Lt(G.V(G.Ent()), G.V(i)), G.V(G.Ent()), G.V(i))

# the value 1 below the number of the entries, at most 8, as a mask
def Mask(+e: U32) -> U32:
  U32.sub(O.Left(1, Wo.Bits(Me.Pick(Me.Bit(U32.is_lt(e, 8)), e, 8))), 1)

def Masks() -> Sh.Exp:
  Ma.And(G.V(G.Ready()), Ma.Sub(Ma.Shift(Sh.Bin.shl{}, G.K(1), G.Pick(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8))), G.K(1)))

def Us4(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +p: U32) -> Le.Sets():
  Con{Le.Known{G.Ripe(), Me.Pick(Me.Bit(U32.is_lt(U32.add(e, 1), rp)), U32.add(e, 1), rp)}, Con{Le.Known{G.Fc(), k}, Con{Le.Known{G.Aged(), Me.Pick(Me.Bit(U32.is_lt(U32.add(e, 1), a)), U32.add(e, 1), a)}, Us1(e, k, l, h, w, md, a, rp, sp, rd, p)}}}

def Last(+l: U32, +sv: U32, +rv: U32, +us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Watch(), l}, Con{Le.Known{G.Phase(), 0}, Con{Le.Known{G.Watch(), 4294967295}, Con{Le.Known{G.Ready(), rv}, Con{Le.Known{G.Spec(), sv}, us}}}}}

def Spec.v(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +p: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +z: U32) -> U32:
  Val(Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), Us4(e, k, l, h, w, md, a, rp, sp, rd, p), vs, Cs3(e, l, h, p, z), v)

def Us9(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +p: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +z: U32) -> Le.Sets():
  Last(l, Spec.v(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z), U32.and(rd, Mask(U32.add(e, 1))), Us4(e, k, l, h, w, md, a, rp, sp, rd, p))

def Topped(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +p: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +z: U32) -> R.End():
  Some{Me.St{Le.Puts(Us9(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z), vs), St.After(Cs3(e, l, h, p, z), v)}}

def mask(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +rd: U32, +e: U32, +he: T.Ev(G.V(G.Ent()), us, vs, cs, v, e), hr: T.Ev(G.V(G.Ready()), us, vs, cs, v, rd)) -> T.Ev(Masks(), us, vs, cs, v, U32.and(rd, Mask(e))):
  +pk = {G.Pick(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8)) : Sh.Exp}
  +x = Me.Pick(Me.Bit(U32.is_lt(e, 8)), e, 8)
  +hp = {(%Equal.sym(Maybe<&2, U32>, Ro.Ev(G.V(G.Ent()), 0, us, vs, cs, v), Some{e}, he) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Sh.Bin.lt{}, a, 8)), +a => Maybe.bind(&2, U32, U32, _, +b => Some{Me.Pick(a, b, 8)})) == Some{x} : Maybe<&2, U32>}; {==}) : T.Ev(pk, us, vs, cs, v, x)}
  T.ev.op(Sh.Bin.and{}, G.V(G.Ready()), Ma.Sub(Ma.Shift(Sh.Bin.shl{}, G.K(1), pk), G.K(1)), us, vs, cs, v, rd, Mask(e), U32.and(rd, Mask(e)), hr,
    T.ev.op(Sh.Bin.sub{}, Ma.Shift(Sh.Bin.shl{}, G.K(1), pk), G.K(1), us, vs, cs, v, O.Left(1, Wo.Bits(x)), 1, Mask(e),
      T.ev.op(Sh.Bin.shl{}, G.K(1), Ma.And(pk, G.K(31)), us, vs, cs, v, 1, U32.and(x, 31), O.Left(1, Wo.Bits(x)), {==}, T.ev.op(Sh.Bin.and{}, pk, G.K(31), us, vs, cs, v, x, 31, U32.and(x, 31), hp, {==}, {==}), Wo.shl(1, x)), {==}, {==}), {==})

def pick.no(+e: U32, +k: U32, h: {U32.is_lt(e, k) == False{} : Bool}) -> {Some{Me.Pick(Me.Bit(U32.is_lt(e, k)), e, k)} == Some{k} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(e, k), False{}, h) : {Some{Me.Pick(Me.Bit(_), e, k)} == Some{k} : Maybe<&2, U32>}
  {==}

# the frame that was written is read again
def seen(+e: U32, +l: U32, +h: U32, +p: U32, +z: U32, +v: Mm.Buffers, n1: {U32.is_eq(z, p) == False{} : Bool}, n2: {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}) -> {St.Get(Cs3(e, l, h, p, z), v, 1, p) == Some{l} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(z, p), False{}, n1) : {Bool.pick(Maybe<&2, U32>, _, Some{U32.add(e, 1)}, St.Get(Cs2(l, h, p), v, 1, p)) == Some{l} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(U32.add(p, 1), p), False{}, n2) : {Bool.pick(Maybe<&2, U32>, _, Some{h}, St.Get([St.Store{1, p, l}], v, 1, p)) == Some{l} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(p, p), True{}, Q.eq.same(p)) : {Bool.pick(Maybe<&2, U32>, _, Some{l}, Me.Read(v, 1, p)) == Some{l} : Maybe<&2, U32>}
  {==}

def top(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +p: U32, +z: U32, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Reg.shr(r, b), ep: {At.root(b, e) == p : U32}, ez: {U32.sub(b, 1920) == z : U32}, +i1: W.In(v, 1, p), +i2: W.In(v, 1, U32.add(p, 1)), +i3: W.In(v, 1, z),
  n1: {U32.is_eq(z, p) == False{} : Bool}, n2: {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}, lt: {U32.is_lt(U32.add(e, 1), k) == False{} : Bool}, eq: {U32.is_eq(U32.add(e, 1), k) == False{} : Bool}, ne: {U32.is_ne(U32.add(e, 1), 0) == True{} : Bool}, back: {U32.sub(U32.add(e, 1), 1) == e : U32}) ->
  T.Go(G.Top(), Us1(e, k, l, h, w, md, a, rp, sp, rd, p), vs, Cs2(l, h, p), v, Topped(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z)):
  +u1 = {Us1(e, k, l, h, w, md, a, rp, sp, rd, p) : Le.Sets()}
  +c2 = {Cs2(l, h, p) : St.Stores()}
  +c3 = {Cs3(e, l, h, p, z) : St.Stores()}
  +t2 = {(i2, (i1, Unit{})) : St.There(c2, v)}
  +t3 = {(i3, t2) : St.There(c3, v)}
  +e1 = U32.add(e, 1)
  +sv = Spec.v(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z)
  +rv = U32.and(rd, Mask(e1))
  +fin = Topped(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z)
  +u4 = {Us4(e, k, l, h, w, md, a, rp, sp, rd, p) : Le.Sets()}
  +u5 = {Con{Le.Known{G.Spec(), sv}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{G.Ready(), rv}, u5} : Le.Sets()}
  +u7 = {Con{Le.Known{G.Watch(), 4294967295}, u6} : Le.Sets()}
  +u8 = {Con{Le.Known{G.Phase(), 0}, u7} : Le.Sets()}
  +d9 = {G.When(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End())) : Sh.Code}
  +d8 = {Ma.Let(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, d9) : Sh.Code}
  +d7 = {Ma.Let(G.Phase(), G.K(0), G.When(G.V(G.Ent()), d8)) : Sh.Code}
  +d6 = {Ma.Let(G.Watch(), G.None32(), d7) : Sh.Code}
  +d5 = {Ma.Let(G.Ready(), Masks(), d6) : Sh.Code}
  +d4 = {Ma.Let(G.Spec(), Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), d5) : Sh.Code}
  +d3 = {Ma.Let(G.Ripe(), Less(G.Ripe()), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Fc(), Less(G.Fc()), d3) : Sh.Code}
  +u2 = {Con{Le.Known{G.Aged(), Me.Pick(Me.Bit(U32.is_lt(e1, a)), e1, a)}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Fc(), k}, u2} : Le.Sets()}
  T.go.put(1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), G.V(G.Ent()), Ma.Let(G.Aged(), Less(G.Aged()), d2), u1, vs, c2, v, z, e1, fin, room, {==}, t2,
    (%ez : T.Ev(Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920)), u1, vs, c2, v, _);
      T.ev.op(Sh.Bin.sub{}, Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920), u1, vs, c2, v, b, 1920, U32.sub(b, 1920), T.ev.op(Sh.Bin.shr{}, G.Reg(G.Reg.base()), G.K(2), u1, vs, c2, v, r, 2, b, T.ev.at(0, G.K(G.Reg.base()), u1, vs, c2, v, G.Reg.base(), r, {==}, hr), {==}, hb), {==}, {==})), {==}, i3,
  T.go.set(G.Aged(), Less(G.Aged()), d2, u1, vs, c3, v, Me.Pick(Me.Bit(U32.is_lt(e1, a)), e1, a), fin, room, {==}, t3, {==},
  T.go.set(G.Fc(), Less(G.Fc()), d3, u2, vs, c3, v, k, fin, room, {==}, t3, pick.no(e1, k, lt),
  T.go.set(G.Ripe(), Less(G.Ripe()), d4, u3, vs, c3, v, Me.Pick(Me.Bit(U32.is_lt(e1, rp)), e1, rp), fin, room, {==}, t3, {==},
  T.go.set(G.Spec(), Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec())), d5, u4, vs, c3, v, sv, fin, room, {==}, t3, {==},
  T.go.set(G.Ready(), Masks(), d6, u5, vs, c3, v, rv, fin, room, {==}, t3, mask(u5, vs, c3, v, rd, e1, {==}, {==}),
  T.go.set(G.Watch(), G.None32(), d7, u6, vs, c3, v, 4294967295, fin, room, {==}, t3, {==},
  T.go.set(G.Phase(), G.K(0), G.When(G.V(G.Ent()), d8), u7, vs, c3, v, 0, fin, room, {==}, t3, {==},
  T.go.yes(G.V(G.Ent()), d8, u8, vs, c3, v, e1, fin, room, {==}, t3, {==}, ne,
  T.go.set(G.Watch(), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, d9, u8, vs, c3, v, l, fin, room, {==}, t3,
    T.ev.at(1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), u8, vs, c3, v, p, l, (%ep : T.Ev(G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), u8, vs, c3, v, _); root(Ma.Sub(G.V(G.Ent()), G.K(1)), u8, vs, c3, v, r, b, e, hr, hb, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(e1, 1), e, back))), seen(e, l, h, p, z, v, n1, n2)),
  T.go.no(Ma.Eq(G.V(G.Ent()), G.V(G.Fc())), Ma.Let(G.Phase(), G.M(G.Last(1)), Ma.End()), Con{Le.Known{G.Watch(), l}, u8}, vs, c3, v, Me.Bit(U32.is_eq(e1, k)), room, {==}, t3, {==}, Wo.bit.no(U32.is_eq(e1, k), eq))))))))))))

# One after another
# -----------------

def twice.if(q: Bool, +a: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, +y: U32, e: {U32.is_eq(j, i) == q : Bool}, h: {Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), y) == Me.With(U32, rest, i, U32.inc(j), y) : List<&2, U32>}) ->
  {Me.With(U32, Bool.pick(List<&2, U32>, q, Con{x, rest}, Con{a, Me.With(U32, rest, i, U32.inc(j), x)}), i, j, y) == Bool.pick(List<&2, U32>, q, Con{y, rest}, Con{a, Me.With(U32, rest, i, U32.inc(j), y)}) : List<&2, U32>}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, e) : {Bool.pick(List<&2, U32>, _, Con{y, rest}, Con{x, Me.With(U32, rest, i, U32.inc(j), y)}) == Con{y, rest} : List<&2, U32>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.pick(List<&2, U32>, _, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}, Con{a, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), y)}) == Con{a, Me.With(U32, rest, i, U32.inc(j), y)} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{a, z}, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), y), Me.With(U32, rest, i, U32.inc(j), y), h)

# a variable is set two times
def twice(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32, +y: U32) -> {Me.With(U32, Me.With(U32, xs, i, j, x), i, j, y) == Me.With(U32, xs, i, j, y) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      twice.if(U32.is_eq(j, i), a, rest, i, j, x, y, {==}, twice(rest, i, U32.inc(j), x, y))

def undo(+xs: List<&2, U32>, +i: U32, +x: U32, +y: U32, h: {Me.At(U32, xs, i, 0) == Some{y} : Maybe<&2, U32>}) -> {Me.With(U32, Me.With(U32, xs, i, 0, x), i, 0, y) == xs : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Me.With(U32, Me.With(U32, xs, i, 0, x), i, 0, y), Me.With(U32, xs, i, 0, y), xs, twice(xs, i, 0, x, y), Le.with.self(xs, i, 0, y, h))

def some(+xs: List<&2, U32>, +i: U32, +y: U32, h: {Me.At(U32, xs, i, 0) == Some{y} : Maybe<&2, U32>}) -> Le.There(xs, i):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, i, 0), Some{y}, h) : Le.Yes(Maybe.is_some(&2, U32, _))
  {==}

# LEMMA: Top once at the end of the turn, after a change of the entries that asked for it
def late(+xs: List<&2, U32>, +u: Mm.Buffers, +h: {Me.At(U32, xs, G.Again(), 0) == Some{0} : Maybe<&2, U32>}) -> {Me.Code.run(G.Top.late(), 0, 0, 0, Me.With(U32, xs, G.Again(), 0, 1), u) == Me.Code.run(G.Top(), 0, 0, 0, xs, u) : R.End()}:
  +ys = {Me.With(U32, xs, G.Again(), 0, 1) : List<&2, U32>}
  +d = {Ma.Let(G.Again(), G.K(0), G.Top()) : Sh.Code}
  R.if.yes(o => {o == Me.Code.run(G.Top(), 0, 0, 0, xs, u) : R.End()}, G.V(G.Again()), d, Ma.End(), Ma.End(), 0, 0, ys, u, 1, Le.with.same(xs, G.Again(), 0, 1, some(xs, G.Again(), 0, h)), {==},
    Equal.trans(R.End(), R.Then(Me.Code.run(d, 0, 0, 0, ys, u), Ma.End(), 0, 0), Me.Code.run(d, 0, 0, 0, ys, u), Me.Code.run(G.Top(), 0, 0, 0, xs, u), Jp.nothing(Me.Code.run(d, 0, 0, 0, ys, u), 0, 0),
      Equal.cong(List<&2, U32>, R.End(), z => Me.Code.run(G.Top(), 0, 0, 0, z, u), Me.With(U32, ys, G.Again(), 0, 0), xs, undo(xs, G.Again(), 1, 0, h))))

# with no change of them
def late.no(+xs: List<&2, U32>, +u: Mm.Buffers, h: {Me.At(U32, xs, G.Again(), 0) == Some{0} : Maybe<&2, U32>}) -> J.Runs(G.Top.late(), xs, u, xs, u):
  R.if.no(o => {o == Some{Me.St{xs, u}} : R.End()}, G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), Ma.End(), Ma.End(), 0, 0, xs, u, 0, h, {==}, {==})

# LEMMA: the frame is noted
def noted(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +r: U32, +b: U32, +p: U32, +z: U32, +room: Le.Room(vs), h84: {Me.At(U32, vs, G.Again(), 0) == Some{0} : Maybe<&2, U32>}, f: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, q: {Notes(g, e, l, w, md) == True{} : Bool},
  +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Reg.shr(r, b), +ep: {At.root(b, e) == p : U32}, ez: {U32.sub(b, 1920) == z : U32}, +i1: W.In(v, 1, p), +i2: W.In(v, 1, U32.add(p, 1)), i3: W.In(v, 1, z),
  n1: {U32.is_eq(z, p) == False{} : Bool}, n2: {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}, lt: {U32.is_lt(U32.add(e, 1), k) == False{} : Bool}, eq: {U32.is_eq(U32.add(e, 1), k) == False{} : Bool}, ne: {U32.is_ne(U32.add(e, 1), 0) == True{} : Bool}, back: {U32.sub(U32.add(e, 1), 1) == e : U32}) ->
  {Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs), v) == Topped(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z) : R.End()}:
  +xs = {Le.Puts(Us1(e, k, l, h, w, md, a, rp, sp, rd, p), vs) : List<&2, U32>}
  +ys = {Me.With(U32, xs, G.Again(), 0, 1) : List<&2, U32>}
  +u = St.After(Cs2(l, h, p), v)
  +fin = Topped(e, k, l, h, w, md, a, rp, sp, rd, p, vs, v, z)
  Equal.trans(R.End(), Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs), v), Me.Code.run(G.Top.late(), 0, 0, 0, ys, u), fin,
    Le.seq(G.Note(), G.Top.late(), 0, Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs), v, ys, u, writes(e, k, l, h, w, md, a, rp, sp, rd, vs, v, g, r, b, p, room, f, q, hr, hb, ep, i1, i2)),
    Equal.trans(R.End(), Me.Code.run(G.Top.late(), 0, 0, 0, ys, u), Me.Code.run(G.Top(), 0, 0, 0, xs, u), fin,
      late(xs, u, Equal.trans(Maybe<&2, U32>, Me.At(U32, xs, G.Again(), 0), Le.Look(Us1(e, k, l, h, w, md, a, rp, sp, rd, p), vs, G.Again()), Some{0}, Le.look(Us1(e, k, l, h, w, md, a, rp, sp, rd, p), vs, G.Again(), room, {==}), h84)),
      top(e, k, l, h, w, md, a, rp, sp, rd, vs, v, r, b, p, z, room, hr, hb, ep, ez, i1, i2, i3, n1, n2, lt, eq, ne, back)))

# LEMMA: it is left out
def left(+e: U32, +k: U32, +l: U32, +h: U32, +w: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +room: Le.Room(vs), h84: {Me.At(U32, vs, G.Again(), 0) == Some{0} : Maybe<&2, U32>}, f: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, q: {Notes(g, e, l, w, md) == False{} : Bool}) ->
  J.Runs(G.Seq(G.Note(), G.Top.late()), Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs), v, Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs), v):
  +xs = {Le.Puts(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs) : List<&2, U32>}
  +c3 = {Ma.Let(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), G.Tops()) : Sh.Code}
  Equal.trans(R.End(), Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, xs, v), Me.Code.run(G.Top.late(), 0, 0, 0, xs, v), Some{Me.St{xs, v}},
    Le.seq(G.Note(), G.Top.late(), 0, xs, v, xs, v, T.go.no(Ask(), G.Root.put(G.V(G.Ent()), G.V(G.KL()), G.V(G.KH()), c3), Vals(e, k, l, h, w, md, a, rp, sp, rd), vs, Nil{}, v, Me.Bit(Notes(g, e, l, w, md)), room, {==}, Unit{}, asked(e, k, l, h, w, md, a, rp, sp, rd, vs, v, g, f), Wo.bit.no(Notes(g, e, l, w, md), q))),
    late.no(xs, v, Equal.trans(Maybe<&2, U32>, Me.At(U32, xs, G.Again(), 0), Le.Look(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs, G.Again()), Some{0}, Le.look(Vals(e, k, l, h, w, md, a, rp, sp, rd), vs, G.Again(), room, {==}), h84)))
