# lanes: what the code of Show does
# =================================
#
# Show of ../../Machine/group.bend on a slice, step by step, with all its words: Moves (a lane in a room at the end of its old space comes back to its nursery), Froze (the nursery goes on behind the cells, the
# old space is empty), Nexts (another nursery, when little is left and the memory has room for it), Shorts (the lane says that its memory is short). ./lanes_show_space.bend says it in the words of lanes_show.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ./lanes_show_slack.bend as Sk

# What the lane knows
# -------------------

# its number, where its links are, and three of them: the class of the pieces, the pages that a stop needs, and whether memory was asked for
def Links(+c: Kn.At, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32) -> Data:
  K.P2(Kn.Ev(c, G.V(G.Me()), me), K.P2(Kn.Ev(c, G.V(G.Rel()), rel), K.P2(Kn.Reads(c, 0, U32.add(rel, G.At.class()), cl), K.P2(Kn.Reads(c, 0, U32.add(rel, G.At.need()), nd), Kn.Reads(c, 0, U32.add(rel, G.At.short()), sh)))))

# the links are no registers
def Far(+rel: U32) -> Data:
  K.P2({U32.is_le(64, U32.add(rel, G.At.class())) == True{} : Bool}, K.P2({U32.is_le(64, U32.add(rel, G.At.need())) == True{} : Bool}, {U32.is_le(64, U32.add(rel, G.At.short())) == True{} : Bool}))

# after writes to registers, and with other variables that say the same number and place
def links.over(+n: U32, +us: Le.Sets(), +ws: Le.Sets(), +vs: List<&2, U32>, +ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, f: Far(rel), +l: {Kn.Lows(ps) == True{} : Bool},
  em: Kn.Ev(Kn.At{n, ws, vs, cs, bs}, G.V(G.Me()), me), er: Kn.Ev(Kn.At{n, ws, vs, cs, bs}, G.V(G.Rel()), rel), h: Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh)) -> Links(Kn.At{n, ws, vs, Kn.Over(ps, cs), bs}, me, rel, cl, nd, sh):
  (f1, (f2, f3)) = f
  (_, (_, (h1, (h2, h3)))) = h
  (em, (er, (Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(ps, cs), bs, 0, U32.add(rel, G.At.class())), St.Get(cs, bs, 0, U32.add(rel, G.At.class())), Some{cl}, Kn.far(ps, cs, bs, 0, U32.add(rel, G.At.class()), f1, l), h1),
    (Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(ps, cs), bs, 0, U32.add(rel, G.At.need())), St.Get(cs, bs, 0, U32.add(rel, G.At.need())), Some{nd}, Kn.far(ps, cs, bs, 0, U32.add(rel, G.At.need()), f2, l), h2),
      Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(ps, cs), bs, 0, U32.add(rel, G.At.short())), St.Get(cs, bs, 0, U32.add(rel, G.At.short())), Some{sh}, Kn.far(ps, cs, bs, 0, U32.add(rel, G.At.short()), f3, l), h3)))))

# The questions
# -------------

# the bytes of a nursery. z: those of the first lane, for the class of the pieces
def Bytes(+me: U32, +z: U32) -> U32:
  Me.Pick(me, U32.shln(G.Helper.nursery(), 3n), z)

def Sized(+cl: U32, +z: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shr{}, U32.shln(G.Nursery(), 3n), U32.and(cl, 31)) == Some{z} : Maybe<&2, U32>}

def link(+c: Kn.At, +rel: U32, +i: U32, +x: U32, er: Kn.Ev(c, G.V(G.Rel()), rel), h: Kn.Reads(c, 0, U32.add(rel, i), x), ek: Kn.Ev(c, G.K(i), i)) -> Kn.Ev(c, G.M(G.K(i)), x):
  Kn.at(c, 0, Ma.Add(G.V(G.Rel()), G.K(i)), U32.add(rel, i), x, Kn.op(c, Sh.Bin.add{}, G.V(G.Rel()), G.K(i), rel, i, U32.add(rel, i), er, ek, {==}), h)

def const(+c: Kn.At, +i: U32) -> Kn.Ev(c, G.K(i), i):
  match c:
    case Kn.At{_, _, _, _, _}:
      {==}

def reg(+c: Kn.At, +i: U32, +x: U32, h: Kn.Reads(c, 0, i, x)) -> Kn.Ev(c, G.Reg(i), x):
  Kn.at(c, 0, G.K(i), i, x, const(c, i), h)

def bytes(+c: Kn.At, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, h: Links(c, me, rel, cl, nd, sh), hz: Sized(cl, z)) -> Kn.Ev(c, G.Nursery.bytes(), Bytes(me, z)):
  (em, (er, (h1, _))) = h
  Kn.pick(c, G.V(G.Me()), G.K(U32.shln(G.Helper.nursery(), 3n)), Ma.Shift(Sh.Bin.shr{}, G.K(U32.shln(G.Nursery(), 3n)), G.M(G.K(G.At.class()))), me, U32.shln(G.Helper.nursery(), 3n), z, em, const(c, U32.shln(G.Helper.nursery(), 3n)),
    Kn.op(c, Sh.Bin.shr{}, G.K(U32.shln(G.Nursery(), 3n)), Ma.And(G.M(G.K(G.At.class())), G.K(31)), U32.shln(G.Nursery(), 3n), U32.and(cl, 31), z, const(c, U32.shln(G.Nursery(), 3n)),
      Kn.op(c, Sh.Bin.and{}, G.M(G.K(G.At.class())), G.K(31), cl, 31, U32.and(cl, 31), link(c, rel, G.At.class(), cl, er, h1, const(c, G.At.class())), const(c, 31), {==}), hz))

# little is left of the nursery that ends at lm, from a on. nb: the bytes of a nursery. a may be up to 512 bytes behind lm
def Tight(+lm: U32, +a: U32, +nb: U32) -> Bool:
  U32.is_lt(U32.sub(U32.add(lm, 512), a), U32.add(O.Right(nb, 2n), 512))

def tight(+c: Kn.At, +e: Sh.Exp, +a: U32, +lm: U32, +nb: U32, hl: Kn.Reads(c, 0, 50, lm), ha: Kn.Ev(c, e, a), hb: Kn.Ev(c, G.Nursery.bytes(), nb)) -> Kn.Ev(c, G.Cramped(e), Me.Bit(Tight(lm, a, nb))):
  +x = U32.sub(U32.add(lm, 512), a)
  +y = U32.add(O.Right(nb, 2n), 512)
  Kn.op(c, Sh.Bin.lt{}, Ma.Sub(Ma.Add(G.Reg(50), G.K(512)), e), Ma.Add(Ma.Shr(G.Nursery.bytes(), 2), G.K(512)), x, y, Me.Bit(Tight(lm, a, nb)),
    Kn.op(c, Sh.Bin.sub{}, Ma.Add(G.Reg(50), G.K(512)), e, U32.add(lm, 512), a, x, Kn.op(c, Sh.Bin.add{}, G.Reg(50), G.K(512), lm, 512, U32.add(lm, 512), reg(c, 50, lm, hl), const(c, 512), {==}), ha, {==}),
    Kn.op(c, Sh.Bin.add{}, Ma.Shr(G.Nursery.bytes(), 2), G.K(512), O.Right(nb, 2n), 512, y, Kn.op(c, Sh.Bin.shr{}, G.Nursery.bytes(), G.K(2), nb, 2, O.Right(nb, 2n), hb, const(c, 2), {==}), const(c, 512), {==}), {==})

# the memory has room for another nursery at o. en: where the memory of the lane ends; al: how many pages there are. For the first lane this is asked of the pages nd that a stop needed as the dispatch began, and of
# the memory of now
def Fits(+me: U32, +o: U32, +en: U32, +nd: U32, +al: U32, +nb: U32) -> Bool:
  Bool.pick(Bool, U32.is_ne(me, 0), U32.is_lt(O.Left(nb, 1n), U32.sub(en, o)), Bool.and(U32.is_lt(U32.add(nd, O.Right(nb, 15n)), al), U32.is_lt(U32.add(O.Right(o, 16n), O.Right(nb, 15n)), al)))

def and.bits(a: Bool, b: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(a), Me.Bit(b)) == Some{Me.Bit(Bool.and(a, b))} : Maybe<&2, U32>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# a number of pages and that of a nursery twice are less than all
def pages(+c: Kn.At, +e: Sh.Exp, +x: U32, +nb: U32, +al: U32, he: Kn.Ev(c, e, x), hb: Kn.Ev(c, G.Nursery.bytes(), nb), ha: Kn.Reads(c, 0, 34, al)) -> Kn.Ev(c, Ma.Lt(Ma.Add(e, Ma.Shr(G.Nursery.bytes(), 15)), G.Reg(G.Pages.all())), Me.Bit(U32.is_lt(U32.add(x, O.Right(nb, 15n)), al))):
  +y = O.Right(nb, 15n)
  Kn.op(c, Sh.Bin.lt{}, Ma.Add(e, Ma.Shr(G.Nursery.bytes(), 15)), G.Reg(G.Pages.all()), U32.add(x, y), al, Me.Bit(U32.is_lt(U32.add(x, y), al)), Kn.op(c, Sh.Bin.add{}, e, Ma.Shr(G.Nursery.bytes(), 15), x, y, U32.add(x, y), he, Kn.op(c, Sh.Bin.shr{}, G.Nursery.bytes(), G.K(15), nb, 15, y, hb, const(c, 15), {==}), {==}),
    reg(c, 34, al, ha), {==})

def fits(+c: Kn.At, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +o: U32, +en: U32, +al: U32, +nb: U32, +h: Links(c, me, rel, cl, nd, sh), +hb: Kn.Ev(c, G.Nursery.bytes(), nb), +ho: Kn.Reads(c, 0, 24, o), he: Kn.Reads(c, 0, 28, en), +ha: Kn.Reads(c, 0, 34, al)) ->
  Kn.Ev(c, G.Nursery.fits(), Me.Bit(Fits(me, o, en, nd, al, nb))):
  (em, (er, (_, (hn, _)))) = h
  +a = U32.is_lt(O.Left(nb, 1n), U32.sub(en, o))
  +x = U32.is_lt(U32.add(nd, O.Right(nb, 15n)), al)
  +y = U32.is_lt(U32.add(O.Right(o, 16n), O.Right(nb, 15n)), al)
  +b = Bool.and(x, y)
  +n1 = Ma.Lt(Ma.Add(G.M(G.K(G.At.need())), Ma.Shr(G.Nursery.bytes(), 15)), G.Reg(G.Pages.all()))
  +n2 = Ma.Lt(Ma.Add(Ma.Shr(G.Reg(24), 16), Ma.Shr(G.Nursery.bytes(), 15)), G.Reg(G.Pages.all()))
  %Kn.pick.bit(U32.is_ne(me, 0), a, b) : Kn.Ev(c, G.Nursery.fits(), _)
  Kn.pick(c, G.V(G.Me()), Ma.Lt(Ma.Shl(G.Nursery.bytes(), 1), Ma.Sub(G.Reg(28), G.Reg(24))), Ma.And(n1, n2), me, Me.Bit(a), Me.Bit(b), em,
    Kn.op(c, Sh.Bin.lt{}, Ma.Shl(G.Nursery.bytes(), 1), Ma.Sub(G.Reg(28), G.Reg(24)), O.Left(nb, 1n), U32.sub(en, o), Me.Bit(a), Kn.op(c, Sh.Bin.shl{}, G.Nursery.bytes(), G.K(1), nb, 1, O.Left(nb, 1n), hb, const(c, 1), {==}),
      Kn.op(c, Sh.Bin.sub{}, G.Reg(28), G.Reg(24), en, o, U32.sub(en, o), reg(c, 28, en, he), reg(c, 24, o, ho), {==}), {==}),
    Kn.op(c, Sh.Bin.and{}, n1, n2, Me.Bit(x), Me.Bit(y), Me.Bit(b), pages(c, G.M(G.K(G.At.need())), nd, nb, al, link(c, rel, G.At.need(), nd, er, hn, const(c, G.At.need())), hb, ha),
      pages(c, Ma.Shr(G.Reg(24), 16), O.Right(o, 16n), nb, al, Kn.op(c, Sh.Bin.shr{}, G.Reg(24), G.K(16), o, 16, O.Right(o, 16n), reg(c, 24, o, ho), const(c, 16), {==}), hb, ha), and.bits(x, y)))

# The places that are written
# ---------------------------

def Places(+bs: Mm.Buffers, +rel: U32) -> Data:
  K.P2(K.P2(W.In(bs, 0, 16), K.P2(W.In(bs, 0, 18), K.P2(W.In(bs, 0, 20), K.P2(W.In(bs, 0, 22), K.P2(W.In(bs, 0, 24), K.P2(W.In(bs, 0, 26), K.P2(W.In(bs, 0, 23), W.In(bs, 0, 27)))))))),
    K.P2(K.P2(W.In(bs, 0, 28), K.P2(W.In(bs, 0, 32), K.P2(W.In(bs, 0, 40), K.P2(W.In(bs, 0, 42), K.P2(W.In(bs, 0, 50), W.In(bs, 0, 56)))))), K.P2(W.In(bs, 0, U32.add(rel, G.At.full())), W.In(bs, 0, U32.add(rel, G.At.short())))))

def there.over(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, h: St.There(ps, bs), g: St.There(cs, bs)) -> St.There(Kn.Over(ps, cs), bs):
  match ps h:
    case Nil{} _:
      g
    case Con{St.Store{_, _, _}, rest} Tuple{a, t}:
      (a, there.over(rest, cs, bs, t, g))

# Moves
# -----

# b: whether the lane is in its nursery. hp: its free memory, st and lm: its nursery
def Moves(b: Bool, +hp: U32, +st: U32, +lm: U32) -> St.Stores():
  match b:
    case True{}:
      Nil{}
    case False{}:
      [St.Store{0, 18, lm}, St.Store{0, 16, st}, St.Store{0, 24, hp}]

def Moves.code() -> Sh.Code:
  G.When(Ma.Ne(G.Reg(18), G.Reg(50)), Ma.Put(0, G.K(24), G.Reg(16), Ma.Put(0, G.K(16), G.Reg(40), Ma.Put(0, G.K(18), G.Reg(50), Ma.End()))))

def moves.places(b: Bool, +bs: Mm.Buffers, +rel: U32, +hp: U32, +st: U32, +lm: U32, h: Places(bs, rel)) -> St.There(Moves(b, hp, st, lm), bs):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{Tuple{a, Tuple{b, Tuple{_, Tuple{_, Tuple{c, _}}}}}, _}:
      (b, (a, (c, Unit{})))

def ne.of(+x: U32, +lm: U32, +b: Bool, h: {U32.is_eq(x, lm) == b : Bool}) -> {U32.is_ne(Me.Bit(U32.is_ne(x, lm)), 0) == Bool.not(b) : Bool}:
  %h : {U32.is_ne(Me.Bit(U32.is_ne(x, lm)), 0) == Bool.not(_) : Bool}
  Kn.bit(U32.is_ne(x, lm))

def moves(b: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +hp: U32, +x: U32, +st: U32, +lm: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel),
  +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +h18: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 18, x), +h40: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 40, st), +h50: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 50, lm), +e: {U32.is_eq(x, lm) == b : Bool}) ->
  Kn.Does(Moves.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Moves(b, hp, st, lm), cs), bs}):
  match b pl:
    case True{} _:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(False{}, Ma.Ne(G.Reg(18), G.Reg(50)), Ma.Put(0, G.K(24), G.Reg(16), Ma.Put(0, G.K(16), G.Reg(40), Ma.Put(0, G.K(18), G.Reg(50), Ma.End()))), Ma.End(), c, Me.Bit(U32.is_ne(x, lm)), c, f,
        Kn.op(c, Sh.Bin.ne{}, G.Reg(18), G.Reg(50), x, lm, Me.Bit(U32.is_ne(x, lm)), reg(c, 18, x, h18), reg(c, 50, lm, h50), {==}), ne.of(x, lm, True{}, e), Kn.end(c))
    case False{} Tuple{Tuple{+i16, Tuple{+i18, Tuple{_, Tuple{_, Tuple{+i24, _}}}}}, _}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +c1 = Kn.Written(c, 0, 24, hp)
      +c2 = Kn.Written(c1, 0, 16, st)
      +z = {Kn.At{n, us, vs, Kn.Over(Moves(False{}, hp, st, lm), cs), bs} : Kn.At}
      +f1 = Kn.fine.put(c, 0, 24, hp, f, i24)
      +f2 = Kn.fine.put(c1, 0, 16, st, f1, i16)
      Kn.ask(True{}, Ma.Ne(G.Reg(18), G.Reg(50)), Ma.Put(0, G.K(24), G.Reg(16), Ma.Put(0, G.K(16), G.Reg(40), Ma.Put(0, G.K(18), G.Reg(50), Ma.End()))), Ma.End(), c, Me.Bit(U32.is_ne(x, lm)), z, f,
        Kn.op(c, Sh.Bin.ne{}, G.Reg(18), G.Reg(50), x, lm, Me.Bit(U32.is_ne(x, lm)), reg(c, 18, x, h18), reg(c, 50, lm, h50), {==}), ne.of(x, lm, False{}, e),
        Kn.put(c, 0, G.K(24), G.Reg(16), Ma.Put(0, G.K(16), G.Reg(40), Ma.Put(0, G.K(18), G.Reg(50), Ma.End())), 24, hp, z, f, {==}, reg(c, 16, hp, h16), i24,
          Kn.put(c1, 0, G.K(16), G.Reg(40), Ma.Put(0, G.K(18), G.Reg(50), Ma.End()), 16, st, z, f1, {==}, reg(c1, 40, st, h40), i16,
            Kn.put(c2, 0, G.K(18), G.Reg(50), Ma.End(), 18, lm, z, f2, {==}, reg(c2, 50, lm, h50), i18, Kn.end(z)))))

# Froze
# -----

# what is written, with the old space at o
def Frozen(+o: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 27, Sk.Carry(o)}, Con{St.Store{0, 26, U32.add(o, Cc.Slack8())}, Con{St.Store{0, 23, Sk.Carry(o)}, Con{St.Store{0, 22, U32.add(o, Cc.Slack8())}, Con{St.Store{0, 24, o}, Con{St.Store{0, 20, o}, Con{St.Store{0, 56, o}, Con{St.Store{0, 42, o}, cs}}}}}}}}

def Freeze.rest() -> Sh.Code:
  Ma.Put(0, G.K(G.Reg.old()), G.V(G.T()), Ma.Put(0, G.K(G.Reg.slide()), G.V(G.T()), Ma.Put(0, G.K(20), G.V(G.T()), Ma.Put(0, G.K(24), G.V(G.T()), Ma.Let(G.T(), Ma.Add(G.V(G.T()), G.K(Cc.Slack8())), G.Ends.put(G.V(G.T()), Ma.Lt(G.V(G.T()), G.K(Cc.Slack8())), Ma.End()))))))

# the nursery starts at p, and the old space at o
def Froze(+p: U32, +o: U32) -> St.Stores():
  Frozen(o, [St.Store{0, 40, p}])

def froze.places(+bs: Mm.Buffers, +rel: U32, +p: U32, +o: U32, h: Places(bs, rel)) -> St.There(Froze(p, o), bs):
  ((_, (_, (i20, (i22, (i24, (i26, (i23, i27))))))), ((_, (_, (i40, (i42, (_, i56))))), _)) = h
  (i27, (i26, (i23, (i22, (i24, (i20, (i56, (i42, (i40, Unit{})))))))))

def freeze.run(+e: Sh.Exp, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +r: Le.Room(vs), +g: Le.Yes(Le.Sets.ok(us)), +t: St.There(Frozen(o, cs), bs), h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{o} : Maybe<&2, U32>}) ->
  {Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{Le.Puts(Cc.Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}} : Maybe<&2, Me.St>}:
  (_, (_, (_, (_, (_, (_, (_, (_, +t0)))))))) = t
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)), Me.Code.run(Freeze.rest(), n, 0, 0, Le.Puts(Con{Le.Known{G.T(), o}, us}, vs), St.After(cs, bs)),
    Some{Me.St{Le.Puts(Cc.Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}},
    Ro.set(G.T(), e, Freeze.rest(), n, us, vs, cs, bs, o, r, g, t0, h),
    Ro.row(Freeze.rest(), n, Con{Le.Known{G.T(), o}, us}, vs, cs, bs, Ro.Env{Cc.Frozen.vars(o, us), Frozen(o, cs)}, r, g, {==}, t, {==}))

def freeze(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +e: Sh.Exp, +o: U32, f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), t: St.There(Frozen(o, Nil{}), bs), h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, e, o)) ->
  Kn.Does(G.Freeze(e), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Cc.Frozen.vars(o, us), vs, Frozen(o, cs), bs}):
  (r, (g, t0)) = f
  freeze.run(e, n, us, vs, cs, bs, o, r, g, there.over(Frozen(o, Nil{}), cs, bs, t, t0), h)

def frozen.places(+bs: Mm.Buffers, +rel: U32, +o: U32, h: Places(bs, rel)) -> St.There(Frozen(o, Nil{}), bs):
  ((_, (_, (i20, (i22, (i24, (i26, (i23, i27))))))), ((_, (_, (_, (i42, (_, i56))))), _)) = h
  (i27, (i26, (i23, (i22, (i24, (i20, (i56, (i42, Unit{}))))))))

# Nexts
# -----

# the memory of the lane ends at its new nursery, when it did not reach so far. w: how many pages it uses then
def Grows(g: Bool, +w: U32) -> St.Stores():
  match g:
    case True{}:
      [St.Store{0, 28, O.Left(w, 16n)}, St.Store{0, 32, w}]
    case False{}:
      Nil{}

def Up(+u: U32) -> U32:
  O.Right(U32.add(u, 65535), 16n)

# the new nursery, from o to u
def New(+o: U32, +u: U32) -> St.Stores():
  [St.Store{0, 18, U32.sub(u, 512)}, St.Store{0, 50, U32.sub(u, 512)}, St.Store{0, 16, o}, St.Store{0, 40, o}]

def Nexts(q: Bool, g: Bool, +o: U32, +u: U32) -> St.Stores():
  match q:
    case True{}:
      Frozen(u, Kn.Over(Grows(g, Up(u)), New(o, u)))
    case False{}:
      Nil{}

def Nexts.vars(q: Bool, +u: U32, us: Le.Sets()) -> Le.Sets():
  match q:
    case True{}:
      Cc.Frozen.vars(u, Con{Le.Known{G.U0(), u}, us})
    case False{}:
      us

def grows.places(g: Bool, +bs: Mm.Buffers, +rel: U32, +w: U32, h: Places(bs, rel)) -> St.There(Grows(g, w), bs):
  match g h:
    case True{} Tuple{_, Tuple{Tuple{i28, Tuple{i32, _}}, _}}:
      (i28, (i32, Unit{}))
    case False{} _:
      Unit{}

def new.places(+bs: Mm.Buffers, +rel: U32, +o: U32, +u: U32, h: Places(bs, rel)) -> St.There(New(o, u), bs):
  ((i16, (i18, _)), ((_, (_, (i40, (_, (i50, _))))), _)) = h
  (i18, (i50, (i16, (i40, Unit{}))))

def nexts.places(q: Bool, +g: Bool, +bs: Mm.Buffers, +rel: U32, +o: U32, +u: U32, +h: Places(bs, rel)) -> St.There(Nexts(q, g, o, u), bs):
  match q:
    case True{}:
      there.over(Frozen(u, Nil{}), Kn.Over(Grows(g, Up(u)), New(o, u)), bs, frozen.places(bs, rel, u, h), there.over(Grows(g, Up(u)), New(o, u), bs, grows.places(g, bs, rel, Up(u), h), new.places(bs, rel, o, u, h)))
    case False{}:
      Unit{}

def Grow.puts() -> Sh.Code:
  Ma.Put(0, G.K(G.Pages.used()), Ma.Shr(Ma.Add(G.V(G.U0()), G.K(65535)), 16), Ma.Put(0, G.K(28), Ma.Shl(G.Reg(G.Pages.used()), 16), Ma.End()))

def grows(g: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +u: U32, +en: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +hu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u), +h28: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 28, en),
  +e: {U32.is_lt(en, u) == g : Bool}) -> Kn.Does(G.When(Ma.Lt(G.Reg(28), G.V(G.U0())), Grow.puts()), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Grows(g, Up(u)), cs), bs}):
  match g pl:
    case True{} Tuple{_, Tuple{Tuple{+i28, Tuple{+i32, _}}, _}}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +c1 = Kn.Written(c, 0, 32, Up(u))
      +z = {Kn.At{n, us, vs, Kn.Over(Grows(True{}, Up(u)), cs), bs} : Kn.At}
      Kn.ask(True{}, Ma.Lt(G.Reg(28), G.V(G.U0())), Grow.puts(), Ma.End(), c, Me.Bit(U32.is_lt(en, u)), z, f, Kn.op(c, Sh.Bin.lt{}, G.Reg(28), G.V(G.U0()), en, u, Me.Bit(U32.is_lt(en, u)), reg(c, 28, en, h28), hu, {==}),
        Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_lt(en, u)), 0), U32.is_lt(en, u), True{}, Kn.bit(U32.is_lt(en, u)), e),
        Kn.put(c, 0, G.K(32), Ma.Shr(Ma.Add(G.V(G.U0()), G.K(65535)), 16), Ma.Put(0, G.K(28), Ma.Shl(G.Reg(G.Pages.used()), 16), Ma.End()), 32, Up(u), z, f, {==},
          Kn.op(c, Sh.Bin.shr{}, Ma.Add(G.V(G.U0()), G.K(65535)), G.K(16), U32.add(u, 65535), 16, Up(u), Kn.op(c, Sh.Bin.add{}, G.V(G.U0()), G.K(65535), u, 65535, U32.add(u, 65535), hu, {==}, {==}), {==}, {==}), i32,
          Kn.put(c1, 0, G.K(28), Ma.Shl(G.Reg(G.Pages.used()), 16), Ma.End(), 28, O.Left(Up(u), 16n), z, Kn.fine.put(c, 0, 32, Up(u), f, i32), {==}, Kn.op(c1, Sh.Bin.shl{}, G.Reg(32), G.K(16), Up(u), 16, O.Left(Up(u), 16n), {==}, {==}, {==}), i28, Kn.end(z))))
    case False{} _:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(False{}, Ma.Lt(G.Reg(28), G.V(G.U0())), Grow.puts(), Ma.End(), c, Me.Bit(U32.is_lt(en, u)), c, f, Kn.op(c, Sh.Bin.lt{}, G.Reg(28), G.V(G.U0()), en, u, Me.Bit(U32.is_lt(en, u)), reg(c, 28, en, h28), hu, {==}),
        Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_lt(en, u)), 0), U32.is_lt(en, u), False{}, Kn.bit(U32.is_lt(en, u)), e), Kn.end(c))

def Next.code() -> Sh.Code:
  G.Seq(G.When(Ma.Lt(G.Reg(28), G.V(G.U0())), Grow.puts()), G.Freeze(G.V(G.U0())))

def Next.puts() -> Sh.Code:
  Ma.Put(0, G.K(40), G.Reg(24), Ma.Put(0, G.K(16), G.Reg(24), Ma.Put(0, G.K(50), Ma.Sub(G.V(G.U0()), G.K(512)), Ma.Put(0, G.K(18), Ma.Sub(G.V(G.U0()), G.K(512)), Next.code()))))

# whether the lane takes another nursery: little is left behind p, and there is room
def Takes(+me: U32, +p: U32, +lm: U32, +o: U32, +en: U32, +nd: U32, +al: U32, +nb: U32) -> Bool:
  Bool.and(Tight(lm, p, nb), Fits(me, o, en, nd, al, nb))

def next.end(+g: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +o: U32, +u: U32, +en: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +hu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u),
  +h28: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 28, en), +e: {U32.is_lt(en, u) == g : Bool}) -> Kn.Does(Next.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Cc.Frozen.vars(u, us), vs, Frozen(u, Kn.Over(Grows(g, Up(u)), cs)), bs}):
  (r, (gg, t)) = f
  +cs1 = Kn.Over(Grows(g, Up(u)), cs)
  Kn.seq(G.When(Ma.Lt(G.Reg(28), G.V(G.U0())), Grow.puts()), G.Freeze(G.V(G.U0())), n, vs, bs, us, cs, us, cs1, Kn.At{n, Cc.Frozen.vars(u, us), vs, Frozen(u, cs1), bs}, grows(g, n, us, vs, cs, bs, rel, u, en, f, pl, hu, h28, e),
    freeze(n, us, vs, cs1, bs, G.V(G.U0()), u, (r, (gg, there.over(Grows(g, Up(u)), cs, bs, grows.places(g, bs, rel, Up(u), pl), t))), frozen.places(bs, rel, u, pl), hu))

def next.puts(+g: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +o: U32, +u: U32, +en: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +hu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u),
  +h24: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 24, o), +h28: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 28, en), +e: {U32.is_lt(en, u) == g : Bool}) -> Kn.Does(Next.puts(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Cc.Frozen.vars(u, us), vs, Kn.Over(Nexts(True{}, g, o, u), cs), bs}):
  ((+i16, (+i18, _)), ((_, (_, (+i40, (_, (+i50, _))))), _)) = pl
  +l = U32.sub(u, 512)
  +c1 = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +c2 = Kn.Written(c1, 0, 40, o)
  +c3 = Kn.Written(c2, 0, 16, o)
  +c4 = Kn.Written(c3, 0, 50, l)
  +f2 = Kn.fine.put(c1, 0, 40, o, f, i40)
  +f3 = Kn.fine.put(c2, 0, 16, o, f2, i16)
  +f4 = Kn.fine.put(c3, 0, 50, l, f3, i50)
  +f5 = Kn.fine.put(c4, 0, 18, l, f4, i18)
  +z = {Kn.At{n, Cc.Frozen.vars(u, us), vs, Kn.Over(Nexts(True{}, g, o, u), cs), bs} : Kn.At}
  +d4 = Ma.Put(0, G.K(18), Ma.Sub(G.V(G.U0()), G.K(512)), Next.code())
  +d3 = Ma.Put(0, G.K(50), Ma.Sub(G.V(G.U0()), G.K(512)), d4)
  Kn.put(c1, 0, G.K(40), G.Reg(24), Ma.Put(0, G.K(16), G.Reg(24), d3), 40, o, z, f, {==}, reg(c1, 24, o, h24), i40,
    Kn.put(c2, 0, G.K(16), G.Reg(24), d3, 16, o, z, f2, {==}, reg(c2, 24, o, h24), i16,
      Kn.put(c3, 0, G.K(50), Ma.Sub(G.V(G.U0()), G.K(512)), d4, 50, l, z, f3, {==}, Kn.op(c3, Sh.Bin.sub{}, G.V(G.U0()), G.K(512), u, 512, l, hu, {==}, {==}), i50,
        Kn.put(c4, 0, G.K(18), Ma.Sub(G.V(G.U0()), G.K(512)), Next.code(), 18, l, z, f4, {==}, Kn.op(c4, Sh.Bin.sub{}, G.V(G.U0()), G.K(512), u, 512, l, hu, {==}, {==}), i18,
          (%Equal.sym(St.Stores(), Kn.Over(Kn.Over(Grows(g, Up(u)), New(o, u)), cs), Kn.Over(Grows(g, Up(u)), Kn.Over(New(o, u), cs)), Kn.over.two(Grows(g, Up(u)), New(o, u), cs)) :
            Kn.Does(Next.code(), Kn.At{n, us, vs, Kn.Over(New(o, u), cs), bs}, Kn.At{n, Cc.Frozen.vars(u, us), vs, Frozen(u, _), bs});
            next.end(g, n, us, vs, Kn.Over(New(o, u), cs), bs, rel, o, u, en, f5, pl, hu, h28, e))))))

def nexts(q: Bool, +g: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +p: U32, +lm: U32, +o: U32, +en: U32, +al: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel),
  +hl: Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sized(cl, z), +h24: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 24, o), +h28: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 28, en), +h34: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 34, al), +h40: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 40, p),
  +h50: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 50, lm), +eq: {Takes(me, p, lm, o, en, nd, al, Bytes(me, z)) == q : Bool}, +e: {U32.is_lt(en, U32.add(o, Bytes(me, z))) == g : Bool}) ->
  Kn.Does(G.Nursery.next(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Nexts.vars(q, U32.add(o, Bytes(me, z)), us), vs, Kn.Over(Nexts(q, g, o, U32.add(o, Bytes(me, z))), cs), bs}):
  match q:
    case True{}:
      +nb = Bytes(me, z)
      +u = U32.add(o, nb)
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +hb = bytes(c, me, rel, cl, nd, sh, z, hl, hz)
      +a = Tight(lm, p, nb)
      +b = Fits(me, o, en, nd, al, nb)
      +y = {Kn.At{n, Cc.Frozen.vars(u, Con{Le.Known{G.U0(), u}, us}), vs, Kn.Over(Nexts(True{}, g, o, u), cs), bs} : Kn.At}
      Kn.ask(True{}, Ma.And(G.Cramped(G.Reg(40)), G.Nursery.fits()), Ma.Let(G.U0(), Ma.Add(G.Reg(24), G.Nursery.bytes()), Next.puts()), Ma.End(), c, U32.and(Me.Bit(a), Me.Bit(b)), y, f,
        Kn.op(c, Sh.Bin.and{}, G.Cramped(G.Reg(40)), G.Nursery.fits(), Me.Bit(a), Me.Bit(b), U32.and(Me.Bit(a), Me.Bit(b)), tight(c, G.Reg(40), p, lm, nb, h50, reg(c, 40, p, h40), hb), fits(c, me, rel, cl, nd, sh, o, en, al, nb, hl, hb, h24, h28, h34), {==}),
        Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0), Bool.and(a, b), True{}, Kn.both(a, b), eq),
        Kn.set(c, G.U0(), Ma.Add(G.Reg(24), G.Nursery.bytes()), Next.puts(), u, y, f, Kn.op(c, Sh.Bin.add{}, G.Reg(24), G.Nursery.bytes(), o, nb, u, reg(c, 24, o, h24), hb, {==}),
          next.puts(g, n, Con{Le.Known{G.U0(), u}, us}, vs, cs, bs, rel, o, u, en, Kn.fine.set(c, G.U0(), u, f, {==}), pl, {==}, h24, h28, e)))
    case False{}:
      +nb = Bytes(me, z)
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +hb = bytes(c, me, rel, cl, nd, sh, z, hl, hz)
      +a = Tight(lm, p, nb)
      +b = Fits(me, o, en, nd, al, nb)
      Kn.ask(False{}, Ma.And(G.Cramped(G.Reg(40)), G.Nursery.fits()), Ma.Let(G.U0(), Ma.Add(G.Reg(24), G.Nursery.bytes()), Next.puts()), Ma.End(), c, U32.and(Me.Bit(a), Me.Bit(b)), c, f,
        Kn.op(c, Sh.Bin.and{}, G.Cramped(G.Reg(40)), G.Nursery.fits(), Me.Bit(a), Me.Bit(b), U32.and(Me.Bit(a), Me.Bit(b)), tight(c, G.Reg(40), p, lm, nb, h50, reg(c, 40, p, h40), hb), fits(c, me, rel, cl, nd, sh, o, en, al, nb, hl, hb, h24, h28, h34), {==}),
        Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0), Bool.and(a, b), False{}, Kn.both(a, b), eq), Kn.end(c))

# Shorts
# ------

# t: whether little is left all the same. m: whether the lane is another one than the first; b3: whether the host refused memory; b0: whether nobody asked for it
def Shorts(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32) -> St.Stores():
  match t m b3 b0:
    case False{} _ _ _:
      Nil{}
    case True{} True{} _ _:
      [St.Store{0, U32.add(rel, G.At.full()), 1}]
    case True{} False{} True{} _:
      [St.Store{0, U32.add(rel, G.At.full()), 1}]
    case True{} False{} False{} True{}:
      [St.Store{0, U32.add(rel, G.At.short()), 1}]
    case True{} False{} False{} False{}:
      Nil{}

def shorts.places(t: Bool, m: Bool, b3: Bool, b0: Bool, +bs: Mm.Buffers, +rel: U32, h: Places(bs, rel)) -> St.There(Shorts(t, m, b3, b0, rel), bs):
  match t m b3 b0 h:
    case False{} _ _ _ _:
      Unit{}
    case True{} True{} _ _ Tuple{_, Tuple{_, Tuple{a, _}}}:
      (a, Unit{})
    case True{} False{} True{} _ Tuple{_, Tuple{_, Tuple{a, _}}}:
      (a, Unit{})
    case True{} False{} False{} True{} Tuple{_, Tuple{_, Tuple{_, a}}}:
      (a, Unit{})
    case True{} False{} False{} False{} _:
      Unit{}

# a word of the links is set to 1
def says(+c: Kn.At, +rel: U32, +i: U32, +f: Kn.Fine(c), er: Kn.Ev(c, G.V(G.Rel()), rel), hi: Kn.In(c, 0, U32.add(rel, i))) -> Kn.Does(G.Hold(G.K(i), G.K(1), Ma.End()), c, Kn.Written(c, 0, U32.add(rel, i), 1)):
  +z = Kn.Written(c, 0, U32.add(rel, i), 1)
  Kn.put(c, 0, Ma.Add(G.V(G.Rel()), G.K(i)), G.K(1), Ma.End(), U32.add(rel, i), 1, z, f, Kn.op(c, Sh.Bin.add{}, G.V(G.Rel()), G.K(i), rel, i, U32.add(rel, i), er, const(c, i), {==}), const(c, 1), hi, Kn.end(z))

def Short.two() -> Sh.Code:
  G.When(Ma.Eq(G.M(G.K(G.At.short())), G.K(0)), G.Hold(G.K(G.At.short()), G.K(1), Ma.End()))

def Short.one() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.M(G.K(G.At.short())), G.K(3)), G.Hold(G.K(G.At.full()), G.K(1), Ma.End()), Short.two(), Ma.End()}

def eqs(+c: Kn.At, +rel: U32, +sh: U32, +k: U32, er: Kn.Ev(c, G.V(G.Rel()), rel), h: Kn.Reads(c, 0, U32.add(rel, G.At.short()), sh)) -> Kn.Ev(c, Ma.Eq(G.M(G.K(G.At.short())), G.K(k)), Me.Bit(U32.is_eq(sh, k))):
  Kn.op(c, Sh.Bin.eq{}, G.M(G.K(G.At.short())), G.K(k), sh, k, Me.Bit(U32.is_eq(sh, k)), link(c, rel, G.At.short(), sh, er, h, const(c, G.At.short())), const(c, k), {==})

def bit.is(+a: Bool, +b: Bool, h: {a == b : Bool}) -> {U32.is_ne(Me.Bit(a), 0) == b : Bool}:
  Equal.trans(Bool, U32.is_ne(Me.Bit(a), 0), a, b, Kn.bit(a), h)

def short.two(b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +sh: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +h: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, U32.add(rel, G.At.short()), sh), +e0: {U32.is_eq(sh, 0) == b0 : Bool}) -> Kn.Does(Short.two(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(True{}, False{}, False{}, b0, rel), cs), bs}):
  match b0 pl:
    case True{} Tuple{_, Tuple{_, Tuple{_, +i}}}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(True{}, Ma.Eq(G.M(G.K(G.At.short())), G.K(0)), G.Hold(G.K(G.At.short()), G.K(1), Ma.End()), Ma.End(), c, Me.Bit(U32.is_eq(sh, 0)), Kn.Written(c, 0, U32.add(rel, G.At.short()), 1), f, eqs(c, rel, sh, 0, er, h), bit.is(U32.is_eq(sh, 0), True{}, e0), says(c, rel, G.At.short(), f, er, i))
    case False{} _:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(False{}, Ma.Eq(G.M(G.K(G.At.short())), G.K(0)), G.Hold(G.K(G.At.short()), G.K(1), Ma.End()), Ma.End(), c, Me.Bit(U32.is_eq(sh, 0)), c, f, eqs(c, rel, sh, 0, er, h), bit.is(U32.is_eq(sh, 0), False{}, e0), Kn.end(c))

def short.one(b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +sh: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +h: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, U32.add(rel, G.At.short()), sh), +e3: {U32.is_eq(sh, 3) == b3 : Bool}, +e0: {U32.is_eq(sh, 0) == b0 : Bool}) -> Kn.Does(Short.one(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(True{}, False{}, b3, b0, rel), cs), bs}):
  match b3:
    case True{}:
      (_, (_, (+i, _))) = pl
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(True{}, Ma.Eq(G.M(G.K(G.At.short())), G.K(3)), G.Hold(G.K(G.At.full()), G.K(1), Ma.End()), Short.two(), c, Me.Bit(U32.is_eq(sh, 3)), Kn.Written(c, 0, U32.add(rel, G.At.full()), 1), f, eqs(c, rel, sh, 3, er, h), bit.is(U32.is_eq(sh, 3), True{}, e3), says(c, rel, G.At.full(), f, er, i))
    case False{}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(False{}, Ma.Eq(G.M(G.K(G.At.short())), G.K(3)), G.Hold(G.K(G.At.full()), G.K(1), Ma.End()), Short.two(), c, Me.Bit(U32.is_eq(sh, 3)), Kn.At{n, us, vs, Kn.Over(Shorts(True{}, False{}, False{}, b0, rel), cs), bs}, f, eqs(c, rel, sh, 3, er, h), bit.is(U32.is_eq(sh, 3), False{}, e3),
        short.two(b0, n, us, vs, cs, bs, rel, sh, f, pl, er, h, e0))

def short(m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +sh: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +em: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Me()), me), +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +h: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, U32.add(rel, G.At.short()), sh), +e1: {U32.is_ne(me, 0) == m : Bool}, +e3: {U32.is_eq(sh, 3) == b3 : Bool}, +e0: {U32.is_eq(sh, 0) == b0 : Bool}) -> Kn.Does(G.Short(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(True{}, m, b3, b0, rel), cs), bs}):
  match m:
    case True{}:
      (_, (_, (+i, _))) = pl
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(True{}, G.V(G.Me()), G.Hold(G.K(G.At.full()), G.K(1), Ma.End()), Short.one(), c, me, Kn.Written(c, 0, U32.add(rel, G.At.full()), 1), f, em, e1, says(c, rel, G.At.full(), f, er, i))
    case False{}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.ask(False{}, G.V(G.Me()), G.Hold(G.K(G.At.full()), G.K(1), Ma.End()), Short.one(), c, me, Kn.At{n, us, vs, Kn.Over(Shorts(True{}, False{}, b3, b0, rel), cs), bs}, f, em, e1, short.one(b3, b0, n, us, vs, cs, bs, rel, sh, f, pl, er, h, e3, e0))

def shorts.pick(t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, h: Kn.Does(G.Short(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(True{}, m, b3, b0, rel), cs), bs})) ->
  Kn.Does(Bool.pick(Sh.Code, t, G.Short(), Ma.End()), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(t, m, b3, b0, rel), cs), bs}):
  match t:
    case True{}:
      h
    case False{}:
      Kn.end(Kn.At{n, us, vs, cs, bs})

def shorts(+t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +p: U32, +lm: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel),
  +hl: Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sized(cl, z), +h40: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 40, p), +h50: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 50, lm), +et: {Tight(lm, p, Bytes(me, z)) == t : Bool}, +e1: {U32.is_ne(me, 0) == m : Bool}, +e3: {U32.is_eq(sh, 3) == b3 : Bool},
  +e0: {U32.is_eq(sh, 0) == b0 : Bool}) -> Kn.Does(G.When(G.Cramped(G.Reg(40)), G.Short()), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Shorts(t, m, b3, b0, rel), cs), bs}):
  (+em, (+er, (_, (_, +h3)))) = hl
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +nb = Bytes(me, z)
  +hb = bytes(c, me, rel, cl, nd, sh, z, hl, hz)
  Kn.ask(t, G.Cramped(G.Reg(40)), G.Short(), Ma.End(), c, Me.Bit(Tight(lm, p, nb)), Kn.At{n, us, vs, Kn.Over(Shorts(t, m, b3, b0, rel), cs), bs}, f, tight(c, G.Reg(40), p, lm, nb, h50, reg(c, 40, p, h40), hb), bit.is(Tight(lm, p, nb), t, et),
    shorts.pick(t, m, b3, b0, n, us, vs, cs, bs, rel, short(m, b3, b0, n, us, vs, cs, bs, me, rel, sh, f, pl, em, er, h3, e1, e3, e0)))

# The registers after each step
# -----------------------------

def Now(+cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {St.Get(cs, bs, 0, i) == Some{x} : Maybe<&2, U32>}

# hp, the end of the room, the old space and its end, the pages in use and those that are there, and the nursery
def Regs(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32) -> Data:
  K.P2(K.P2(Now(cs, bs, 16, hp), K.P2(Now(cs, bs, 18, x), K.P2(Now(cs, bs, 24, tp), Now(cs, bs, 28, en)))), K.P2(K.P2(Now(cs, bs, 32, us), Now(cs, bs, 34, al)), K.P2(Now(cs, bs, 40, st), Now(cs, bs, 50, lm))))

def regs.hp(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) -> Now(cs, bs, 16, hp):
  ((a, _), _) = h
  a

def regs.top(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) -> Now(cs, bs, 24, tp):
  ((_, (_, (a, _))), _) = h
  a

def regs.start(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) -> Now(cs, bs, 40, st):
  (_, (_, (a, _))) = h
  a

def regs.lim(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) -> Now(cs, bs, 50, lm):
  (_, (_, (_, a))) = h
  a

def moves.regs(b: Bool, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, +e: {U32.is_eq(x, lm) == b : Bool}, h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) ->
  Regs(Kn.Over(Moves(b, hp, st, lm), cs), bs, Bool.pick(U32, b, hp, st), lm, Bool.pick(U32, b, tp, hp), en, us, al, st, lm):
  match b h:
    case True{} Tuple{Tuple{a, Tuple{b, c}}, d}:
      ((a, ((%No.eq.of(x, lm, e) : Now(cs, bs, 18, _); b), c)), d)
    case False{} Tuple{Tuple{a, Tuple{b, Tuple{c, d}}}, k}:
      (({==}, ({==}, ({==}, d))), k)

def froze.regs(+cs: St.Stores(), +bs: Mm.Buffers, +p: U32, +o: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Regs(cs, bs, p, lm, o, en, us, al, st, lm)) -> Regs(Kn.Over(Froze(p, o), cs), bs, p, lm, o, en, us, al, p, lm):
  ((a, (b, (_, d))), ((k, l), (_, m))) = h
  ((a, (b, ({==}, d))), ((k, l), ({==}, m)))

def nexts.regs(q: Bool, g: Bool, +cs: St.Stores(), +bs: Mm.Buffers, +p: U32, +o: U32, +en: U32, +us: U32, +al: U32, +lm: U32, +u: U32, h: Regs(cs, bs, p, lm, o, en, us, al, p, lm)) ->
  Regs(Kn.Over(Nexts(q, g, o, u), cs), bs, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), Bool.pick(U32, q, u, o), Bool.pick(U32, Bool.and(q, g), O.Left(Up(u), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(u), us), al, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm)):
  match q g h:
    case False{} _ h0:
      h0
    case True{} True{} Tuple{_, Tuple{Tuple{_, l}, _}}:
      (({==}, ({==}, ({==}, {==}))), (({==}, l), ({==}, {==})))
    case True{} False{} Tuple{Tuple{_, Tuple{_, Tuple{_, d}}}, Tuple{Tuple{k, l}, _}}:
      (({==}, ({==}, ({==}, d))), ((k, l), ({==}, {==})))

# the registers are none of the links
def Beyond(+rel: U32) -> Data:
  K.P2({U32.is_le(64, U32.add(rel, G.At.full())) == True{} : Bool}, {U32.is_le(64, U32.add(rel, G.At.short())) == True{} : Bool})

def under(+a: U32, +i: U32, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, h: {U32.is_le(64, a) == True{} : Bool}, l: {U32.is_le(64, i) == False{} : Bool}, r: Now(cs, bs, i, x)) -> Now(Con{St.Store{0, a, 1}, cs}, bs, i, x):
  %Equal.sym(Bool, U32.is_eq(a, i), False{}, Cc.far(a, i, h, l)) : {Bool.pick(Maybe<&2, U32>, _, Some{1}, St.Get(cs, bs, 0, i)) == Some{x} : Maybe<&2, U32>}
  r

def shorts.under(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, h: Beyond(rel), l: {U32.is_le(64, i) == False{} : Bool}, r: Now(cs, bs, i, x)) -> Now(Kn.Over(Shorts(t, m, b3, b0, rel), cs), bs, i, x):
  match t m b3 b0 h:
    case False{} _ _ _ _:
      r
    case True{} True{} _ _ Tuple{a, _}:
      under(U32.add(rel, G.At.full()), i, cs, bs, x, a, l, r)
    case True{} False{} True{} _ Tuple{a, _}:
      under(U32.add(rel, G.At.full()), i, cs, bs, x, a, l, r)
    case True{} False{} False{} True{} Tuple{_, a}:
      under(U32.add(rel, G.At.short()), i, cs, bs, x, a, l, r)
    case True{} False{} False{} False{} _:
      r

def shorts.regs(+t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, +f: Beyond(rel), h: Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) ->
  Regs(Kn.Over(Shorts(t, m, b3, b0, rel), cs), bs, hp, x, tp, en, us, al, st, lm):
  ((a, (b, (c, d))), ((k, l), (i, j))) = h
  ((shorts.under(t, m, b3, b0, rel, cs, bs, 16, hp, f, {==}, a), (shorts.under(t, m, b3, b0, rel, cs, bs, 18, x, f, {==}, b), (shorts.under(t, m, b3, b0, rel, cs, bs, 24, tp, f, {==}, c), shorts.under(t, m, b3, b0, rel, cs, bs, 28, en, f, {==}, d)))),
    ((shorts.under(t, m, b3, b0, rel, cs, bs, 32, us, f, {==}, k), shorts.under(t, m, b3, b0, rel, cs, bs, 34, al, f, {==}, l)), (shorts.under(t, m, b3, b0, rel, cs, bs, 40, st, f, {==}, i), shorts.under(t, m, b3, b0, rel, cs, bs, 50, lm, f, {==}, j))))

def moves.low(b: Bool, +hp: U32, +st: U32, +lm: U32) -> {Kn.Lows(Moves(b, hp, st, lm)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def nexts.low(q: Bool, g: Bool, +o: U32, +u: U32) -> {Kn.Lows(Nexts(q, g, o, u)) == True{} : Bool}:
  match q g:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

# a variable that Show does not set
def nexts.var(q: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +u: U32, +i: U32, +x: U32, +et: {U32.is_eq(G.T(), i) == False{} : Bool}, +e0: {U32.is_eq(G.U0(), i) == False{} : Bool}, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(i), x)) ->
  Kn.Ev(Kn.At{n, Nexts.vars(q, u, us), vs, cs, bs}, G.V(i), x):
  match q:
    case True{}:
      +g = U32.add(u, Cc.Slack8())
      %Equal.sym(Bool, U32.is_eq(G.T(), i), False{}, et) : {Bool.pick(Maybe<&2, U32>, _, Some{g}, Bool.pick(Maybe<&2, U32>, _, Some{u}, Bool.pick(Maybe<&2, U32>, U32.is_eq(G.U0(), i), Some{u}, Le.Look(us, vs, i)))) == Some{x} : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_eq(G.U0(), i), False{}, e0) : {Bool.pick(Maybe<&2, U32>, _, Some{u}, Le.Look(us, vs, i)) == Some{x} : Maybe<&2, U32>}
      h
    case False{}:
      h

def nexts.ok(q: Bool, +u: U32, +us: Le.Sets(), h: Le.Yes(Le.Sets.ok(us))) -> Le.Yes(Le.Sets.ok(Nexts.vars(q, u, us))):
  match q:
    case True{}:
      h
    case False{}:
      h

# Show
# ----

# the two places of the lane before Show: P where its free nursery starts, and Q where its old space ends
def Free(b: Bool, +hp: U32, +st: U32) -> U32:
  Bool.pick(U32, b, hp, st)

# all that Show writes. b: whether the lane is in its nursery; q: whether it takes another one; g: whether its memory gets longer for that; t, m, b3, b0: as Shorts
def Shown(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores()) -> St.Stores():
  +p = Free(b, hp, st)
  +o = Free(b, tp, hp)
  Kn.Over(Shorts(t, m, b3, b0, rel), Kn.Over(Nexts(q, g, o, U32.add(o, nb)), Kn.Over(Froze(p, o), Kn.Over(Moves(b, hp, st, lm), cs))))

def Shown.vars(+b: Bool, +q: Bool, +hp: U32, +tp: U32, +nb: U32, +us: Le.Sets()) -> Le.Sets():
  +o = Free(b, tp, hp)
  Nexts.vars(q, U32.add(o, nb), Cc.Frozen.vars(o, us))

# the answers to the questions of Show
def Answers(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +me: U32, +nd: U32, +sh: U32, +hp: U32, +x: U32, +tp: U32, +en: U32, +al: U32, +st: U32, +lm: U32, +nb: U32) -> Data:
  +p = Free(b, hp, st)
  +o = Free(b, tp, hp)
  +u = U32.add(o, nb)
  K.P2(K.P2({U32.is_eq(x, lm) == b : Bool}, K.P2({Takes(me, p, lm, o, en, nd, al, nb) == q : Bool}, {U32.is_lt(en, u) == g : Bool})),
    K.P2({Tight(Bool.pick(U32, q, U32.sub(u, 512), lm), Bool.pick(U32, q, o, p), nb) == t : Bool}, K.P2({U32.is_ne(me, 0) == m : Bool}, K.P2({U32.is_eq(sh, 3) == b3 : Bool}, {U32.is_eq(sh, 0) == b0 : Bool}))))

def Settle.code() -> Sh.Code:
  G.Seq(G.Nursery.next(), G.When(G.Cramped(G.Reg(40)), G.Short()))

def Froze.code() -> Sh.Code:
  Ma.Put(0, G.K(40), G.Reg(16), G.Seq(G.Freeze(G.Reg(24)), Settle.code()))

def show.is() -> {G.Show() == G.Seq(Moves.code(), Froze.code()) : Sh.Code}:
  {==}

# the last part: another nursery, and the lane says that its memory is short
def settle(+q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +p: U32, +lm: U32, +o: U32, +en: U32, +ud: U32, +al: U32,
  +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +fa: Far(rel), +hl: Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sized(cl, z), +hr: Regs(cs, bs, p, lm, o, en, ud, al, p, lm),
  +eq: {Takes(me, p, lm, o, en, nd, al, Bytes(me, z)) == q : Bool}, +eg: {U32.is_lt(en, U32.add(o, Bytes(me, z))) == g : Bool}, +et: {Tight(Bool.pick(U32, q, U32.sub(U32.add(o, Bytes(me, z)), 512), lm), Bool.pick(U32, q, o, p), Bytes(me, z)) == t : Bool},
  +e1: {U32.is_ne(me, 0) == m : Bool}, +e3: {U32.is_eq(sh, 3) == b3 : Bool}, +e0: {U32.is_eq(sh, 0) == b0 : Bool}) ->
  Kn.Does(Settle.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Nexts.vars(q, U32.add(o, Bytes(me, z)), us), vs, Kn.Over(Shorts(t, m, b3, b0, rel), Kn.Over(Nexts(q, g, o, U32.add(o, Bytes(me, z))), cs)), bs}):
  (+r, (+ok, +th)) = f
  (+em, (+er, _)) = hl
  ((_, (_, (+h24, +h28))), ((_, +h34), (+h40, +h50))) = hr
  +u = U32.add(o, Bytes(me, z))
  +cs1 = Kn.Over(Nexts(q, g, o, u), cs)
  +us1 = Nexts.vars(q, u, us)
  +hq = nexts.regs(q, g, cs, bs, p, o, en, ud, al, lm, u, hr)
  Kn.seq(G.Nursery.next(), G.When(G.Cramped(G.Reg(40)), G.Short()), n, vs, bs, us, cs, us1, cs1, Kn.At{n, us1, vs, Kn.Over(Shorts(t, m, b3, b0, rel), cs1), bs},
    nexts(q, g, n, us, vs, cs, bs, me, rel, cl, nd, sh, z, p, lm, o, en, al, f, pl, hl, hz, h24, h28, h34, h40, h50, eq, eg),
    shorts(t, m, b3, b0, n, us1, vs, cs1, bs, me, rel, cl, nd, sh, z, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), (r, (nexts.ok(q, u, us, ok), there.over(Nexts(q, g, o, u), cs, bs, nexts.places(q, g, bs, rel, o, u, pl), th))), pl,
      links.over(n, us, us1, vs, Nexts(q, g, o, u), cs, bs, me, rel, cl, nd, sh, fa, nexts.low(q, g, o, u), nexts.var(q, n, us, vs, cs, bs, u, G.Me(), me, {==}, {==}, em), nexts.var(q, n, us, vs, cs, bs, u, G.Rel(), rel, {==}, {==}, er), hl),
      hz, regs.start(cs1, bs, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), Bool.pick(U32, q, u, o), Bool.pick(U32, Bool.and(q, g), O.Left(Up(u), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(u), ud), al, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), hq), regs.lim(cs1, bs, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), Bool.pick(U32, q, u, o), Bool.pick(U32, Bool.and(q, g), O.Left(Up(u), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(u), ud), al, Bool.pick(U32, q, o, p), Bool.pick(U32, q, U32.sub(u, 512), lm), hq), et, e1, e3, e0))

# LAW: Show runs, and writes just these words
def show(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +hp: U32, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32,
  +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Places(bs, rel), +fa: Far(rel), +hl: Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sized(cl, z), +hr: Regs(cs, bs, hp, x, tp, en, ud, al, st, lm), an: Answers(b, q, g, t, m, b3, b0, me, nd, sh, hp, x, tp, en, al, st, lm, Bytes(me, z))) ->
  Kn.Does(G.Show(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Shown.vars(b, q, hp, tp, Bytes(me, z), us), vs, Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, Bytes(me, z), cs), bs}):
  (+r, (+ok, +th)) = f
  ((_, _), ((_, (_, (+i40, _))), _)) = pl
  (+em, (+er, _)) = hl
  ((+h16, (+h18, _)), (_, (+h40, +h50))) = hr
  ((+eb, (+eq, +eg)), (+et, (+e1, (+e3, +e0)))) = an
  +p = Free(b, hp, st)
  +o = Free(b, tp, hp)
  +cs1 = Kn.Over(Moves(b, hp, st, lm), cs)
  +c1 = {Kn.At{n, us, vs, cs1, bs} : Kn.At}
  +f1 = {(r, (ok, there.over(Moves(b, hp, st, lm), cs, bs, moves.places(b, bs, rel, hp, st, lm, pl), th))) : Kn.Fine(Kn.At{n, us, vs, cs1, bs})}
  +r1 = moves.regs(b, cs, bs, hp, x, tp, en, ud, al, st, lm, eb, hr)
  +cs2 = {Con{St.Store{0, 40, p}, cs1} : St.Stores()}
  +f2 = Kn.fine.put(c1, 0, 40, p, f1, i40)
  +cs3 = Frozen(o, cs2)
  +us3 = Cc.Frozen.vars(o, us)
  +zz = {Kn.At{n, Shown.vars(b, q, hp, tp, Bytes(me, z), us), vs, Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, Bytes(me, z), cs), bs} : Kn.At}
  +l1 = links.over(n, us, us, vs, Moves(b, hp, st, lm), cs, bs, me, rel, cl, nd, sh, fa, moves.low(b, hp, st, lm), em, er, hl)
  Kn.seq(Moves.code(), Froze.code(), n, vs, bs, us, cs, us, cs1, zz, moves(b, n, us, vs, cs, bs, rel, hp, x, st, lm, f, pl, h16, h18, h40, h50, eb),
    Kn.put(c1, 0, G.K(40), G.Reg(16), G.Seq(G.Freeze(G.Reg(24)), Settle.code()), 40, p, zz, f1, {==}, reg(c1, 16, p, regs.hp(cs1, bs, p, lm, o, en, ud, al, st, lm, r1)), i40,
      Kn.seq(G.Freeze(G.Reg(24)), Settle.code(), n, vs, bs, us, cs2, us3, cs3, zz, freeze(n, us, vs, cs2, bs, G.Reg(24), o, f2, frozen.places(bs, rel, o, pl), reg(Kn.At{n, us, vs, cs2, bs}, 24, o, regs.top(cs1, bs, p, lm, o, en, ud, al, st, lm, r1))),
        settle(q, g, t, m, b3, b0, n, us3, vs, cs3, bs, me, rel, cl, nd, sh, z, p, lm, o, en, ud, al, (r, (ok, there.over(Froze(p, o), cs1, bs, froze.places(bs, rel, p, o, pl), there.over(Moves(b, hp, st, lm), cs, bs, moves.places(b, bs, rel, hp, st, lm, pl), th)))), pl, fa,
          links.over(n, us, us3, vs, Froze(p, o), cs1, bs, me, rel, cl, nd, sh, fa, {==}, em, er, l1), hz, froze.regs(cs1, bs, p, o, en, ud, al, st, lm, r1), eq, eg, et, e1, e3, e0))))

# LAW: the registers after it
def show.regs(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32, +nb: U32, +o: U32, +u: U32, +eo: {Free(b, tp, hp) == o : U32}, +eu: {U32.add(o, nb) == u : U32},
  +e: {U32.is_eq(x, lm) == b : Bool}, +f: Beyond(rel), h: Regs(cs, bs, hp, x, tp, en, ud, al, st, lm)) ->
  Regs(Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, Bool.pick(U32, q, o, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(u, 512), lm), Bool.pick(U32, q, u, o), Bool.pick(U32, Bool.and(q, g), O.Left(Up(u), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(u), ud), al,
    Bool.pick(U32, q, o, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(u, 512), lm)):
  %eu : Regs(Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, Bool.pick(U32, q, o, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(_, 512), lm), Bool.pick(U32, q, _, o), Bool.pick(U32, Bool.and(q, g), O.Left(Up(_), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(_), ud), al,
    Bool.pick(U32, q, o, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(_, 512), lm))
  %eo : Regs(Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, Bool.pick(U32, q, _, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(U32.add(_, nb), 512), lm), Bool.pick(U32, q, U32.add(_, nb), _), Bool.pick(U32, Bool.and(q, g), O.Left(Up(U32.add(_, nb)), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(U32.add(_, nb)), ud), al,
    Bool.pick(U32, q, _, Free(b, hp, st)), Bool.pick(U32, q, U32.sub(U32.add(_, nb), 512), lm))
  +o1 = Free(b, tp, hp)
  +p = Free(b, hp, st)
  +u1 = U32.add(o1, nb)
  +cs1 = Kn.Over(Moves(b, hp, st, lm), cs)
  +cs3 = Kn.Over(Froze(p, o1), cs1)
  shorts.regs(t, m, b3, b0, rel, Kn.Over(Nexts(q, g, o1, u1), cs3), bs, Bool.pick(U32, q, o1, p), Bool.pick(U32, q, U32.sub(u1, 512), lm), Bool.pick(U32, q, u1, o1), Bool.pick(U32, Bool.and(q, g), O.Left(Up(u1), 16n), en), Bool.pick(U32, Bool.and(q, g), Up(u1), ud), al, Bool.pick(U32, q, o1, p), Bool.pick(U32, q, U32.sub(u1, 512), lm), f,
    nexts.regs(q, g, cs3, bs, p, o1, en, ud, al, lm, u1, froze.regs(cs1, bs, p, o1, en, ud, al, st, lm, moves.regs(b, cs, bs, hp, x, tp, en, ud, al, st, lm, e, h))))
