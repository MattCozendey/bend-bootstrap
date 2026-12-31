# lanes: what the code of Clean does
# ==================================
#
# Clean of ../../Machine/group.bend on a slice: from any hp, lim, from, to, top and full it comes to the registers of lanes_show.bend, Space.empty. rel: where the words
# behind the machine start in the slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw

def Read(+bs: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}

# Far places
# ----------

def far.if(b: Bool, +x: U32, +i: U32, h: {U32.is_le(64, x) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}, e: {U32.is_eq(x, i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, U32.is_le(64, i), False{}, Equal.sym(Bool, U32.is_le(64, i), True{}, (%No.eq.of(x, i, e) : {U32.is_le(64, _) == True{} : Bool}; h)), low)
    case False{}:
      {==}

# a word from 64 on is none of those before
def far(+x: U32, +i: U32, h: {U32.is_le(64, x) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}) -> {U32.is_eq(x, i) == False{} : Bool}:
  far.if(U32.is_eq(x, i), x, i, h, low, {==})

# Freeze
# ------

def Slack8() -> U32:
  U32.shln(G.Slack(), 3n)

# what is written, with the old space at o
def Frozen(+o: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 26, U32.add(o, Slack8())}, Con{St.Store{0, 22, U32.add(o, Slack8())}, Con{St.Store{0, 24, o}, Con{St.Store{0, 20, o}, Con{St.Store{0, 56, o}, Con{St.Store{0, 42, o}, cs}}}}}}

def Frozen.vars(+o: U32, us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.T(), U32.add(o, Slack8())}, Con{Le.Known{G.T(), o}, us}}

def Freeze.rest() -> Sh.Code:
  Ma.Put(0, Ma.K(G.Reg.old()), Ma.V(G.T()), Ma.Put(0, Ma.K(G.Reg.slide()), Ma.V(G.T()), Ma.Put(0, Ma.K(20), Ma.V(G.T()), Ma.Put(0, Ma.K(24), Ma.V(G.T()), Ma.Let(G.T(), Ma.Add(Ma.V(G.T()), Ma.K(Slack8())), Ma.Put(0, Ma.K(22), Ma.V(G.T()), Ma.Put(0, Ma.K(26), Ma.V(G.T()), Ma.End())))))))

# LAW: the old space starts and ends at o, where the word e says
def freeze(+e: Sh.Exp, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +r: Le.Room(vs), +g: Le.Yes(Le.Sets.ok(us)), +t: St.There(Frozen(o, cs), bs), h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{o} : Maybe<&2, U32>}) ->
  {Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}} : Maybe<&2, Me.St>}:
  (_, (_, (_, (_, (_, (_, +t0)))))) = t
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)), Me.Code.run(Freeze.rest(), n, 0, 0, Le.Puts(Con{Le.Known{G.T(), o}, us}, vs), St.After(cs, bs)),
    Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}},
    Ro.set(G.T(), e, Freeze.rest(), n, us, vs, cs, bs, o, r, g, t0, h),
    Ro.row(Freeze.rest(), n, Con{Le.Known{G.T(), o}, us}, vs, cs, bs, Ro.Env{Frozen.vars(o, us), Frozen(o, cs)}, r, g, {==}, t, {==}))

# Clean
# -----

def Begun(+p: U32, +l: U32, +rel: U32) -> St.Stores():
  [St.Store{0, U32.add(rel, G.At.copy()), 0}, St.Store{0, U32.add(rel, G.At.follow()), 0}, St.Store{0, 18, l}, St.Store{0, 16, p}]

def Cleaned(+p: U32, +l: U32, +o: U32, +rel: U32) -> St.Stores():
  Frozen(o, Begun(p, l, rel))

def begun.not(+p: U32, +l: U32, +rel: U32, +i: U32, a: {U32.is_eq(U32.add(rel, G.At.copy()), i) == False{} : Bool}, b: {U32.is_eq(U32.add(rel, G.At.follow()), i) == False{} : Bool}, c: {St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i) == True{} : Bool}) ->
  {St.Not(Begun(p, l, rel), 0, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.copy()), i), False{}, a) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(U32.add(rel, G.At.follow()), i)), St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.follow()), i), False{}, b) : {Bool.and(Bool.not(_), St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i)) == True{} : Bool}
  c

def Known(+rel: U32) -> Le.Sets():
  [Le.Known{G.Rel(), rel}]

# LAW: the nursery starts at p and ends at l, the old space starts at o, and nothing of a cell is still to copy
def clean(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +rel: U32, +p: U32, +l: U32, +o: U32, +r: Le.Room(vs), +t: St.There(Cleaned(p, l, o, rel), bs),
  hp: Read(bs, G.Reg.start(), p), hl: Read(bs, G.Reg.lim(), l), ho: Read(bs, G.Reg.old(), o), +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}) ->
  {Me.Code.run(G.Clean(), n, 0, 0, Le.Puts(Known(rel), vs), bs) == Some{Me.St{Le.Puts(Frozen.vars(o, Known(rel)), vs), St.After(Cleaned(p, l, o, rel), bs)}} : Maybe<&2, Me.St>}:
  (_, (_, (_, (_, (_, (_, (+i4, (+i3, (+i2, (+i1, _)))))))))) = t
  +us = Known(rel)
  +vz = Le.Puts(us, vs)
  +e = G.Reg(G.Reg.old())
  +d4 = G.Freeze(e)
  +d3 = G.Hold(G.K(G.At.copy()), G.K(0), d4)
  +d2 = G.Hold(G.K(G.At.follow()), G.K(0), d3)
  +d1 = Ma.Put(0, G.K(18), G.Reg(G.Reg.lim()), d2)
  +c1 = {[St.Store{0, 16, p}] : St.Stores()}
  +c2 = {[St.Store{0, 18, l}, St.Store{0, 16, p}] : St.Stores()}
  +c3 = {[St.Store{0, U32.add(rel, G.At.follow()), 0}, St.Store{0, 18, l}, St.Store{0, 16, p}] : St.Stores()}
  +c4 = Begun(p, l, rel)
  +end = {Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Cleaned(p, l, o, rel), bs)}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Clean(), n, 0, 0, vz, bs), Me.Code.run(d1, n, 0, 0, vz, St.After(c1, bs)), end,
    Ro.put(0, G.K(16), G.Reg(G.Reg.start()), d1, n, us, vs, Nil{}, bs, 16, p, r, {==}, Unit{}, {==}, hp, i1),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d1, n, 0, 0, vz, St.After(c1, bs)), Me.Code.run(d2, n, 0, 0, vz, St.After(c2, bs)), end,
      Ro.put(0, G.K(18), G.Reg(G.Reg.lim()), d2, n, us, vs, c1, bs, 18, l, r, {==}, (i1, Unit{}), {==}, hl, i2),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d2, n, 0, 0, vz, St.After(c2, bs)), Me.Code.run(d3, n, 0, 0, vz, St.After(c3, bs)), end,
        Ro.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.follow())), G.K(0), d3, n, us, vs, c2, bs, U32.add(rel, G.At.follow()), 0, r, {==}, (i2, (i1, Unit{})), {==}, {==}, i3),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d3, n, 0, 0, vz, St.After(c3, bs)), Me.Code.run(d4, n, 0, 0, vz, St.After(c4, bs)), end,
          Ro.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.copy())), G.K(0), d4, n, us, vs, c3, bs, U32.add(rel, G.At.copy()), 0, r, {==}, (i3, (i2, (i1, Unit{}))), {==}, {==}, i4),
          freeze(e, n, us, vs, c4, bs, o, r, {==}, t,
            Equal.trans(Maybe<&2, U32>, St.Get(c4, bs, 0, G.Reg.old()), Me.Read(bs, 0, G.Reg.old()), Some{o},
              St.get.not(c4, bs, 0, G.Reg.old(), begun.not(p, l, rel, G.Reg.old(), far(U32.add(rel, G.At.copy()), G.Reg.old(), c, {==}), far(U32.add(rel, G.At.follow()), G.Reg.old(), f, {==}), {==})), ho))))))

# The registers after it
# ----------------------

# a is the number of a word of the memory: its address in bytes has 32 bits
def Low(+a: Nat) -> Data:
  K.P2({N.fits(Nms.n32(), a) == True{} : Bool}, {U32.shrn(U32.from_nat(a), Nms.n29()) == 0 : U32})

# the word i of 64 bits of control has the address a
def Adr(+bs: Mm.Buffers, +i: Nat, +a: Nat) -> Data:
  W.Holds(bs, 0, Ls.At(i), Cd.Low8(a), 0)

def adr.has(n: Lr.Nums, +a: Nat, +bs: Mm.Buffers, +i: Nat, l: Low(a), h: Adr(bs, i, a)) -> Ls.Has(n, Nt.Wd.adr{a}, bs, 0, i):
  match n l:
    case Lr.Nums{+ps, +ls, +ms} Tuple{f, z}:
      (Cd.Low8(a), (0, ((Bo.adr.ok(Lr.Nums{ps, ls, ms}, a, f), ({==}, Equal.sym(U32, U32.shrn(U32.from_nat(a), Nms.n29()), 0, z))), h)))

def skip(+p: U32, +l: U32, +rel: U32, +bs: Mm.Buffers, +i: U32, +x: U32, +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}, +low: {U32.is_le(64, i) == False{} : Bool},
  h: {St.Get([St.Store{0, 18, l}, St.Store{0, 16, p}], bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Begun(p, l, rel), bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  +y = St.Get([St.Store{0, 18, l}, St.Store{0, 16, p}], bs, 0, i)
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.copy()), i), False{}, far(U32.add(rel, G.At.copy()), i, c, low)) : {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, U32.is_eq(U32.add(rel, G.At.follow()), i), Some{0}, y)) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.follow()), i), False{}, far(U32.add(rel, G.At.follow()), i, f, low)) : {Bool.pick(Maybe<&2, U32>, _, Some{0}, y) == Some{x} : Maybe<&2, U32>}
  h

def frozen.not(+o: U32, +cs: St.Stores(), +i: U32, a: {St.Not(Frozen(o, Nil{}), 0, i) == True{} : Bool}, b: {St.Not(cs, 0, i) == True{} : Bool}) -> {St.Not(Frozen(o, cs), 0, i) == True{} : Bool}:
  %Equal.sym(Bool, St.Not(cs, 0, i), True{}, b) : {Bool.and(Bool.not(U32.is_eq(26, i)), Bool.and(Bool.not(U32.is_eq(22, i)), Bool.and(Bool.not(U32.is_eq(24, i)), Bool.and(Bool.not(U32.is_eq(20, i)), Bool.and(Bool.not(U32.is_eq(56, i)), Bool.and(Bool.not(U32.is_eq(42, i)), _)))))) == True{} : Bool}
  a

# what the lane has before it begins: where its places are, and that the high halves of its registers are those of addresses. Nothing else is known of hp, lim, from, to, top and full
def Idle(+n: Lr.Nums, +bs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd) -> Data:
  K.P2(K.P2(Adr(bs, 20n, start), K.P2(Adr(bs, 25n, lim), K.P2(Adr(bs, 27n, base), K.P2(Adr(bs, 21n, old), Adr(bs, 14n, end))))), K.P2(Ls.Has(n, next, bs, 0, 15n), K.P2(Ls.Has(n, Nt.Wd.num{0n}, bs, 0, 22n),
    K.P2(Read(bs, 17, 0), K.P2(Read(bs, 19, 0), K.P2(Read(bs, 21, 0), K.P2(Read(bs, 23, 0), K.P2(Read(bs, 25, 0), Read(bs, 27, 0)))))))))

def Lows(+k: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat) -> Data:
  K.P2(Low(start), K.P2(Low(lim), K.P2(Low(base), K.P2(Low(old), K.P2(Low(end), Low(Nat.add(k, old)))))))

# a register that Clean does not write
def has.kept(+n: Lr.Nums, +w: Nt.Wd, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, lo: {Me.Read(ds, 0, Ls.At(i)) == Me.Read(bs, 0, Ls.At(i)) : Maybe<&2, U32>}, hi: {Me.Read(ds, 0, U32.add(Ls.At(i), 1)) == Me.Read(bs, 0, U32.add(Ls.At(i), 1)) : Maybe<&2, U32>},
  h: Ls.Has(n, w, bs, 0, i)) -> Ls.Has(n, w, ds, 0, i):
  (+l, (+u, (r, (a, b)))) = h
  (l, (u, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Ls.At(i)), Me.Read(bs, 0, Ls.At(i)), Some{l}, lo, a), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, U32.add(Ls.At(i), 1)), Me.Read(bs, 0, U32.add(Ls.At(i), 1)), Some{u}, hi, b)))))

def cleaned.not(+p: U32, +l: U32, +o: U32, +rel: U32, +i: U32, +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}, +low: {U32.is_le(64, i) == False{} : Bool},
  a: {St.Not(Frozen(o, Nil{}), 0, i) == True{} : Bool}, b: {St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i) == True{} : Bool}) -> {St.Not(Cleaned(p, l, o, rel), 0, i) == True{} : Bool}:
  frozen.not(o, Begun(p, l, rel), i, a, begun.not(p, l, rel, i, far(U32.add(rel, G.At.copy()), i, c, low), far(U32.add(rel, G.At.follow()), i, f, low), b))

def now(+cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, t: St.There(cs, bs), h: {St.Get(cs, bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, bs), 0, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, i), St.Get(cs, bs, 0, i), Some{x}, St.get(cs, bs, 0, i, t), h)

# where the old space may grow to
def low.sum(+k: Nat, +old: Nat, ek: {Cd.Low8(k) == Slack8() : U32}) -> {Some{U32.add(Cd.Low8(old), Slack8())} == Some{Cd.Low8(Nat.add(k, old))} : Maybe<&2, U32>}:
  %ek : {Some{U32.add(Cd.Low8(old), _)} == Some{Cd.Low8(Nat.add(k, old))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Cd.Low8(old), Cd.Low8(k)), Cd.Low8(Nat.add(k, old)), Ce.low8.add(old, k))

# LAW: after Clean the registers of the lane are those of the memory with no cell
def clean.space(+n: Lr.Nums, +bs: Mm.Buffers, +rel: U32, +k: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +t: St.There(Cleaned(Cd.Low8(start), Cd.Low8(lim), Cd.Low8(old), rel), bs),
  +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}, +ek: {Cd.Low8(k) == Slack8() : U32}, ls: Lows(k, start, lim, base, old, end), id: Idle(n, bs, start, lim, base, old, end, next)) ->
  S.Space.at(n, St.After(Cleaned(Cd.Low8(start), Cd.Low8(lim), Cd.Low8(old), rel), bs), Shw.Space.empty(k, start, lim, base, old, end, next)):
  (+l1, (+l2, (+l3, (+l4, (+l5, +l6))))) = ls
  (((+a1, +a2), ((+m1, +m2), ((+b1, +b2), ((+o1, +o2), (+e1, +e2))))), (nx, (ze, (+h17, (+h19, (+h21, (+h23, (+h25, +h27)))))))) = id
  +p = Cd.Low8(start)
  +l = Cd.Low8(lim)
  +q = Cd.Low8(old)
  +cs = Cleaned(p, l, q, rel)
  +ds = St.After(cs, bs)
  +sl = Cd.Low8(Nat.add(k, old))
  +su = low.sum(k, old, ek)
  ((adr.has(n, start, ds, 8n, l1, (now(cs, bs, 16, p, t, skip(p, l, rel, bs, 16, p, c, f, {==}, {==})), now(cs, bs, 17, 0, t, skip(p, l, rel, bs, 17, 0, c, f, {==}, h17)))),
    (adr.has(n, lim, ds, 9n, l2, (now(cs, bs, 18, l, t, skip(p, l, rel, bs, 18, l, c, f, {==}, {==})), now(cs, bs, 19, 0, t, skip(p, l, rel, bs, 19, 0, c, f, {==}, h19)))),
    (adr.has(n, old, ds, 10n, l4, (now(cs, bs, 20, q, t, {==}), now(cs, bs, 21, 0, t, skip(p, l, rel, bs, 21, 0, c, f, {==}, h21)))),
    (adr.has(n, Nat.add(k, old), ds, 11n, l6, (now(cs, bs, 22, sl, t, su), now(cs, bs, 23, 0, t, skip(p, l, rel, bs, 23, 0, c, f, {==}, h23)))),
    (adr.has(n, old, ds, 12n, l4, (now(cs, bs, 24, q, t, {==}), now(cs, bs, 25, 0, t, skip(p, l, rel, bs, 25, 0, c, f, {==}, h25)))),
    (adr.has(n, Nat.add(k, old), ds, 13n, l6, (now(cs, bs, 26, sl, t, su), now(cs, bs, 27, 0, t, skip(p, l, rel, bs, 27, 0, c, f, {==}, h27)))),
    (adr.has(n, end, ds, 14n, l5, (now(cs, bs, 28, Cd.Low8(end), t, skip(p, l, rel, bs, 28, Cd.Low8(end), c, f, {==}, e1)), now(cs, bs, 29, 0, t, skip(p, l, rel, bs, 29, 0, c, f, {==}, e2)))),
    (has.kept(n, next, bs, ds, 15n, St.kept(cs, bs, 0, 30, t, cleaned.not(p, l, q, rel, 30, c, f, {==}, {==}, {==})), St.kept(cs, bs, 0, 31, t, cleaned.not(p, l, q, rel, 31, c, f, {==}, {==}, {==})), nx),
    Unit{})))))))),
    (adr.has(n, start, ds, 20n, l1, (now(cs, bs, 40, p, t, skip(p, l, rel, bs, 40, p, c, f, {==}, a1)), now(cs, bs, 41, 0, t, skip(p, l, rel, bs, 41, 0, c, f, {==}, a2)))),
    (adr.has(n, old, ds, 21n, l4, (now(cs, bs, 42, q, t, {==}), now(cs, bs, 43, 0, t, skip(p, l, rel, bs, 43, 0, c, f, {==}, o2)))),
    (has.kept(n, Nt.Wd.num{0n}, bs, ds, 22n, St.kept(cs, bs, 0, 44, t, cleaned.not(p, l, q, rel, 44, c, f, {==}, {==}, {==})), St.kept(cs, bs, 0, 45, t, cleaned.not(p, l, q, rel, 45, c, f, {==}, {==}, {==})), ze),
    (adr.has(n, lim, ds, 25n, l2, (now(cs, bs, 50, l, t, skip(p, l, rel, bs, 50, l, c, f, {==}, m1)), now(cs, bs, 51, 0, t, skip(p, l, rel, bs, 51, 0, c, f, {==}, m2)))),
    adr.has(n, base, ds, 27n, l3, (now(cs, bs, 54, Cd.Low8(base), t, skip(p, l, rel, bs, 54, Cd.Low8(base), c, f, {==}, b1)), now(cs, bs, 55, 0, t, skip(p, l, rel, bs, 55, 0, c, f, {==}, b2)))))))))
