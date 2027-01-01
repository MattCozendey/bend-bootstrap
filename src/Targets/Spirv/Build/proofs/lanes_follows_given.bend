# What the host gives on a way, as data
# =====================================
#
# For ./lanes_follows_law.bend. Gave of ./lanes_hops_more.bend is a function, and a proof may use it one time only. But what it says of one step can be decided. So LEMMA given goes along n steps and takes each fact from the buffers, and it needs Gave only at the first step where the fact does not hold: there is none. Given is then data.
#
# LEMMA front: n steps give what k <= n steps give. LEMMA back: behind k of them that are steps of the model and ask for nothing else, the rest is there too.

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nn
import ../../Link/proofs/boot_line.bend as Bl
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/turns.bend as Tu
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_follow.bend as F
import ./lanes_hops_more.bend as Hm
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

# The words of one step
# ---------------------

# the dispatch ends with the status st
def Over(c: Md.Cfg, +st: U32) -> Bool:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      F.Is.over(Me.At(U32, us, Ma.Run(), 0)) && Mo.Is(Me.Read(m, 0, 0), st)
    case _:
      False{}

# the pages of a buffer of so many words
def Count(s: Mu()) -> Nat:
  match s:
    case Some{+n}:
      U32.to_nat(U32.div(n, 16384))
    case None{}:
      0n

# y pages are asked for, p are there before and q behind
def Enough(+room: U32, +y: Nat, +p: Nat, +q: Nat) -> Bool:
  Nat.is_lt(U32.to_nat(room), Nat.add(q, y)) || Nat.is_le(Nat.add(p, y), q)

def Serves(+room: U32, a: Mu(), y: Mu(), +m: Mm.Buffers, +m1: Mm.Buffers) -> Bool:
  match a y:
    case Some{+b} Some{+z}:
      Enough(room, U32.to_nat(z), Count(W.Size(m, b)), Count(W.Size(m1, b)))
    case _ _:
      False{}

def One(+room: U32, c: Md.Cfg, c1: Md.Cfg) -> Bool:
  match c c1:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{_, +m1, _, _}:
      Bool.not(Over(Md.Cfg.on{us, m, b, r}, 4)) || Serves(room, Me.Read(m, 0, 3), Me.Read(m, 0, 4), m, m1)
    case _ _:
      True{}

# The steps
# ---------

# x goes by the rule q, and c with the model. The first step that is bad, or that asks for a request (3), ends it
def Along(n: Nat, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+m:
      (Tu.is_bad(Qr.Step(q, x, most)) || Over(c, 3)) || (One(room, c, Mk.Step(c, most)) && Along(m, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)))

def Given(+n: Nat, +nr: Ck.Rule, +room: U32, +most: U32, +c: Md.Cfg) -> Data:
  {Along(n, Iq.Hop(nr), room, most, c, c) == True{} : Bool}

# none of the k steps from c ends with a request
def Quiet(k: Nat, +c: Md.Cfg, +most: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.not(Over(c, 3)) && Quiet(p, Mk.Step(c, most), most)

# From Gave
# ---------

def is.at(x: Mu(), +st: U32, h: {Mo.Is(x, st) == True{} : Bool}) -> {x == Some{st} : Mu()}:
  match x:
    case Some{+y}:
      Equal.cong(U32, Mu(), z => Some{z}, y, st, Nn.eq.of(y, st, h))
    case None{}:
      K.ff({None{} == Some{st} : Mu()}, h)

def over.of(c: Md.Cfg, +st: U32, h: {Over(c, st) == True{} : Bool}) -> F.Over(c, st):
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      +a = F.Is.over(Me.At(U32, us, Ma.Run(), 0))
      +b = Mo.Is(Me.Read(m, 0, 0), st)
      +e = {h : {(a && b) == True{} : Bool}}
      (K.and.l(a, b, e), is.at(Me.Read(m, 0, 0), st, K.and.r(a, b, e)))
    case Md.Cfg.end{+o}:
      K.ff(F.Over(Md.Cfg.end{o}, st), h)
    case Md.Cfg.bad{}:
      K.ff(F.Over(Md.Cfg.bad{}, st), h)

def over.to(c: Md.Cfg, +st: U32, h: F.Over(c, st)) -> {Over(c, st) == True{} : Bool}:
  match c h:
    case Md.Cfg.on{+us, +m, _, _} Tuple{+a, +b}:
      K.and.i(F.Is.over(Me.At(U32, us, Ma.Run(), 0)), Mo.Is(Me.Read(m, 0, 0), st), a, (%Equal.sym(Mu(), Me.Read(m, 0, 0), Some{st}, b) : {Mo.Is(_, st) == True{} : Bool}; Nn.eq.same(st)))
    case Md.Cfg.end{+o} e:
      Empty.absurd({Over(Md.Cfg.end{o}, st) == True{} : Bool}, e)
    case Md.Cfg.bad{} e:
      Empty.absurd({Over(Md.Cfg.bad{}, st) == True{} : Bool}, e)

def over.not(+c: Md.Cfg, +st: U32, +e: {Over(c, st) == False{} : Bool}, h: F.Over(c, st)) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Over(c, st), False{}, Equal.sym(Bool, Over(c, st), True{}, over.to(c, st, h)), e))

def count(+m: Mm.Buffers, +a: U32, +p: U32, h: F.Pages(m, a, p)) -> {Count(W.Size(m, a)) == U32.to_nat(p) : Nat}:
  (+l, +e) = h
  %Equal.sym(Mu(), W.Size(m, a), Some{U32.mul(p, 16384)}, e) : {Count(_) == U32.to_nat(p) : Nat}
  Equal.cong(U32, Nat, x => U32.to_nat(x), U32.div(U32.mul(p, 16384), 16384), p, Bl.pages.back(p, l))

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {(_ || b) == True{} : Bool}
  {==}

def enough(+room: U32, +y: Nat, +p: Nat, +q: Nat, h: Gc.Alt(Gc.Lt(U32.to_nat(room), Nat.add(q, y)), Gc.Le(Nat.add(p, y), q))) -> {Enough(room, y, p, q) == True{} : Bool}:
  match h:
    case Inl{a}:
      or.l(Nat.is_lt(U32.to_nat(room), Nat.add(q, y)), Nat.is_le(Nat.add(p, y), q), a)
    case Inr{b}:
      or.r(Nat.is_lt(U32.to_nat(room), Nat.add(q, y)), Nat.is_le(Nat.add(p, y), q), b)

def Served(+room: U32, +m: Mm.Buffers, +m1: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(m, 3, a), S.Control.is(m, 4, y)), Gc.And(Gc.And(F.Pages(m, a, p), F.Pages(m1, a, q)),
    Gc.Alt(Gc.Lt(U32.to_nat(room), Nat.add(U32.to_nat(q), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))))))))

def serves(+room: U32, +m: Mm.Buffers, +m1: Mm.Buffers, h: Served(room, m, m1)) -> {Serves(room, Me.Read(m, 0, 3), Me.Read(m, 0, 4), m, m1) == True{} : Bool}:
  (+a, (+y, (+p, (+q, ((+ea, +ey), ((+hp, +hq), +o)))))) = h
  %Equal.sym(Mu(), Me.Read(m, 0, 3), Some{a}, ea) : {Serves(room, _, Me.Read(m, 0, 4), m, m1) == True{} : Bool}
  %Equal.sym(Mu(), Me.Read(m, 0, 4), Some{y}, ey) : {Serves(room, Some{a}, _, m, m1) == True{} : Bool}
  %Equal.sym(Nat, Count(W.Size(m, a)), U32.to_nat(p), count(m, a, p, hp)) : {Enough(room, U32.to_nat(y), _, Count(W.Size(m1, a))) == True{} : Bool}
  %Equal.sym(Nat, Count(W.Size(m1, a)), U32.to_nat(q), count(m1, a, q, hq)) : {Enough(room, U32.to_nat(y), U32.to_nat(p), _) == True{} : Bool}
  enough(room, U32.to_nat(y), U32.to_nat(p), U32.to_nat(q), o)

def one.on(v: Bool, +room: U32, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +m1: Mm.Buffers, +e: {Over(Md.Cfg.on{us, m, b, r}, 4) == v : Bool}, h: F.Over(Md.Cfg.on{us, m, b, r}, 4) -> Served(room, m, m1)) ->
  {(Bool.not(v) || Serves(room, Me.Read(m, 0, 3), Me.Read(m, 0, 4), m, m1)) == True{} : Bool}:
  match v:
    case False{}:
      {==}
    case True{}:
      serves(room, m, m1, h(over.of(Md.Cfg.on{us, m, b, r}, 4, e)))

def one(c: Md.Cfg, c1: Md.Cfg, +room: U32, h: Hm.Gave.at(room, c, c1)) -> {One(room, c, c1) == True{} : Bool}:
  match c c1 h:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{_, +m1, _, _} g:
      one.on(Over(Md.Cfg.on{us, m, b, r}, 4), room, us, m, b, r, m1, {==}, g)
    case Md.Cfg.on{_, _, _, _} Md.Cfg.end{_} _:
      {==}
    case Md.Cfg.on{_, _, _, _} Md.Cfg.bad{} _:
      {==}
    case Md.Cfg.end{_} _ _:
      {==}
    case Md.Cfg.bad{} _ _:
      {==}

# what Gave says, for two places
def Says(+q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg) -> Type:
  @+j: Nat -> {Tu.is_bad(Qr.Steps(q, 1n+j, x, most)) == False{} : Bool} -> @none: (@+i: Nat -> Gc.Le(i, j) -> F.Over(Mk.Steps(i, c, most), 3) -> Empty) -> Hm.Gave.at(room, Mk.Steps(j, c, most), Mk.Steps(1n+j, c, most))

def none.zero(i: Nat, +c: Md.Cfg, +most: U32, +e: {Over(c, 3) == False{} : Bool}, l: Gc.Le(i, 0n), h: F.Over(Mk.Steps(i, c, most), 3)) -> Empty:
  match i l h:
    case 0n _ o:
      over.not(c, 3, e, o)
    case 1n+_ k _:
      K.ff(Empty, k)

def none.more(i: Nat, +j: Nat, +c: Md.Cfg, +most: U32, +e: {Over(c, 3) == False{} : Bool}, l: Gc.Le(i, 1n+j), none: @+i: Nat -> Gc.Le(i, j) -> F.Over(Mk.Steps(i, Mk.Step(c, most), most), 3) -> Empty, h: F.Over(Mk.Steps(i, c, most), 3)) -> Empty:
  match i l h:
    case 0n _ o:
      over.not(c, 3, e, o)
    case 1n+(+p) k o:
      none(p)(k)(o)

def says.next(+q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, +e: {Over(c, 3) == False{} : Bool}, g: Says(q, room, most, x, c)) -> Says(q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)):
  +j => +b => none => g(1n+j)(b)(+i => l => h => none.more(i, j, c, most, e, l, none, h))

# the fact of the first step holds, or Gave gives it
def along.one(v: Bool, +t: Bool, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, +eb: {Tu.is_bad(Qr.Step(q, x, most)) == False{} : Bool}, +eo: {Over(c, 3) == False{} : Bool}, +ev: {One(room, c, Mk.Step(c, most)) == v : Bool},
  g: Says(q, room, most, x, c), ih: Says(q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)) -> {t == True{} : Bool}) -> {(v && t) == True{} : Bool}:
  match v:
    case True{}:
      ih(says.next(q, room, most, x, c, eo, g))
    case False{}:
      Equal.trans(Bool, False{}, One(room, c, Mk.Step(c, most)), True{}, Equal.sym(Bool, One(room, c, Mk.Step(c, most)), False{}, ev), one(c, Mk.Step(c, most), room, g(0n)(eb)(+i => l => h => none.zero(i, c, most, eo, l, h))))

def along.at(u: Bool, o: Bool, +t: Bool, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, +eb: {Tu.is_bad(Qr.Step(q, x, most)) == u : Bool}, +eo: {Over(c, 3) == o : Bool},
  g: Says(q, room, most, x, c), ih: Says(q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)) -> {t == True{} : Bool}) -> {((u || o) || (One(room, c, Mk.Step(c, most)) && t)) == True{} : Bool}:
  match u o:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      along.one(One(room, c, Mk.Step(c, most)), t, q, room, most, x, c, eb, eo, {==}, g, ih)

def along(n: Nat, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, g: Says(q, room, most, x, c)) -> {Along(n, q, room, most, x, c) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      along.at(Tu.is_bad(Qr.Step(q, x, most)), Over(c, 3), Along(m, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)), q, room, most, x, c, {==}, {==}, g, s => along(m, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most), s))

# LEMMA
def given(+n: Nat, +nr: Ck.Rule, +room: U32, +most: U32, +c: Md.Cfg, g: Hm.Gave(nr, room, most, c)) -> Given(n, nr, room, most, c):
  along(n, Iq.Hop(nr), room, most, c, c, g)

# The parts
# ---------

def part(u: Bool, v: Bool, +t: Bool, +t2: Bool, h: {(u || (v && t)) == True{} : Bool}, up: {t == True{} : Bool} -> {t2 == True{} : Bool}) -> {(u || (v && t2)) == True{} : Bool}:
  match u v h:
    case True{} _ _:
      {==}
    case False{} True{} e:
      up(e)
    case False{} False{} e:
      K.ff({False{} == True{} : Bool}, e)

def front.at(k: Nat, n: Nat, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, l: Gc.Le(k, n), h: {Along(n, q, room, most, x, c) == True{} : Bool}) -> {Along(k, q, room, most, x, c) == True{} : Bool}:
  match k n l h:
    case 0n _ _ _:
      {==}
    case 1n+(+p) 0n e _:
      K.ff({Along(1n+p, q, room, most, x, c) == True{} : Bool}, e)
    case 1n+(+p) 1n+(+m) +e +h0:
      part(Tu.is_bad(Qr.Step(q, x, most)) || Over(c, 3), One(room, c, Mk.Step(c, most)), Along(m, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)), Along(p, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most)), h0,
        t => front.at(p, m, q, room, most, Qr.Step(q, x, most), Mk.Step(c, most), e, t))

# LEMMA
def front(+k: Nat, +n: Nat, +nr: Ck.Rule, +room: U32, +most: U32, +c: Md.Cfg, +l: Gc.Le(k, n), h: Given(n, nr, room, most, c)) -> Given(k, nr, room, most, c):
  front.at(k, n, Iq.Hop(nr), room, most, c, c, l, h)

def good(x: Md.Cfg, +k: Nat, +q: Qr.Rule, +most: U32, h: {Tu.is_bad(Qr.Steps(q, k, x, most)) == False{} : Bool}) -> {Tu.is_bad(x) == False{} : Bool}:
  match x:
    case Md.Cfg.on{_, _, _, _}:
      {==}
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      (%Kt.stuck(k, q, most) : {Tu.is_bad(_) == False{} : Bool}; h)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case False{}:
      {==}

def rest(u: Bool, o: Bool, +v: Bool, +t: Bool, eu: {u == False{} : Bool}, eo: {o == False{} : Bool}, h: {((u || o) || (v && t)) == True{} : Bool}) -> {t == True{} : Bool}:
  match u o eu eo h:
    case False{} False{} _ _ e:
      K.and.r(v, t, e)
    case True{} _ e _ _:
      K.ft({t == True{} : Bool}, e)
    case False{} True{} _ e _:
      K.ft({t == True{} : Bool}, e)

def back.at(k: Nat, +n: Nat, +q: Qr.Rule, +room: U32, +most: U32, +x: Md.Cfg, +c: Md.Cfg, +s: {Quiet(k, c, most) == True{} : Bool}, +g: {Tu.is_bad(Qr.Steps(q, k, x, most)) == False{} : Bool}, +h: {Along(Nat.add(k, n), q, room, most, x, c) == True{} : Bool}) ->
  {Along(n, q, room, most, Qr.Steps(q, k, x, most), Mk.Steps(k, c, most)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      +x1 = Qr.Step(q, x, most)
      +c1 = Mk.Step(c, most)
      +a = Bool.not(Over(c, 3))
      +b = Quiet(p, c1, most)
      back.at(p, n, q, room, most, x1, c1, K.and.r(a, b, s), g, rest(Tu.is_bad(x1), Over(c, 3), One(room, c, c1), Along(Nat.add(p, n), q, room, most, x1, c1), good(x1, p, q, most, g), not.true(Over(c, 3), K.and.l(a, b, s)), h))

# LEMMA. d: where the k steps end, with the rule and with the model
def back(+k: Nat, +n: Nat, +nr: Ck.Rule, +room: U32, +most: U32, +c: Md.Cfg, +d: Md.Cfg, +s: {Quiet(k, c, most) == True{} : Bool}, +eq: {Qr.Steps(Iq.Hop(nr), k, c, most) == d : Md.Cfg}, +em: {Mk.Steps(k, c, most) == d : Md.Cfg}, +g: {Tu.is_bad(d) == False{} : Bool},
  +h: Given(Nat.add(k, n), nr, room, most, c)) -> Given(n, nr, room, most, d):
  %eq : {Along(n, Iq.Hop(nr), room, most, _, d) == True{} : Bool}
  %em : {Along(n, Iq.Hop(nr), room, most, Qr.Steps(Iq.Hop(nr), k, c, most), _) == True{} : Bool}
  back.at(k, n, Iq.Hop(nr), room, most, c, c, s, (%Equal.sym(Md.Cfg, Qr.Steps(Iq.Hop(nr), k, c, most), d, eq) : {Tu.is_bad(_) == False{} : Bool}; g), h)
