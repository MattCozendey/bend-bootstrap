# collector: one round of Rt.scan or Rt.slide under any rule
# ==========================================================
#
# A lane may make a round of Rt.scan or Rt.slide with the plain code of the function. Such a round is one call, up to its jump to the next one. These files show what it does under a rule of ../../Native/proofs/checked.bend that allows the words that the mark
# may write (Fn.writes of ./bulk_mark.bend). The registers behind the end of the old space stay as they are, so a program may have any number of them.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_ops.bend as O

def Words() -> Data:
  List<&2, Nt.Wd>

# the registers: two that stay, the cells that move, the end of the old space, and the rest
type Regs is Data:
  Regs{hp: Nt.Wd, lim: Nt.Wd, from: Nt.Wd, to: Nt.Wd, top: Nat, us: List<&2, Nt.Wd>}

def Regs.words(r: Regs) -> Words():
  match r:
    case Regs{hp, lim, from, to, top, us}:
      Con{hp, Con{lim, Con{from, Con{to, Con{Nt.Wd.adr{top}, us}}}}}

def State.of(m: Words(), r: Regs, +g: Hp.Eng) -> Nt.State:
  Nt.State{m, Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)}

# the rule allows the n words from a on
def Free(+o: Ck.Rule, +a: Nat, +n: Nat) -> Data:
  {Ck.Puts.ok(o, a, n) == True{} : Bool}

def free.at.if(b: Bool, +o: Ck.Rule, +a: Nat, +p: Nat, +j: Nat, +e: {Nat.is_eq(j, p) == b : Bool}, top: {Ck.Put.ok(o, Nat.add(p, a)) == True{} : Bool}, lt: {Nat.is_lt(j, 1n+p) == True{} : Bool}, rec: Sp.Le(1n+j, p) -> {Ck.Put.ok(o, Nat.add(j, a)) == True{} : Bool}) -> {Ck.Put.ok(o, Nat.add(j, a)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, j, p, K.eq.nat(j, p, e)) : {Ck.Put.ok(o, Nat.add(_, a)) == True{} : Bool}
      top
    case False{}:
      rec(K.lt.le(j, p, K.lt.before(j, p, lt, e)))

# LEMMA: one of them
def free.at(+o: Ck.Rule, +a: Nat, n: Nat, +j: Nat, +h: Free(o, a, n), +lt: Sp.Le(1n+j, n)) -> {Ck.Put.ok(o, Nat.add(j, a)) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Ck.Put.ok(o, Nat.add(j, a)) == True{} : Bool}, lt)
    case 1n+(+p):
      free.at.if(Nat.is_eq(j, p), o, a, p, j, {==}, K.and.l(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h), K.le.lt(j, 1n+p, lt), +lt2 => free.at(o, a, p, j, K.and.r(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h), lt2))

def order(+p: Nat, +i: Nat, +b: Nat) -> {Nat.add(p, Nat.add(i, b)) == Nat.add(Nat.add(i, p), b) : Nat}:
  Equal.trans(Nat, Nat.add(p, Nat.add(i, b)), Nat.add(i, Nat.add(p, b)), Nat.add(Nat.add(i, p), b), K.add.swap(i, p, b), Equal.sym(Nat, Nat.add(Nat.add(i, p), b), Nat.add(i, Nat.add(p, b)), K.add.assoc(i, p, b)))

# LEMMA: a part of them
def cut(+o: Ck.Rule, +b: Nat, +n: Nat, +i: Nat, p: Nat, +le: Sp.Le(Nat.add(i, p), n), +h: Free(o, b, n)) -> Free(o, Nat.add(i, b), p):
  match p:
    case 0n:
      {==}
    case 1n+(+p0):
      +lt = {(%K.add.succ(i, p0) : Sp.Le(_, n); le) : Sp.Le(1n+Nat.add(i, p0), n)}
      K.and.i(Ck.Put.ok(o, Nat.add(p0, Nat.add(i, b))), Ck.Puts.ok(o, Nat.add(i, b), p0),
        (%Equal.sym(Nat, Nat.add(p0, Nat.add(i, b)), Nat.add(Nat.add(i, p0), b), order(p0, i, b)) : {Ck.Put.ok(o, _) == True{} : Bool}; free.at(o, b, n, Nat.add(i, p0), h, lt)),
        cut(o, b, n, i, p0, K.le.trans(Nat.add(i, p0), 1n+Nat.add(i, p0), n, K.le.succ(Nat.add(i, p0), Nat.add(i, p0), K.le.refl(Nat.add(i, p0))), lt), h))

def past(marks: Bool, +x: Nat, h: Sp.Le(1n, x)) -> {Ck.Past0(marks, x) == True{} : Bool}:
  match marks:
    case True{}:
      h
    case False{}:
      {==}

# LEMMA: a word that the rule allows to store may be loaded, unless it is the word 0
def may.of(o: Ck.Rule, +x: Nat, +h: {Ck.Put.ok(o, x) == True{} : Bool}, one: Sp.Le(1n, x)) -> {Ck.Ok(o, x) == True{} : Bool}:
  match o h:
    case Ck.Rule{+lo, +seen, +off, +shut, _, +marks} +h0:
      +a = Nat.is_le(lo, x)
      +b = Bool.not(Ck.In(off, x))
      +c = Bool.not(Ck.In(shut, x))
      %Equal.sym(Bool, a, True{}, K.and.l(a, b && c, h0)) : {((_ && (Ck.Past0(marks, x) && b)) || Ck.In(seen, x)) == True{} : Bool}
      %Equal.sym(Bool, b, True{}, K.and.l(b, c, K.and.r(a, b && c, h0))) : {((True{} && (Ck.Past0(marks, x) && _)) || Ck.In(seen, x)) == True{} : Bool}
      %Equal.sym(Bool, Ck.Past0(marks, x), True{}, past(marks, x, one)) : {((True{} && (_ && True{})) || Ck.In(seen, x)) == True{} : Bool}
      {==}

# The steps
# ---------

def free.one(+o: Ck.Rule, +x: Nat, +h: Free(o, x, 1n)) -> {Ck.Put.ok(o, x) == True{} : Bool}:
  free.at(o, x, 1n, 0n, h, {==})

def load.of(+o: Ck.Rule, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +r: Maybe<&2, Nt.Wd>, +one: Sp.Le(1n, Ck.Adr(w, i)), +h: Free(o, Ck.Adr(w, i), 1n), e: {Nt.Mem.load(m, pages, w, i) == r : Maybe<&2, Nt.Wd>}) -> {Ck.Mem.load(o, m, pages, w, i) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(o, Ck.Adr(w, i)), True{}, may.of(o, Ck.Adr(w, i), free.one(o, Ck.Adr(w, i), h), one)) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, w, i), None{}) == r : Maybe<&2, Nt.Wd>}
  e

def load(+o: Ck.Rule, +m: Words(), +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: Sp.Le(end, Nat.mul(pages, Nt.Page.words())), h: Sp.Le(1n+Nat.add(i, a), end), +two: Sp.Le(2n, Nat.add(i, a)), +f: Free(o, Nat.add(i, a), 1n)) ->
  {Ck.Mem.load(o, m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  load.of(o, m, pages, Nt.Wd.adr{a}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, K.le.trans(1n, 2n, Nat.add(i, a), {==}, two), f, O.load(m, pages, Nat.mul(pages, Nt.Page.words()), a, i, {==}, K.le.trans(1n+Nat.add(i, a), end, Nat.mul(pages, Nt.Page.words()), h, e)))

def load.ptr(+o: Ck.Rule, +m: Words(), +pages: Nat, +end: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +x: Bool, +i: Nat, e: Sp.Le(end, Nat.mul(pages, Nt.Page.words())), h: Sp.Le(1n+Nat.add(i, a), end), +two: Sp.Le(2n, Nat.add(i, a)), +f: Free(o, Nat.add(i, a), 1n)) ->
  {Ck.Mem.load(o, m, pages, Nt.Wd.ptr{t, d, a, x}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  load.of(o, m, pages, Nt.Wd.ptr{t, d, a, x}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, K.le.trans(1n, 2n, Nat.add(i, a), {==}, two), f, O.load.ptr(m, pages, Nat.mul(pages, Nt.Page.words()), t, d, a, x, i, {==}, K.le.trans(1n+Nat.add(i, a), end, Nat.mul(pages, Nt.Page.words()), h, e)))

def store.raw(+m: Words(), +gs: Words(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +end: Nat, +a: Nat, +w: Nt.Wd, e: Sp.Le(end, Nat.mul(pg, Nt.Page.words())), h: Sp.Le(1n+a, end), two: Sp.Le(2n, a)) ->
  {Nt.State.store(Nt.State{m, gs, pg, max, oks}, a, w) == Some{Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Nt.Mem.has(a, pg), True{}, K.le.lt(a, Nat.mul(pg, Nt.Page.words()), K.le.trans(1n+a, end, Nat.mul(pg, Nt.Page.words()), h, e))) :
    {Nt.State.store.if(_ && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, gs, pg, max, oks) == Some{Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}} : Maybe<&2, Nt.State>}
  %Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, O.not.flat(a, two)) :
    {Nt.State.store.if(Bool.not(_), a, w, m, gs, pg, max, oks) == Some{Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}} : Maybe<&2, Nt.State>}
  {==}

def store(+o: Ck.Rule, +m: Words(), +r: Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +w: Nt.Wd, e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), h: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +f: Free(o, a, 1n)) ->
  {Ck.State.store(o, State.of(m, r, g), a, w) == Some{State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(o, a), True{}, free.one(o, a, f)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(State.of(m, r, g), a, w), None{}) == Some{State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}
  store.raw(m, Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), end, a, w, e, h, two)

# the words from lo on, up to hi
def Span(+o: Ck.Rule, +lo: Nat, +hi: Nat) -> Data:
  Free(o, lo, Nat.sub(hi, lo))

# LEMMA: n of them, from a on
def span.at(+o: Ck.Rule, +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, +h: Span(o, lo, hi), +l: Sp.Le(lo, a), +t: Sp.Le(Nat.add(n, a), hi)) -> Free(o, a, n):
  +i = Nat.sub(a, lo)
  +ea = {K.le.sub(lo, a, l) : {Nat.add(lo, i) == a : Nat}}
  +ei = {Equal.trans(Nat, Nat.add(i, lo), Nat.add(lo, i), a, K.add.comm(i, lo), ea) : {Nat.add(i, lo) == a : Nat}}
  +eh = {K.le.sub(lo, hi, K.le.trans(lo, a, hi, l, K.le.trans(a, Nat.add(n, a), hi, K.le.right(n, a), t))) : {Nat.add(lo, Nat.sub(hi, lo)) == hi : Nat}}
  +t2 = {(%Equal.sym(Nat, Nat.add(lo, Nat.add(i, n)), Nat.add(n, a), Equal.trans(Nat, Nat.add(lo, Nat.add(i, n)), Nat.add(Nat.add(lo, i), n), Nat.add(n, a), Equal.sym(Nat, Nat.add(Nat.add(lo, i), n), Nat.add(lo, Nat.add(i, n)), K.add.assoc(lo, i, n)), (%Equal.sym(Nat, Nat.add(lo, i), a, ea) : {Nat.add(_, n) == Nat.add(n, a) : Nat}; K.add.comm(a, n)))) : Sp.Le(_, Nat.add(lo, Nat.sub(hi, lo)));
    %Equal.sym(Nat, Nat.add(lo, Nat.sub(hi, lo)), hi, eh) : Sp.Le(Nat.add(n, a), _); t) : Sp.Le(Nat.add(lo, Nat.add(i, n)), Nat.add(lo, Nat.sub(hi, lo)))}
  %ei : Free(o, _, n)
  cut(o, lo, Nat.sub(hi, lo), i, n, L.le.less(lo, Nat.add(i, n), Nat.sub(hi, lo), t2), h)
