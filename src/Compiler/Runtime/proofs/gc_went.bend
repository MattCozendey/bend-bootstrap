# collector: where the words went
# ===============================
#
# A collection moves a cell once, and leaves its new address in its place. So two pointers to one cell point to one cell after it too: each pointer that the roots
# reach has become what one function of words says, whichever way it is reached. The trees of the roots do not say this: two cells may hold equal trees.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_ops.bend as O
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Steps
# -----

# a move of the cells between lo and hi: the first word of each says where it went in f
type Step is Data:
  Step{lo: Nat, hi: Nat, f: Words()}

def Steps() -> Data:
  List<&2, Step>

def Place.to(is_in: Bool, a: Nat, w: Nt.Wd) -> Nat:
  match is_in w:
    case True{} Nt.Wd.fwd{b}:
      b
    case _ _:
      a

def Place.in(+lo: Nat, +hi: Nat, +a: Nat) -> Bool:
  Bool.and(Nat.is_le(lo, a), Nat.is_lt(a, hi))

def Step.word(s: Step, w: Nt.Wd) -> Nt.Wd:
  match s w:
    case Step{+lo, +hi, +f} Nt.Wd.ptr{t, d, +a, o}:
      Nt.Wd.ptr{t, d, Place.to(Place.in(lo, hi, a), a, Nt.Mem.get(f, a)), o}
    case _ w0:
      w0

def Steps.word(ss: Steps(), w: Nt.Wd) -> Nt.Wd:
  match ss:
    case Nil{}:
      w
    case Con{s, rest}:
      Steps.word(rest, Step.word(s, w))

# Went
# ----

# each pointer to a cell of the tree x, which is at p in m, is at q in n what the steps say
def Went.at(x: Sp.Tree, +ss: Steps(), +m: Words(), p: Sp.At, +n: Words(), q: Sp.At) -> Data:
  match x p q:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_}:
      Unit
    case Sp.Tree.cell{_, _, xs} Sp.At.word{+w} Sp.At.word{+v}:
      Sp.And({Steps.word(ss, w) == v : Nt.Wd}, Went.at(xs, ss, m, Sp.At.list{Sm.ptr.adr(w)}, n, Sp.At.list{Sm.ptr.adr(v)}))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_}:
      Unit
    case Sp.Tree.con{z, xs} Sp.At.list{+a} Sp.At.list{+b}:
      Sp.And(Went.at(z, ss, m, Sp.At.word{Nt.Mem.get(m, a)}, n, Sp.At.word{Nt.Mem.get(n, b)}), Went.at(xs, ss, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+b}))
    case _ _ _:
      Empty

# the words of the list x from a on in m went to b in n
def Went(+x: Sp.Tree, +m: Words(), +a: Nat, +n: Words(), +b: Nat) -> Data:
  Hp.Ex(Steps(), ss => Went.at(x, ss, m, Sp.At.list{a}, n, Sp.At.list{b}))

# One after the other
# -------------------

def app(ss: Steps(), ts: Steps()) -> Steps():
  List.append(&2, Step, ss, ts)

def word.app(ss: Steps(), +ts: Steps(), +w: Nt.Wd) -> {Steps.word(app(ss, ts), w) == Steps.word(ts, Steps.word(ss, w)) : Nt.Wd}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      word.app(rest, ts, Step.word(s, w))

def trans.at(x: Sp.Tree, +ss: Steps(), +ts: Steps(), +m: Words(), p: Sp.At, +n: Words(), q: Sp.At, +o: Words(), r: Sp.At, g: Went.at(x, ss, m, p, n, q), h: Went.at(x, ts, n, q, o, r)) -> Went.at(x, app(ss, ts), m, p, o, r):
  match x p q r g h:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_} Sp.At.word{_} _ _:
      Unit{}
    case Sp.Tree.cell{_, _, +xs} Sp.At.word{+w} Sp.At.word{+v} Sp.At.word{+u} Tuple{e, g0} Tuple{f, h0}:
      (Equal.trans(Nt.Wd, Steps.word(app(ss, ts), w), Steps.word(ts, Steps.word(ss, w)), u, word.app(ss, ts, w), (%Equal.sym(Nt.Wd, Steps.word(ss, w), v, e) : {Steps.word(ts, _) == u : Nt.Wd}; f)),
        trans.at(xs, ss, ts, m, Sp.At.list{Sm.ptr.adr(w)}, n, Sp.At.list{Sm.ptr.adr(v)}, o, Sp.At.list{Sm.ptr.adr(u)}, g0, h0))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Sp.At.list{+b} Sp.At.list{+c} Tuple{g0, g1} Tuple{h0, h1}:
      (trans.at(z, ss, ts, m, Sp.At.word{Nt.Mem.get(m, a)}, n, Sp.At.word{Nt.Mem.get(n, b)}, o, Sp.At.word{Nt.Mem.get(o, c)}, g0, h0), trans.at(xs, ss, ts, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+b}, o, Sp.At.list{1n+c}, g1, h1))
    case Sp.Tree.leaf{_} Sp.At.list{_} _ _ g0 _:
      match g0:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.list{_} _ g0 _:
      match g0:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} _ _ g0 _:
      match g0:
    case Sp.Tree.cell{_, _, _} Sp.At.word{_} Sp.At.list{_} _ g0 _:
      match g0:
    case Sp.Tree.cell{_, _, _} Sp.At.word{_} Sp.At.word{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.nil{} Sp.At.word{_} _ _ g0 _:
      match g0:
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.word{_} _ g0 _:
      match g0:
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} _ _ g0 _:
      match g0:
    case Sp.Tree.con{_, _} Sp.At.list{_} Sp.At.word{_} _ g0 _:
      match g0:
    case Sp.Tree.con{_, _} Sp.At.list{_} Sp.At.list{_} Sp.At.word{_} _ h0:
      match h0:

def trans(+x: Sp.Tree, +m: Words(), +a: Nat, +n: Words(), +b: Nat, +o: Words(), +c: Nat, g: Went(x, m, a, n, b), h: Went(x, n, b, o, c)) -> Went(x, m, a, o, c):
  (+ss, g0) = g
  (+ts, h0) = h
  (app(ss, ts), trans.at(x, ss, ts, m, Sp.At.list{a}, n, Sp.At.list{b}, o, Sp.At.list{c}, g0, h0))

# What stays
# ----------

def step.none(+lo: Nat, +hi: Nat, +f: Words(), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, e: {Place.in(lo, hi, a) == False{} : Bool}) -> {Step.word(Step{lo, hi, f}, Nt.Wd.ptr{t, d, a, o}) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}:
  %Equal.sym(Bool, Place.in(lo, hi, a), False{}, e) : {Nt.Wd.ptr{t, d, Place.to(_, a, Nt.Mem.get(f, a)), o} == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  {==}

def not.le(+a: Nat, +b: Nat, c: Bool, +e: {Nat.is_le(a, b) == c : Bool}, +h: Sp.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match c:
    case True{}:
      Sm.no.both({Nat.is_le(a, b) == False{} : Bool}, b, a, h, e)
    case False{}:
      e

def place.out(+lo: Nat, +hi: Nat, +a: Nat, h: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a))) -> {Place.in(lo, hi, a) == False{} : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(Bool, Nat.is_le(lo, a), False{}, not.le(lo, a, Nat.is_le(lo, a), {==}, e)) : {Bool.and(_, Nat.is_lt(a, hi)) == False{} : Bool}
      {==}
    case Inr{+e}:
      %Equal.sym(Bool, Nat.is_lt(a, hi), False{}, O.not.lt(a, hi, e)) : {Bool.and(Nat.is_le(lo, a), _) == False{} : Bool}
      K.and.f(Nat.is_le(lo, a))

# no step moves a cell of ps, or the bottom frame
def Quiet(ss: Steps(), +ps: Spots()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Step{+lo, +hi, _}, rest}:
      Sp.And(Sp.And(Sp.Le(4n, lo), Sm.Spots.off(ps, lo, hi)), Quiet(rest, ps))

def off.past(ks: Spots(), +ps: Spots(), +lo: Nat, +hi: Nat, h: Sm.Spots.off(Kp.app(ks, ps), lo, hi)) -> Sm.Spots.off(ps, lo, hi):
  match ks h:
    case Nil{} h0:
      h0
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, t}:
      off.past(rest, ps, lo, hi, t)

def quiet.past(ss: Steps(), +ks: Spots(), +ps: Spots(), h: Quiet(ss, Kp.app(ks, ps))) -> Quiet(ss, ps):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{Step{+lo, +hi, _}, +rest} Tuple{Tuple{f, o}, t}:
      ((f, off.past(ks, ps, lo, hi, o)), quiet.past(rest, ks, ps, t))

def quiet.more(+ss: Steps(), +ps: Spots(), +qs: Spots(), more: Hp.Spots.more(ps, qs), h: Quiet(ss, qs)) -> Quiet(ss, ps):
  (+ks, e) = more
  quiet.past(ss, ks, ps, (%e : Quiet(ss, _); h : Quiet(ss, Kp.app(ks, ps))))

# the word at a cell of ps stays
def quiet.has(ss: Steps(), +ps: Spots(), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(ps, a, k), h: Quiet(ss, ps)) -> {Steps.word(ss, Nt.Wd.ptr{t, d, a, o}) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}:
  match ss h:
    case Nil{} _:
      {==}
    case Con{Step{+lo, +hi, +f}, +rest} Tuple{Tuple{_, g}, u}:
      %Equal.sym(Nt.Wd, Step.word(Step{lo, hi, f}, Nt.Wd.ptr{t, d, a, o}), Nt.Wd.ptr{t, d, a, o}, step.none(lo, hi, f, t, d, a, o, place.out(lo, hi, a, Sm.out.first(lo, hi, a, k, some, Sm.off.has(ps, lo, hi, a, k, g, has))))) : {Steps.word(rest, _) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
      quiet.has(rest, ps, t, d, a, o, k, some, has, u)

def quiet.bottom(ss: Steps(), +ps: Spots(), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {a == Rt.Bottom.frame() : Nat}, h: Quiet(ss, ps)) -> {Steps.word(ss, Nt.Wd.ptr{t, d, a, o}) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}:
  match ss h:
    case Nil{} _:
      {==}
    case Con{Step{+lo, +hi, +f}, +rest} Tuple{Tuple{g, _}, u}:
      %Equal.sym(Nt.Wd, Step.word(Step{lo, hi, f}, Nt.Wd.ptr{t, d, a, o}), Nt.Wd.ptr{t, d, a, o}, step.none(lo, hi, f, t, d, a, o, place.out(lo, hi, a, Inl{(%Equal.sym(Nat, a, Rt.Bottom.frame(), e) : Sp.Le(1n+_, lo); K.le.trans(1n+Rt.Bottom.frame(), 4n, lo, {==}, g))}))) : {Steps.word(rest, _) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
      quiet.bottom(rest, ps, t, d, a, o, e, u)

# the bottom frame has two words that are no cells
def leaves.went(xs: Sp.Tree, +ss: Steps(), +m: Words(), +a: Nat, +n: Words(), +b: Nat, h: Sp.Holds.leaves(xs, m, a)) -> Went.at(xs, ss, m, Sp.At.list{a}, n, Sp.At.list{b}):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{_}, +rest} Tuple{_, Tuple{_, t}}:
      (Unit{}, leaves.went(rest, ss, m, 1n+a, n, 1n+b, t))
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.nil{}, _} h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} h0:
      match h0:
    case Sp.Tree.leaf{_} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} h0:
      match h0:

# n has the words of m at the cells ps and in the bottom frame
def Stays(+ps: Spots(), +m: Words(), +n: Words()) -> Data:
  Sp.And(Hp.Spots.same(ps, m, n), {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Words()})

def same.back(ps: Spots(), +m: Words(), +n: Words(), h: Hp.Spots.same(ps, m, n)) -> Hp.Spots.same(ps, n, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{e, t}:
      (Equal.sym(Words(), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), e), same.back(rest, m, n, t))

# the same words at p and q
def Link(+x: Sp.Tree, +m: Words(), +n: Words(), p: Sp.At, q: Sp.At) -> Data:
  match p q:
    case Sp.At.word{+w} Sp.At.word{+v}:
      {v == w : Nt.Wd}
    case Sp.At.list{+a} Sp.At.list{+b}:
      {Hp.Mem.words(Sp.Tree.count(x), n, b) == Hp.Mem.words(Sp.Tree.count(x), m, a) : Words()}
    case _ _:
      Empty

def Kids(+xs: Sp.Tree, +ss: Steps(), +m: Words(), +n: Words()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+qn: Quiet(ss, new) -> @+qo: Quiet(ss, old) -> @+sn: Stays(new, m, n) -> @+so: Stays(old, m, n) -> @+a: Nat ->
    {Hp.Mem.words(Sp.Tree.count(xs), n, a) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : Words()} -> Sp.Holds.list(xs, m, new, old, a) -> Went.at(xs, ss, m, Sp.At.list{a}, n, Sp.At.list{a})

def went.ptr(+xs: Sp.Tree, +t0: Nt.Cell, +d0: Bool, +ss: Steps(), +m: Words(), +n: Words(), +w: Nt.Wd, +v: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +b: Nat, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +g: {v == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, f: {Steps.word(ss, Nt.Wd.ptr{t, d, a, o}) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd},
  h: Went.at(xs, ss, m, Sp.At.list{a}, n, Sp.At.list{b})) -> Went.at(Sp.Tree.cell{t0, d0, xs}, ss, m, Sp.At.word{w}, n, Sp.At.word{v}):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Went.at(Sp.Tree.cell{t0, d0, xs}, ss, m, Sp.At.word{_}, n, Sp.At.word{v})
  %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, b, o}, g) : Went.at(Sp.Tree.cell{t0, d0, xs}, ss, m, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}, n, Sp.At.word{_})
  (f, h)

def cell.stay(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +ss: Steps(), +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +qn: Quiet(ss, new), +qo: Quiet(ss, old), +sn: Stays(new, m, n), +so: Stays(old, m, n), +w: Nt.Wd, +v: Nt.Wd, +ev: {v == w : Nt.Wd},
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, old, a)))), ih: Kids(xs, ss, m, n)) -> Went.at(Sp.Tree.cell{t, d, xs}, ss, m, Sp.At.word{w}, n, Sp.At.word{v}):
  (+s1, +bot) = sn
  (+s2, _) = so
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      +g = {Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a, o}, ev, e) : {v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}}
      went.ptr(xs, t, d, ss, m, n, w, v, t, d, a, o, a, e, g, quiet.has(ss, new, t, d, a, o, k, some, has, qn), ih(new, old, qn, qo, (s1, bot), (s2, bot), a, Kp.same.at(new, m, n, a, k, s1, has), kids))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +g = {Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a, o}, ev, e) : {v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}}
      +og = Sp.Spots.gen(old, a)
      +mg = {Kp.gen.more(old, a) : Hp.Spots.more(og, old)}
      +qg = quiet.more(ss, og, old, mg, qo)
      went.ptr(xs, t, d, ss, m, n, w, v, t, d, a, o, a, e, g, quiet.has(ss, old, t, d, a, o, k, some, has, qo),
        ih(Nil{}, og, quiet.more(ss, Nil{}, old, Kp.more.nil(old), qo), qg, (Unit{}, bot), (Kp.same.more(og, old, m, n, mg, s2), bot), a, Kp.same.at(old, m, n, a, k, s2, has), kids))
    case Inr{Inr{(_, (+f, (_, lv)))}}:
      +k = Sp.Tree.count(xs)
      +g = {Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a, o}, ev, e) : {v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}}
      went.ptr(xs, t, d, ss, m, n, w, v, t, d, a, o, a, e, g, quiet.bottom(ss, old, t, d, a, o, f, qo), leaves.went(xs, ss, m, a, n, a, lv))

# LEMMA: what holds only cells that stay went nowhere
def stay.at(x: Sp.Tree, +ss: Steps(), +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +qn: Quiet(ss, new), +qo: Quiet(ss, old), +sn: Stays(new, m, n), +so: Stays(old, m, n), p: Sp.At, q: Sp.At, l: Link(x, m, n, p, q), h: Sp.Holds.at(x, m, new, old, p)) -> Went.at(x, ss, m, p, n, q):
  match x p q l h:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_} _ _:
      Unit{}
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} Sp.At.word{+v} +e h0:
      cell.stay(t, d, xs, ss, m, n, new, old, qn, qo, sn, so, w, v, e, Kp.cell.inv(t, d, xs, m, new, old, w, h0),
        +new1 => +old1 => +q1 => +q2 => +s1 => +s2 => +a => l0 => g0 => stay.at(xs, ss, m, n, new1, old1, q1, q2, s1, s2, Sp.At.list{a}, Sp.At.list{a}, l0, g0))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Sp.At.list{+b} +e Tuple{g, gs}:
      +k = Sp.Tree.count(xs)
      (stay.at(z, ss, m, n, new, old, qn, qo, sn, so, Sp.At.word{Nt.Mem.get(m, a)}, Sp.At.word{Nt.Mem.get(n, b)}, W.same.first(k, m, a, n, b, e), g),
        stay.at(xs, ss, m, n, new, old, qn, qo, sn, so, Sp.At.list{1n+a}, Sp.At.list{1n+b}, W.same.rest(k, m, a, n, b, e), gs))
    case _ Sp.At.word{_} Sp.At.list{_} l0 _:
      match l0:
    case _ Sp.At.list{_} Sp.At.word{_} l0 _:
      match l0:
    case Sp.Tree.nil{} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.leaf{_} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:

# another memory with the same words
def stay(+x: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +a: Nat, +b: Nat, sn: Stays(new, m, n), so: Stays(old, m, n), e: {Hp.Mem.words(Sp.Tree.count(x), n, b) == Hp.Mem.words(Sp.Tree.count(x), m, a) : Words()}, h: Sp.Holds.list(x, m, new, old, a)) -> Went(x, m, a, n, b):
  (Nil{}, stay.at(x, Nil{}, m, n, new, old, Unit{}, Unit{}, sn, so, Sp.At.list{a}, Sp.At.list{b}, e, h))

def kept(+x: Sp.Tree, +m: Words(), +n: Words(), +ps: Spots(), +a: Nat, +b: Nat, k: Hp.Keeps(m, Nil{}, ps, n, Nil{}, ps), e: {Hp.Mem.words(Sp.Tree.count(x), n, b) == Hp.Mem.words(Sp.Tree.count(x), m, a) : Words()}, h: Sp.Holds.list(x, m, Nil{}, ps, a)) -> Went(x, m, a, n, b):
  (_, (+so, (_, (_, +bot)))) = k
  stay(x, m, n, Nil{}, ps, a, b, (Unit{}, bot), (so, bot), e, h)

# A move of cells
# ---------------

def place.in(+lo: Nat, +hi: Nat, +a: Nat, from: Sp.Le(lo, a), to: Sp.Le(1n+a, hi)) -> {Place.in(lo, hi, a) == True{} : Bool}:
  K.and.i(Nat.is_le(lo, a), Nat.is_lt(a, hi), from, K.le.lt(a, hi, to))

def step.to(+lo: Nat, +hi: Nat, +f: Words(), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +b: Nat, mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, from: Sp.Le(lo, a), to: Sp.Le(1n+a, hi)) -> {Steps.word([Step{lo, hi, f}], Nt.Wd.ptr{t, d, a, o}) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}:
  %Equal.sym(Bool, Place.in(lo, hi, a), True{}, place.in(lo, hi, a, from, to)) : {Nt.Wd.ptr{t, d, Place.to(_, a, Nt.Mem.get(f, a)), o} == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}
  %Equal.sym(Nt.Wd, Nt.Mem.get(f, a), Nt.Wd.fwd{b}, mark) : {Nt.Wd.ptr{t, d, Place.to(True{}, a, _), o} == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}
  {==}

def Goes(+xs: Sp.Tree, +lo: Nat, +hi: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots()) -> Type:
  @+a: Nat -> @+b: Nat -> Sm.Moves(Sp.Tree.count(xs), lo, hi, f, h, a, m, b) -> Sp.Holds.list(xs, h, new, old, a) -> Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b})

def cell.marked(+xs: Sp.Tree, +lo: Nat, +hi: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +a: Nat, +b: Nat, +mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  kids: Sp.Holds.list(xs, h, new, old, a), +pl: Sm.Place(a, Sp.Tree.count(xs), lo, hi, f, h, m, cs), ih: Goes(xs, lo, hi, f, h, m, new, old)) -> Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b}):
  match pl:
    case Inl{e}:
      +g = Equal.trans(Nt.Wd, Nt.Mem.get(h, a), Nt.Mem.get(f, a), Nt.Wd.fwd{b}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a), Nt.Mem.get(h, a), e), mark)
      K.ft(Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b}), (%g : {Hd.Wd.is_fwd(_) == False{} : Bool};
        L.fst({Hd.Wd.is_fwd(Nt.Mem.get(h, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(h, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.first.quiet(xs, h, new, old, a, some, kids)) : {True{} == False{} : Bool}))
    case Inr{(+c, (mark2, (_, (_, mv))))}:
      %Sm.same.fwd(c, b, Equal.trans(Nt.Wd, Nt.Wd.fwd{c}, Nt.Mem.get(f, a), Nt.Wd.fwd{b}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a), Nt.Wd.fwd{c}, mark2), mark)) : Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{_})
      ih(a, c, mv, kids)

def cell.moved(+xs: Sp.Tree, +t: Nt.Cell, +lo: Nat, +hi: Nat, +top: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +sim: Sm.Sim(lo, hi, top, f, h, m, new, old, cs), +a: Nat, +b: Nat, +mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi),
  c: Kp.Cell.in(t, xs, h, new, old, a), ih: Goes(xs, lo, hi, f, h, m, new, old)) -> Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b}):
  (+low, (fn, (fo, (pl, _)))) = sim
  (_, (+some, wh)) = c
  match wh:
    case Inl{(+has, kids)}:
      cell.marked(xs, lo, hi, f, h, m, new, old, cs, a, b, mark, some, kids, Sm.place.at(new, a, Sp.Tree.count(xs), lo, hi, f, h, m, cs, pl, has), ih)
    case Inr{Inl{(+has, _)}}:
      Sm.still.no(Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b}), lo, hi, a, 1n, {==}, Sm.out.first(lo, hi, a, Sp.Tree.count(xs), some, Sm.off.has(old, lo, hi, a, Sp.Tree.count(xs), fo, has)), from, to)
    case Inr{Inr{(_, (+g, _))}}:
      K.ff(Went.at(xs, [Step{lo, hi, f}], h, Sp.At.list{a}, m, Sp.At.list{b}), K.le.trans(4n, lo, Rt.Bottom.frame(), low, (%g : Sp.Le(lo, _); from : Sp.Le(lo, Rt.Bottom.frame()))))

def cell.still(+xs: Sp.Tree, +t: Nt.Cell, +d: Bool, +o: Bool, +lo: Nat, +hi: Nat, +top: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +sim: Sm.Sim(lo, hi, top, f, h, m, new, old, cs), +a: Nat, +still: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)), +w: Nt.Wd, +v: Nt.Wd, +e: {v == w : Nt.Wd}, +g: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd},
  c: Kp.Cell.in(t, xs, h, new, old, a)) -> Went.at(Sp.Tree.cell{t, d, xs}, [Step{lo, hi, f}], h, Sp.At.word{w}, m, Sp.At.word{v}):
  (+low, (fn, (+fo, (_, (_, (+so, (_, (_, +bot)))))))) = sim
  (+size, (+some, wh)) = c
  match wh:
    case Inl{(+has, _)}:
      Sm.still.no(Went.at(Sp.Tree.cell{t, d, xs}, [Step{lo, hi, f}], h, Sp.At.word{w}, m, Sp.At.word{v}), lo, hi, a, Sp.Tree.count(xs), some, still, Wr.has.start(new, lo, hi, a, Sp.Tree.count(xs), fn, has), Wr.has.end(new, lo, hi, a, Sp.Tree.count(xs), fn, has))
    case Inr{wh2}:
      stay.at(Sp.Tree.cell{t, d, xs}, [Step{lo, hi, f}], h, m, Nil{}, old, ((low, Unit{}), Unit{}), ((low, fo), Unit{}), (Unit{}, bot), (so, bot), Sp.At.word{w}, Sp.At.word{v}, e,
        (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, g) : Sp.Holds(Sp.Tree.cell{t, d, xs}, h, Nil{}, old, _); Kp.cell.out(t, d, xs, h, Nil{}, old, a, o, (size, (some, Inr{wh2})))))

def cell.sim(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +sim: Sm.Sim(lo, hi, top, f, h, m, new, old, cs), +w: Nt.Wd, +v: Nt.Wd, link: Sm.Moved(lo, hi, f, w, v),
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, h, new, old, a)))), ih: Goes(xs, lo, hi, f, h, m, new, old)) -> Went.at(Sp.Tree.cell{t, d, xs}, [Step{lo, hi, f}], h, Sp.At.word{w}, m, Sp.At.word{v}):
  match link c:
    case Inl{Tuple{+e, s}} Tuple{+a, Tuple{+o, Tuple{+g, c0}}}:
      cell.still(xs, t, d, o, lo, hi, top, f, h, m, new, old, cs, sim, a, (%g : Hd.Still(lo, hi, _); s : Hd.Still(lo, hi, Nt.Wd.ptr{t, d, a, o})), w, v, e, g, c0)
    case Inr{Tuple{+u, Tuple{+e, Tuple{+a, Tuple{+b, Tuple{+o, Tuple{+i, Tuple{+j, Tuple{+mark, Tuple{+from, +to}}}}}}}}}} Tuple{+a2, Tuple{+o2, Tuple{+g, c0}}}:
      +same = Equal.trans(Nt.Wd, Nt.Wd.ptr{u, e, a, o}, w, Nt.Wd.ptr{t, d, a2, o2}, Equal.sym(Nt.Wd, w, Nt.Wd.ptr{u, e, a, o}, i), g)
      went.ptr(xs, t, d, [Step{lo, hi, f}], h, m, w, v, u, e, a, o, b, i, j, step.to(lo, hi, f, u, e, a, o, b, mark, from, to),
        cell.moved(xs, t, lo, hi, top, f, h, m, new, old, cs, sim, a, b, mark, from, to, (%Equal.sym(Nat, a, a2, Sm.same.adr(u, e, a, o, t, d, a2, o2, same)) : Kp.Cell.in(t, xs, h, new, old, _); c0), ih))

# LEMMA: the cells between lo and hi went where their first words say (as gc_sim.bend: sim.at)
def sim.at(x: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +sim: Sm.Sim(lo, hi, top, f, h, m, new, old, cs), p: Sp.At, q: Sp.At, link: Sm.Link(x, lo, hi, f, h, m, p, q),
  holds: Sp.Holds.at(x, h, new, old, p)) -> Went.at(x, [Step{lo, hi, f}], h, p, m, q):
  match x p q link holds:
    case Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_} _ _:
      Unit{}
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} Sp.At.word{+v} l h0:
      cell.sim(t, d, xs, lo, hi, top, f, h, m, new, old, cs, sim, w, v, l, Kp.cell.inv(t, d, xs, h, new, old, w, h0), +a => +b => l0 => g0 => sim.at(xs, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.list{a}, Sp.At.list{b}, l0, g0))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Sp.At.list{+b} Tuple{l, ls} Tuple{g, gs}:
      (sim.at(z, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.word{Nt.Mem.get(h, a)}, Sp.At.word{Nt.Mem.get(m, b)}, l, g), sim.at(xs, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.list{1n+a}, Sp.At.list{1n+b}, ls, gs))
    case _ Sp.At.word{_} Sp.At.list{_} l _:
      match l:
    case _ Sp.At.list{_} Sp.At.word{_} l _:
      match l:
    case Sp.Tree.nil{} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.leaf{_} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:

def sim(+x: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: Words(), +h: Words(), +m: Words(), +new: Spots(), +old: Spots(), +cs: Spots(), +s: Sm.Sim(lo, hi, top, f, h, m, new, old, cs), +a: Nat, +b: Nat, mv: Sm.Moves(Sp.Tree.count(x), lo, hi, f, h, a, m, b), g: Sp.Holds.list(x, h, new, old, a)) -> Went(x, h, a, m, b):
  ([Step{lo, hi, f}], sim.at(x, lo, hi, top, f, h, m, new, old, cs, s, Sp.At.list{a}, Sp.At.list{b}, mv, g))
