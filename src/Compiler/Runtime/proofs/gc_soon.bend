# collector: words that have moved before the scan gets to them
# =============================================================
#
# Rt.follow moves the cell of a word that the scan has not seen yet. The flags es say for each
# of the words that wait, in the order of their trees q, whether this has happened.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_marks.bend as Mk
import ./gc_list.bend as Li

# Flags
# -----

# n flags that say no
def Flags.no(n: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{False{}, Flags.no(p)}

def Flags.app(es: List<&2, Bool>, gs: List<&2, Bool>) -> List<&2, Bool>:
  match es:
    case Nil{}:
      gs
    case Con{e, rest}:
      Con{e, Flags.app(rest, gs)}

def Flags.at(es: List<&2, Bool>, c: Nat) -> Bool:
  match es c:
    case Nil{} _:
      True{}
    case Con{e, _} 0n:
      e
    case Con{_, rest} 1n+p:
      Flags.at(rest, p)

def Flags.set(es: List<&2, Bool>, c: Nat) -> List<&2, Bool>:
  match es c:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{True{}, rest}
    case Con{e, rest} 1n+p:
      Con{e, Flags.set(rest, p)}

def Flags.tail(es: List<&2, Bool>) -> List<&2, Bool>:
  match es:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# Trees of a list
# ---------------

def Tree.at(q: Sp.Tree, c: Nat) -> Sp.Tree:
  match q c:
    case Sp.Tree.con{x, _} 0n:
      x
    case Sp.Tree.con{_, rest} 1n+p:
      Tree.at(rest, p)
    case Sp.Tree.nil{} _:
      Sp.Tree.nil{}
    case Sp.Tree.leaf{_} _:
      Sp.Tree.nil{}
    case Sp.Tree.cell{_, _, _} _:
      Sp.Tree.nil{}

def Tree.tail(q: Sp.Tree) -> Sp.Tree:
  match q:
    case Sp.Tree.con{_, rest}:
      rest
    case Sp.Tree.nil{}:
      Sp.Tree.nil{}
    case Sp.Tree.leaf{_}:
      Sp.Tree.nil{}
    case Sp.Tree.cell{_, _, _}:
      Sp.Tree.nil{}

# the words of the cells that wait, but not of those that have moved
def Due(q: Sp.Tree, es: List<&2, Bool>) -> Nat:
  match q es:
    case Sp.Tree.con{x, rest} Con{True{}, more}:
      Due(rest, more)
    case Sp.Tree.con{x, rest} Con{False{}, more}:
      Nat.add(Sp.Tree.words(x), Due(rest, more))
    case Sp.Tree.con{_, _} Nil{}:
      0n
    case Sp.Tree.nil{} _:
      0n
    case Sp.Tree.leaf{_} _:
      0n
    case Sp.Tree.cell{_, _, _} _:
      0n

def due.nil(q: Sp.Tree) -> Sp.Le(Due(q, Nil{}), 0n):
  match q:
    case Sp.Tree.con{_, _}:
      {==}
    case Sp.Tree.nil{}:
      {==}
    case Sp.Tree.leaf{_}:
      {==}
    case Sp.Tree.cell{_, _, _}:
      {==}

def due.tail(q: Sp.Tree, es: List<&2, Bool>) -> Sp.Le(Due(Tree.tail(q), Flags.tail(es)), Due(q, es)):
  match q es:
    case Sp.Tree.con{_, +rest} Con{True{}, +more}:
      K.le.refl(Due(rest, more))
    case Sp.Tree.con{+x, +rest} Con{False{}, +more}:
      L.le.up(Sp.Tree.words(x), Due(rest, more))
    case Sp.Tree.con{_, +rest} Nil{}:
      due.nil(rest)
    case Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.cell{_, _, _} _:
      {==}

def due.set(q: Sp.Tree, es: List<&2, Bool>, c: Nat) -> Sp.Le(Due(q, Flags.set(es, c)), Due(q, es)):
  match q es c:
    case Sp.Tree.con{_, +rest} Con{True{}, +more} 0n:
      K.le.refl(Due(rest, more))
    case Sp.Tree.con{+x, +rest} Con{False{}, +more} 0n:
      L.le.up(Sp.Tree.words(x), Due(rest, more))
    case Sp.Tree.con{_, rest} Con{True{}, more} 1n+p:
      due.set(rest, more, p)
    case Sp.Tree.con{+x, +rest} Con{False{}, +more} 1n+(+p):
      L.le.both(Sp.Tree.words(x), Sp.Tree.words(x), Due(rest, Flags.set(more, p)), Due(rest, more), K.le.refl(Sp.Tree.words(x)), due.set(rest, more, p))
    case Sp.Tree.con{_, _} Nil{} _:
      {==}
    case Sp.Tree.nil{} _ _:
      {==}
    case Sp.Tree.leaf{_} _ _:
      {==}
    case Sp.Tree.cell{_, _, _} _ _:
      {==}

def due.no(q: Sp.Tree) -> Sp.Le(Due(q, Flags.no(Sp.Tree.count(q))), Sp.Tree.words(q)):
  match q:
    case Sp.Tree.con{+x, +rest}:
      L.le.both(Sp.Tree.words(x), Sp.Tree.words(x), Due(rest, Flags.no(Sp.Tree.count(rest))), Sp.Tree.words(rest), K.le.refl(Sp.Tree.words(x)), due.no(rest))
    case Sp.Tree.nil{}:
      {==}
    case Sp.Tree.leaf{_}:
      {==}
    case Sp.Tree.cell{+t, +d, +ks}:
      K.le.of_zero(Sp.Tree.words(Sp.Tree.cell{t, d, ks}))

# The words
# ---------

# the word w points to a cell between lo and hi that has moved, and v to its new place
def Early(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Nat, b => Hp.Ex(Bool, o =>
    Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And({v == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, Sp.And({Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd},
      Sp.And(Sp.Le(lo, a), Sp.Le(1n+a, hi))))))))))

def Waits(e: Bool, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd) -> Data:
  match e:
    case True{}:
      Early(lo, hi, f, w, v)
    case False{}:
      {v == w : Nt.Wd}

# the words from i on, those of q in h, are the same in m, or have moved early
def Soon(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat) -> Data:
  match q es:
    case Sp.Tree.con{_, rest} Con{e, more}:
      Sp.And(Waits(e, lo, hi, f, Nt.Mem.get(h, i), Nt.Mem.get(m, i)), Soon(rest, more, lo, hi, f, h, m, 1n+i))
    case Sp.Tree.con{_, _} Nil{}:
      Empty
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.nil{} Con{_, _}:
      Empty
    case Sp.Tree.leaf{_} Nil{}:
      Unit
    case Sp.Tree.leaf{_} Con{_, _}:
      Empty
    case Sp.Tree.cell{_, _, _} Nil{}:
      Unit
    case Sp.Tree.cell{_, _, _} Con{_, _}:
      Empty

def early.is(-lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, e: Early(lo, hi, f, w, v)) -> Sm.Moved(lo, hi, f, w, v):
  Inr{e}

# marks lie below hi, and only a word that is none becomes one
def early.put(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), +e: Early(lo, hi, f, w, v)) -> Early(lo, hi, Nt.Mem.put(vs, f, z), w, v):
  (+t, (+d, (+a, (+b, (+o, (g, (j, (mark, (from, to))))))))) = e
  (t, (d, (a, (b, (o, (g, (j, (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, f, z), a), Nt.Mem.get(f, a), Nt.Wd.fwd{b}, M.get.low(vs, f, z, a, K.le.trans(1n+a, hi, z, to, le)), mark), (from, to)))))))))

def early.set(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +c: Nat, +u: Nt.Wd, q: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, e: Early(lo, hi, f, w, v)) -> Early(lo, hi, Nt.Wds.set(f, c, u), w, v):
  (+t, (+d, (+a, (+b, (+o, (g, (j, (mark, r)))))))) = e
  (t, (d, (a, (b, (o, (g, (j, (Mk.marks.set.go(c, a, b, f, u, q, mark, Nat.is_eq(c, a), {==}), r))))))))

def waits.put(e: Bool, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), s: Waits(e, lo, hi, f, w, v)) -> Waits(e, lo, hi, Nt.Mem.put(vs, f, z), w, v):
  match e:
    case True{}:
      early.put(lo, hi, f, w, v, vs, z, le, s)
    case False{}:
      s

def waits.set(e: Bool, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +c: Nat, +u: Nt.Wd, q: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, s: Waits(e, lo, hi, f, w, v)) -> Waits(e, lo, hi, Nt.Wds.set(f, c, u), w, v):
  match e:
    case True{}:
      early.set(lo, hi, f, w, v, c, u, q, s)
    case False{}:
      s

type SoonCtx is Data:
  SoonCtx{lo: Nat, hi: Nat, f: List<&2, Nt.Wd>, h: List<&2, Nt.Wd>, m: List<&2, Nt.Wd>}

def SoonCtx.lo(c: SoonCtx) -> Nat: match c: case SoonCtx{lo, _, _, _, _}: lo
def SoonCtx.hi(c: SoonCtx) -> Nat: match c: case SoonCtx{_, hi, _, _, _}: hi
def SoonCtx.f(c: SoonCtx) -> List<&2, Nt.Wd>: match c: case SoonCtx{_, _, f, _, _}: f
def SoonCtx.h(c: SoonCtx) -> List<&2, Nt.Wd>: match c: case SoonCtx{_, _, _, h, _}: h
def SoonCtx.m(c: SoonCtx) -> List<&2, Nt.Wd>: match c: case SoonCtx{_, _, _, _, m}: m

def soon.rec(~C: Data, ~SC: C -> SoonCtx, ~P: C -> Sp.Tree -> List<&2, Bool> -> Nat -> Type,
  ~fcon: @+c: C -> @+x: Sp.Tree -> @+rest: Sp.Tree -> @+e: Bool -> @+more: List<&2, Bool> -> @+i: Nat ->
    Waits(e, SoonCtx.lo(SC(c)), SoonCtx.hi(SC(c)), SoonCtx.f(SC(c)), Nt.Mem.get(SoonCtx.h(SC(c)), i), Nt.Mem.get(SoonCtx.m(SC(c)), i)) ->
    P(c, rest, more, 1n+i) -> Soon(rest, more, SoonCtx.lo(SC(c)), SoonCtx.hi(SC(c)), SoonCtx.f(SC(c)), SoonCtx.h(SC(c)), SoonCtx.m(SC(c)), 1n+i) ->
    P(c, Sp.Tree.con{x, rest}, Con{e, more}, i),
  ~fnil: @+c: C -> @+u: Sp.Tree -> @+i: Nat -> {Sp.Tree.count(u) == 0n : Nat} -> (@+ks: Sp.Tree -> {Li.Tree.app(u, ks) == ks : Sp.Tree}) -> {Due(u, Nil{}) == 0n : Nat} ->
    (@+f2: List<&2, Nt.Wd> -> @+h2: List<&2, Nt.Wd> -> @+m2: List<&2, Nt.Wd> -> Soon(u, Nil{}, SoonCtx.lo(SC(c)), SoonCtx.hi(SC(c)), f2, h2, m2, i)) -> P(c, u, Nil{}, i),
  +c: C, q: Sp.Tree, es: List<&2, Bool>, +i: Nat, s: Soon(q, es, SoonCtx.lo(SC(c)), SoonCtx.hi(SC(c)), SoonCtx.f(SC(c)), SoonCtx.h(SC(c)), SoonCtx.m(SC(c)), i)) -> P(c, q, es, i):
  match q es s:
    case Sp.Tree.con{+x, +rest} Con{+e, +more} Tuple{w, +t}:
      fcon(c, x, rest, e, more, i, w, soon.rec(C, SC, P, fcon, fnil, c, rest, more, 1n+i, t), t)
    case Sp.Tree.nil{} Nil{} _: fnil(c, Sp.Tree.nil{}, i, {{==} : {0n == 0n : Nat}}, +ks => {{==} : {ks == ks : Sp.Tree}}, {{==} : {0n == 0n : Nat}}, +_ => +_ => +_ => Unit{})
    case Sp.Tree.leaf{+v} Nil{} _: fnil(c, Sp.Tree.leaf{v}, i, {{==} : {0n == 0n : Nat}}, +ks => {{==} : {ks == ks : Sp.Tree}}, {{==} : {0n == 0n : Nat}}, +_ => +_ => +_ => Unit{})
    case Sp.Tree.cell{+t, +d, +ks} Nil{} _: fnil(c, Sp.Tree.cell{t, d, ks}, i, {{==} : {0n == 0n : Nat}}, +ks0 => {{==} : {ks0 == ks0 : Sp.Tree}}, {{==} : {0n == 0n : Nat}}, +_ => +_ => +_ => Unit{})
    case Sp.Tree.con{_, _} Nil{} g: match g:
    case Sp.Tree.nil{} Con{_, _} g: match g:
    case Sp.Tree.leaf{_} Con{_, _} g: match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g: match g:

def soon.put(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, Nt.Mem.put(vs, f, z), h, m, i):
  soon.rec(SoonCtx, c => c, c => a => b => i0 => @+vs0: List<&2, Nt.Wd> -> @+z0: Nat -> @+le0: Sp.Le(SoonCtx.hi(c), z0) -> Soon(a, b, SoonCtx.lo(c), SoonCtx.hi(c), Nt.Mem.put(vs0, SoonCtx.f(c), z0), SoonCtx.h(c), SoonCtx.m(c), i0),
    +c => +_ => +_ => +e => +_ => +i0 => w => ih => _ => +vs0 => +z0 => +le0 => (waits.put(e, SoonCtx.lo(c), SoonCtx.hi(c), SoonCtx.f(c), Nt.Mem.get(SoonCtx.h(c), i0), Nt.Mem.get(SoonCtx.m(c), i0), vs0, z0, le0, w), ih(vs0, z0, le0)),
    +c => +_ => +_ => _ => _ => _ => su => +vs0 => +z0 => +_ => su(Nt.Mem.put(vs0, SoonCtx.f(c), z0), SoonCtx.h(c), SoonCtx.m(c)),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(vs, z, le)

def soon.set(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +c: Nat, +u: Nt.Wd, +k: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, Nt.Wds.set(f, c, u), h, m, i):
  soon.rec(SoonCtx, ctx => ctx, ctx => a => b => i0 => @+c0: Nat -> @+u0: Nt.Wd -> @+k0: {Hd.Wd.is_fwd(Nt.Mem.get(SoonCtx.f(ctx), c0)) == False{} : Bool} -> Soon(a, b, SoonCtx.lo(ctx), SoonCtx.hi(ctx), Nt.Wds.set(SoonCtx.f(ctx), c0, u0), SoonCtx.h(ctx), SoonCtx.m(ctx), i0),
    +ctx => +_ => +_ => +e => +_ => +i0 => w => ih => _ => +c0 => +u0 => +k0 => (waits.set(e, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), Nt.Mem.get(SoonCtx.m(ctx), i0), c0, u0, k0, w), ih(c0, u0, k0)),
    +ctx => +_ => +_ => _ => _ => _ => su => +c0 => +u0 => +_ => su(Nt.Wds.set(SoonCtx.f(ctx), c0, u0), SoonCtx.h(ctx), SoonCtx.m(ctx)),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(c, u, k)

# the words may be in other memories
def soon.words(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +h2: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>,
  +eh: {Hp.Mem.words(Sp.Tree.count(q), h2, i) == Hp.Mem.words(Sp.Tree.count(q), h, i) : List<&2, Nt.Wd>}, +em: {Hp.Mem.words(Sp.Tree.count(q), m2, i) == Hp.Mem.words(Sp.Tree.count(q), m, i) : List<&2, Nt.Wd>}, s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, f, h2, m2, i):
  soon.rec(SoonCtx, ctx => ctx, ctx => a => b => i0 => @+h20: List<&2, Nt.Wd> -> @+m20: List<&2, Nt.Wd> -> {Hp.Mem.words(Sp.Tree.count(a), h20, i0) == Hp.Mem.words(Sp.Tree.count(a), SoonCtx.h(ctx), i0) : List<&2, Nt.Wd>} -> {Hp.Mem.words(Sp.Tree.count(a), m20, i0) == Hp.Mem.words(Sp.Tree.count(a), SoonCtx.m(ctx), i0) : List<&2, Nt.Wd>} -> Soon(a, b, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), h20, m20, i0),
    +ctx => +_ => +rest => +e => +_ => +i0 => w => ih => _ => +h20 => +m20 => +eh0 => +em0 =>
      +k = Sp.Tree.count(rest)
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(h20, i0), Nt.Mem.get(SoonCtx.h(ctx), i0), W.same.first(k, SoonCtx.h(ctx), i0, h20, i0, eh0)) : Waits(e, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), _, Nt.Mem.get(m20, i0));
        %Equal.sym(Nt.Wd, Nt.Mem.get(m20, i0), Nt.Mem.get(SoonCtx.m(ctx), i0), W.same.first(k, SoonCtx.m(ctx), i0, m20, i0, em0)) : Waits(e, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), _); w : Waits(e, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(h20, i0), Nt.Mem.get(m20, i0))),
        ih(h20, m20, W.same.rest(k, SoonCtx.h(ctx), i0, h20, i0, eh0), W.same.rest(k, SoonCtx.m(ctx), i0, m20, i0, em0))),
    +ctx => +_ => +_ => _ => _ => _ => su => +h20 => +m20 => _ => _ => su(SoonCtx.f(ctx), h20, m20),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(h2, m2, eh, em)

# words that are the same wait, and none of them has moved
def soon.same(q: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +e: {Hp.Mem.words(Sp.Tree.count(q), m, i) == Hp.Mem.words(Sp.Tree.count(q), h, i) : List<&2, Nt.Wd>}) -> Soon(q, Flags.no(Sp.Tree.count(q)), lo, hi, f, h, m, i):
  match q:
    case Sp.Tree.con{_, +rest}:
      +k = Sp.Tree.count(rest)
      (W.same.first(k, h, i, m, i, e), soon.same(rest, lo, hi, f, h, m, 1n+i, W.same.rest(k, h, i, m, i, e)))
    case Sp.Tree.nil{}: Unit{}
    case Sp.Tree.leaf{_}: Unit{}
    case Sp.Tree.cell{_, _, _}: Unit{}

def soon.app(q: Sp.Tree, es: List<&2, Bool>, +ks: Sp.Tree, +gs: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +b: Nat, +e: {Nat.add(Sp.Tree.count(q), i) == b : Nat}, s: Soon(q, es, lo, hi, f, h, m, i), g: Soon(ks, gs, lo, hi, f, h, m, b)) ->
  Soon(Li.Tree.app(q, ks), Flags.app(es, gs), lo, hi, f, h, m, i):
  soon.rec(SoonCtx, ctx => ctx, ctx => a => b0 => i0 => @+ks0: Sp.Tree -> @+gs0: List<&2, Bool> -> @+b1: Nat -> {Nat.add(Sp.Tree.count(a), i0) == b1 : Nat} -> Soon(ks0, gs0, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), b1) -> Soon(Li.Tree.app(a, ks0), Flags.app(b0, gs0), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), i0),
    +_ => +_ => +rest => +_ => +_ => +i0 => w => ih => _ => +ks0 => +gs0 => +b1 => +e0 => g0 =>
      (w, ih(ks0, gs0, b1, Equal.trans(Nat, Nat.add(Sp.Tree.count(rest), 1n+i0), 1n+Nat.add(Sp.Tree.count(rest), i0), b1, K.add.succ(Sp.Tree.count(rest), i0), e0), g0)),
    +ctx => +u => +i0 => ec => ea => _ => _ => +ks0 => +gs0 => +b1 => +e0 => g0 =>
      %Equal.sym(Sp.Tree, Li.Tree.app(u, ks0), ks0, ea(ks0)) : Soon(_, gs0, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), i0)
      %Equal.sym(Nat, i0, b1, (%ec : {Nat.add(_, i0) == b1 : Nat}; e0)) : Soon(ks0, gs0, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), _)
      g0,
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(ks, gs, b, e, g)

# the word c of them
def soon.at(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, le: Sp.Le(1n+c, Sp.Tree.count(q)), s: Soon(q, es, lo, hi, f, h, m, i)) -> Waits(Flags.at(es, c), lo, hi, f, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i))):
  soon.rec(SoonCtx, ctx => ctx, ctx => a => b0 => i0 => @c0: Nat -> Sp.Le(1n+c0, Sp.Tree.count(a)) -> Waits(Flags.at(b0, c0), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), Nat.add(c0, i0)), Nt.Mem.get(SoonCtx.m(ctx), Nat.add(c0, i0))),
    +ctx => +_ => +_ => +_ => +more => +i0 => w => ih => _ => \{Zero: _ => w; Succ: +p => le0 => (%K.add.succ(p, i0) : Waits(Flags.at(more, p), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), _), Nt.Mem.get(SoonCtx.m(ctx), _)); ih(p, le0))},
    +ctx => +u => +i0 => ec => _ => _ => _ => +c0 => le0 => K.ff(Waits(Flags.at(Nil{}, c0), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), Nat.add(c0, i0)), Nt.Mem.get(SoonCtx.m(ctx), Nat.add(c0, i0))), (%ec : Sp.Le(1n+c0, _); le0)),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(c, le)

# this word moves early
def soon.early(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +v: Nt.Wd, e: Early(lo, hi, f, Nt.Mem.get(h, Nat.add(c, i)), v), s: Soon(q, es, lo, hi, f, h, m, i)) ->
  Soon(q, Flags.set(es, c), lo, hi, f, h, Nt.Wds.set(m, Nat.add(c, i), v), i):
  soon.rec(SoonCtx, ctx => ctx, ctx => a => b0 => i0 => @c0: Nat -> @+v0: Nt.Wd -> Early(SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), Nat.add(c0, i0)), v0) -> Soon(a, Flags.set(b0, c0), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), Nt.Wds.set(SoonCtx.m(ctx), Nat.add(c0, i0), v0), i0),
    +ctx => +_ => +rest => +g => +more => +i0 => w => ih => t => \{Zero: +v0 => e0 =>
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(SoonCtx.m(ctx), i0, v0), i0), v0, M.get.same(SoonCtx.m(ctx), i0, v0)) : Early(SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), _); e0 : Early(SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), Nt.Mem.get(Nt.Wds.set(SoonCtx.m(ctx), i0, v0), i0))),
        soon.words(rest, more, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), 1n+i0, SoonCtx.h(ctx), Nt.Wds.set(SoonCtx.m(ctx), i0, v0), {==}, M.words.high(Sp.Tree.count(rest), SoonCtx.m(ctx), i0, v0, 1n+i0, K.le.refl(i0)), t));
      Succ: +p => +v0 => e0 =>
        +b = {1n+Nat.add(p, i0) : Nat}
        ((%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(SoonCtx.m(ctx), b, v0), i0), Nt.Mem.get(SoonCtx.m(ctx), i0), M.get.low([v0], SoonCtx.m(ctx), b, i0, L.le.up(p, i0))) : Waits(g, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), _); w : Waits(g, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), i0), Nt.Mem.get(Nt.Wds.set(SoonCtx.m(ctx), b, v0), i0))),
          (%K.add.succ(p, i0) : Soon(rest, Flags.set(more, p), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), Nt.Wds.set(SoonCtx.m(ctx), _, v0), 1n+i0);
            ih(p, v0, (%Equal.sym(Nat, Nat.add(p, 1n+i0), b, K.add.succ(p, i0)) : Early(SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), _), v0); e0 : Early(SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), Nt.Mem.get(SoonCtx.h(ctx), Nat.add(p, 1n+i0)), v0)))
            : Soon(rest, Flags.set(more, p), SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), Nt.Wds.set(SoonCtx.m(ctx), b, v0), 1n+i0)))},
    +ctx => +_ => +i0 => _ => _ => _ => su => +c0 => +v0 => _ => su(SoonCtx.f(ctx), SoonCtx.h(ctx), Nt.Wds.set(SoonCtx.m(ctx), Nat.add(c0, i0), v0)),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(c, v, e)

# Trees and flags
# ---------------

def holds.at(q: Sp.Tree, c: Nat, -h: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, +i: Nat, le: Sp.Le(1n+c, Sp.Tree.count(q)), g: Sp.Holds.list(q, h, new, old, i)) -> Sp.Holds(Tree.at(q, c), h, new, old, Nt.Mem.get(h, Nat.add(c, i))):
  match q c g:
    case Sp.Tree.con{_, _} 0n Tuple{x, _}: x
    case Sp.Tree.con{_, +rest} 1n+(+p) Tuple{_, t}:
      %K.add.succ(p, i) : Sp.Holds(Tree.at(rest, p), h, new, old, Nt.Mem.get(h, _))
      holds.at(rest, p, h, new, old, 1n+i, le, t)
    case Sp.Tree.nil{} +c0 _: K.ff(Sp.Holds(Sp.Tree.nil{}, h, new, old, Nt.Mem.get(h, Nat.add(c0, i))), le)
    case Sp.Tree.leaf{_} _ g0: match g0:
    case Sp.Tree.cell{_, _, _} _ g0: match g0:

def due.app.con(+x: Sp.Tree, +rest: Sp.Tree, e: Bool, +more: List<&2, Bool>, +ks0: Sp.Tree, +gs0: List<&2, Bool>,
  ih: Sp.Le(Due(Li.Tree.app(rest, ks0), Flags.app(more, gs0)), Nat.add(Due(rest, more), Due(ks0, gs0)))) ->
  Sp.Le(Due(Li.Tree.app(Sp.Tree.con{x, rest}, ks0), Flags.app(Con{e, more}, gs0)), Nat.add(Due(Sp.Tree.con{x, rest}, Con{e, more}), Due(ks0, gs0))):
  match e:
    case True{}: ih
    case False{}: L.lin([Sp.Tree.words(x), Due(Li.Tree.app(rest, ks0), Flags.app(more, gs0)), Due(rest, more), Due(ks0, gs0)], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}], (ih, Unit{}), {==})

# a list that comes after another one
def due.app(q: Sp.Tree, +ks: Sp.Tree, es: List<&2, Bool>, +gs: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, s: Soon(q, es, lo, hi, f, h, m, i)) -> Sp.Le(Due(Li.Tree.app(q, ks), Flags.app(es, gs)), Nat.add(Due(q, es), Due(ks, gs))):
  soon.rec(SoonCtx, ctx => ctx, _ => a => b0 => _ => @+ks0: Sp.Tree -> @+gs0: List<&2, Bool> -> Sp.Le(Due(Li.Tree.app(a, ks0), Flags.app(b0, gs0)), Nat.add(Due(a, b0), Due(ks0, gs0))),
    +_ => +x => +rest => +e => +more => +_ => _ => ih => _ => +ks0 => +gs0 => due.app.con(x, rest, e, more, ks0, gs0, ih(ks0, gs0)),
    +_ => +u => +_ => _ => ea => ed => _ => +ks0 => +gs0 =>
      %Equal.sym(Sp.Tree, Li.Tree.app(u, ks0), ks0, ea(ks0)) : Sp.Le(Due(_, gs0), Nat.add(Due(u, Nil{}), Due(ks0, gs0)))
      %Equal.sym(Nat, Due(u, Nil{}), 0n, ed) : Sp.Le(Due(ks0, gs0), Nat.add(_, Due(ks0, gs0)))
      K.le.refl(Due(ks0, gs0)),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(ks, gs)

def due.early.con(+ctx: SoonCtx, +y: Sp.Tree, +rest: Sp.Tree, e: Bool, +more: List<&2, Bool>, +i0: Nat, c0: Nat, +ks0: Sp.Tree, +x0: Sp.Tree,
  ex0: {Tree.at(Sp.Tree.con{y, rest}, c0) == x0 : Sp.Tree}, no0: {Flags.at(Con{e, more}, c0) == False{} : Bool},
  t: Soon(rest, more, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), 1n+i0),
  ih: @c1: Nat -> @+ks1: Sp.Tree -> @+x1: Sp.Tree -> {Tree.at(rest, c1) == x1 : Sp.Tree} -> {Flags.at(more, c1) == False{} : Bool} -> Sp.Le(Nat.add(Sp.Tree.words(x1), Due(Li.Tree.app(rest, ks1), Flags.set(Flags.app(more, Flags.no(Sp.Tree.count(ks1))), c1))), Nat.add(Due(rest, more), Sp.Tree.words(ks1)))) ->
  Sp.Le(Nat.add(Sp.Tree.words(x0), Due(Li.Tree.app(Sp.Tree.con{y, rest}, ks0), Flags.set(Flags.app(Con{e, more}, Flags.no(Sp.Tree.count(ks0))), c0))), Nat.add(Due(Sp.Tree.con{y, rest}, Con{e, more}), Sp.Tree.words(ks0))):
  match e c0:
    case False{} 0n:
      +gs = Flags.no(Sp.Tree.count(ks0))
      %ex0 : Sp.Le(Nat.add(Sp.Tree.words(_), Due(Li.Tree.app(rest, ks0), Flags.app(more, gs))), Nat.add(Nat.add(Sp.Tree.words(y), Due(rest, more)), Sp.Tree.words(ks0)))
      L.lin([Sp.Tree.words(y), Due(Li.Tree.app(rest, ks0), Flags.app(more, gs)), Due(rest, more), Due(ks0, gs), Sp.Tree.words(ks0)], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{4n}},
        [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (due.app(rest, ks0, more, gs, SoonCtx.lo(ctx), SoonCtx.hi(ctx), SoonCtx.f(ctx), SoonCtx.h(ctx), SoonCtx.m(ctx), 1n+i0, t), (due.no(ks0), Unit{})), {==})
    case True{} 0n:
      K.ft(Sp.Le(Nat.add(Sp.Tree.words(x0), Due(Li.Tree.app(rest, ks0), Flags.app(more, Flags.no(Sp.Tree.count(ks0))))), Nat.add(Due(rest, more), Sp.Tree.words(ks0))), no0)
    case True{} 1n+p:
      ih(p, ks0, x0, ex0, no0)
    case False{} 1n+(+p):
      L.lin([Sp.Tree.words(x0), Sp.Tree.words(y), Due(Li.Tree.app(rest, ks0), Flags.set(Flags.app(more, Flags.no(Sp.Tree.count(ks0))), p)), Due(rest, more), Sp.Tree.words(ks0)], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{4n}},
        [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}], (ih(p, ks0, x0, ex0, no0), Unit{}), {==})

# the cell of the word c moves early, and its own words ks wait from now on
def due.early(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +ks: Sp.Tree, +x: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, ex: {Tree.at(q, c) == x : Sp.Tree}, no: {Flags.at(es, c) == False{} : Bool}, s: Soon(q, es, lo, hi, f, h, m, i)) ->
  Sp.Le(Nat.add(Sp.Tree.words(x), Due(Li.Tree.app(q, ks), Flags.set(Flags.app(es, Flags.no(Sp.Tree.count(ks))), c))), Nat.add(Due(q, es), Sp.Tree.words(ks))):
  soon.rec(SoonCtx, ctx => ctx, _ => a => b0 => _ => @c0: Nat -> @+ks0: Sp.Tree -> @+x0: Sp.Tree -> {Tree.at(a, c0) == x0 : Sp.Tree} -> {Flags.at(b0, c0) == False{} : Bool} -> Sp.Le(Nat.add(Sp.Tree.words(x0), Due(Li.Tree.app(a, ks0), Flags.set(Flags.app(b0, Flags.no(Sp.Tree.count(ks0))), c0))), Nat.add(Due(a, b0), Sp.Tree.words(ks0))),
    +ctx => +y => +rest => +e => +more => +i0 => _ => ih => t => c0 => +ks0 => +x0 => ex0 => no0 => due.early.con(ctx, y, rest, e, more, i0, c0, ks0, x0, ex0, no0, t, ih),
    +_ => +u => +_ => _ => _ => _ => _ => +c0 => +ks0 => +x0 => _ => no0 => K.ft(Sp.Le(Nat.add(Sp.Tree.words(x0), Due(Li.Tree.app(u, ks0), Flags.set(Flags.no(Sp.Tree.count(ks0)), c0))), Nat.add(Due(u, Nil{}), Sp.Tree.words(ks0))), no0),
    SoonCtx{lo, hi, f, h, m}, q, es, i, s)(c, ks, x, ex, no)
