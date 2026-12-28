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

def soon.put(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, Nt.Mem.put(vs, f, z), h, m, i):
  match q es s:
    case Sp.Tree.con{_, rest} Con{+e, more} Tuple{w, t}:
      (waits.put(e, lo, hi, f, Nt.Mem.get(h, i), Nt.Mem.get(m, i), vs, z, le, w), soon.put(rest, more, lo, hi, f, h, m, 1n+i, vs, z, le, t))
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.leaf{_} Nil{} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} Nil{} _:
      Unit{}
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g:
      match g:

def soon.set(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +c: Nat, +u: Nt.Wd, +k: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, Nt.Wds.set(f, c, u), h, m, i):
  match q es s:
    case Sp.Tree.con{_, rest} Con{+e, more} Tuple{w, t}:
      (waits.set(e, lo, hi, f, Nt.Mem.get(h, i), Nt.Mem.get(m, i), c, u, k, w), soon.set(rest, more, lo, hi, f, h, m, 1n+i, c, u, k, t))
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.leaf{_} Nil{} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} Nil{} _:
      Unit{}
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g:
      match g:

# the words may be in other memories
def soon.words(q: Sp.Tree, es: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +h2: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>,
  +eh: {Hp.Mem.words(Sp.Tree.count(q), h2, i) == Hp.Mem.words(Sp.Tree.count(q), h, i) : List<&2, Nt.Wd>}, +em: {Hp.Mem.words(Sp.Tree.count(q), m2, i) == Hp.Mem.words(Sp.Tree.count(q), m, i) : List<&2, Nt.Wd>}, s: Soon(q, es, lo, hi, f, h, m, i)) -> Soon(q, es, lo, hi, f, h2, m2, i):
  match q es s:
    case Sp.Tree.con{_, +rest} Con{+e, more} Tuple{w, t}:
      +k = Sp.Tree.count(rest)
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(h2, i), Nt.Mem.get(h, i), W.same.first(k, h, i, h2, i, eh)) : Waits(e, lo, hi, f, _, Nt.Mem.get(m2, i));
        %Equal.sym(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m, i), W.same.first(k, m, i, m2, i, em)) : Waits(e, lo, hi, f, Nt.Mem.get(h, i), _); w : Waits(e, lo, hi, f, Nt.Mem.get(h2, i), Nt.Mem.get(m2, i))),
        soon.words(rest, more, lo, hi, f, h, m, 1n+i, h2, m2, W.same.rest(k, h, i, h2, i, eh), W.same.rest(k, m, i, m2, i, em), t))
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.leaf{_} Nil{} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} Nil{} _:
      Unit{}
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g:
      match g:

# words that are the same wait, and none of them has moved
def soon.same(q: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +e: {Hp.Mem.words(Sp.Tree.count(q), m, i) == Hp.Mem.words(Sp.Tree.count(q), h, i) : List<&2, Nt.Wd>}) -> Soon(q, Flags.no(Sp.Tree.count(q)), lo, hi, f, h, m, i):
  match q:
    case Sp.Tree.con{_, +rest}:
      +k = Sp.Tree.count(rest)
      (W.same.first(k, h, i, m, i, e), soon.same(rest, lo, hi, f, h, m, 1n+i, W.same.rest(k, h, i, m, i, e)))
    case Sp.Tree.nil{}:
      Unit{}
    case Sp.Tree.leaf{_}:
      Unit{}
    case Sp.Tree.cell{_, _, _}:
      Unit{}

def soon.app(q: Sp.Tree, es: List<&2, Bool>, +ks: Sp.Tree, +gs: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +b: Nat, +e: {Nat.add(Sp.Tree.count(q), i) == b : Nat}, s: Soon(q, es, lo, hi, f, h, m, i), g: Soon(ks, gs, lo, hi, f, h, m, b)) ->
  Soon(Li.Tree.app(q, ks), Flags.app(es, gs), lo, hi, f, h, m, i):
  match q es s:
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{w, t}:
      (w, soon.app(rest, more, ks, gs, lo, hi, f, h, m, 1n+i, b, Equal.trans(Nat, Nat.add(Sp.Tree.count(rest), 1n+i), 1n+Nat.add(Sp.Tree.count(rest), i), b, K.add.succ(Sp.Tree.count(rest), i), e), t, g))
    case Sp.Tree.nil{} Nil{} _:
      (%Equal.sym(Nat, i, b, e) : Soon(ks, gs, lo, hi, f, h, m, _); g : Soon(ks, gs, lo, hi, f, h, m, i))
    case Sp.Tree.leaf{_} Nil{} _:
      (%Equal.sym(Nat, i, b, e) : Soon(ks, gs, lo, hi, f, h, m, _); g : Soon(ks, gs, lo, hi, f, h, m, i))
    case Sp.Tree.cell{_, _, _} Nil{} _:
      (%Equal.sym(Nat, i, b, e) : Soon(ks, gs, lo, hi, f, h, m, _); g : Soon(ks, gs, lo, hi, f, h, m, i))
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g:
      match g:

# the word c of them
def soon.at(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, le: Sp.Le(1n+c, Sp.Tree.count(q)), s: Soon(q, es, lo, hi, f, h, m, i)) -> Waits(Flags.at(es, c), lo, hi, f, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i))):
  match q es c s:
    case Sp.Tree.con{_, _} Con{_, _} 0n Tuple{w, _}:
      w
    case Sp.Tree.con{_, rest} Con{_, +more} 1n+(+p) Tuple{_, t}:
      %K.add.succ(p, i) : Waits(Flags.at(more, p), lo, hi, f, Nt.Mem.get(h, _), Nt.Mem.get(m, _))
      soon.at(rest, more, p, lo, hi, f, h, m, 1n+i, le, t)
    case Sp.Tree.nil{} Nil{} +c0 _:
      K.ff(Waits(Flags.at(Nil{}, c0), lo, hi, f, Nt.Mem.get(h, Nat.add(c0, i)), Nt.Mem.get(m, Nat.add(c0, i))), le)
    case Sp.Tree.leaf{_} Nil{} +c0 _:
      K.ff(Waits(Flags.at(Nil{}, c0), lo, hi, f, Nt.Mem.get(h, Nat.add(c0, i)), Nt.Mem.get(m, Nat.add(c0, i))), le)
    case Sp.Tree.cell{_, _, _} Nil{} +c0 _:
      K.ff(Waits(Flags.at(Nil{}, c0), lo, hi, f, Nt.Mem.get(h, Nat.add(c0, i)), Nt.Mem.get(m, Nat.add(c0, i))), le)
    case Sp.Tree.con{_, _} Nil{} _ g:
      match g:
    case Sp.Tree.nil{} Con{_, _} _ g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} _ g:
      match g:

# this word moves early
def soon.early(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, +v: Nt.Wd, e: Early(lo, hi, f, Nt.Mem.get(h, Nat.add(c, i)), v), s: Soon(q, es, lo, hi, f, h, m, i)) ->
  Soon(q, Flags.set(es, c), lo, hi, f, h, Nt.Wds.set(m, Nat.add(c, i), v), i):
  match q es c s:
    case Sp.Tree.con{_, +rest} Con{_, +more} 0n Tuple{_, t}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, i, v), i), v, M.get.same(m, i, v)) : Early(lo, hi, f, Nt.Mem.get(h, i), _); e : Early(lo, hi, f, Nt.Mem.get(h, i), Nt.Mem.get(Nt.Wds.set(m, i, v), i))),
        soon.words(rest, more, lo, hi, f, h, m, 1n+i, h, Nt.Wds.set(m, i, v), {==}, M.words.high(Sp.Tree.count(rest), m, i, v, 1n+i, K.le.refl(i)), t))
    case Sp.Tree.con{_, +rest} Con{+g, +more} 1n+(+p) Tuple{w, t}:
      +b = {1n+Nat.add(p, i) : Nat}
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, v), i), Nt.Mem.get(m, i), M.get.low([v], m, b, i, L.le.up(p, i))) : Waits(g, lo, hi, f, Nt.Mem.get(h, i), _); w : Waits(g, lo, hi, f, Nt.Mem.get(h, i), Nt.Mem.get(Nt.Wds.set(m, b, v), i))),
        (%K.add.succ(p, i) : Soon(rest, Flags.set(more, p), lo, hi, f, h, Nt.Wds.set(m, _, v), 1n+i);
          soon.early(rest, more, p, lo, hi, f, h, m, 1n+i, v, (%Equal.sym(Nat, Nat.add(p, 1n+i), b, K.add.succ(p, i)) : Early(lo, hi, f, Nt.Mem.get(h, _), v); e : Early(lo, hi, f, Nt.Mem.get(h, Nat.add(p, 1n+i)), v)), t)
          : Soon(rest, Flags.set(more, p), lo, hi, f, h, Nt.Wds.set(m, b, v), 1n+i)))
    case Sp.Tree.nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.leaf{_} Nil{} _ _:
      Unit{}
    case Sp.Tree.cell{_, _, _} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{_, _} Nil{} _ g:
      match g:
    case Sp.Tree.nil{} Con{_, _} _ g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} _ g:
      match g:

# Trees and flags
# ---------------

def holds.at(q: Sp.Tree, c: Nat, -h: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, +i: Nat, le: Sp.Le(1n+c, Sp.Tree.count(q)), g: Sp.Holds.list(q, h, new, old, i)) -> Sp.Holds(Tree.at(q, c), h, new, old, Nt.Mem.get(h, Nat.add(c, i))):
  match q c g:
    case Sp.Tree.con{_, _} 0n Tuple{x, _}:
      x
    case Sp.Tree.con{_, +rest} 1n+(+p) Tuple{_, t}:
      %K.add.succ(p, i) : Sp.Holds(Tree.at(rest, p), h, new, old, Nt.Mem.get(h, _))
      holds.at(rest, p, h, new, old, 1n+i, le, t)
    case Sp.Tree.nil{} +c0 _:
      K.ff(Sp.Holds(Sp.Tree.nil{}, h, new, old, Nt.Mem.get(h, Nat.add(c0, i))), le)
    case Sp.Tree.leaf{_} _ g0:
      match g0:
    case Sp.Tree.cell{_, _, _} _ g0:
      match g0:

# a list that comes after another one
def due.app(q: Sp.Tree, +ks: Sp.Tree, es: List<&2, Bool>, +gs: List<&2, Bool>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, s: Soon(q, es, lo, hi, f, h, m, i)) -> Sp.Le(Due(Li.Tree.app(q, ks), Flags.app(es, gs)), Nat.add(Due(q, es), Due(ks, gs))):
  match q es s:
    case Sp.Tree.con{_, rest} Con{True{}, more} Tuple{_, t}:
      due.app(rest, ks, more, gs, lo, hi, f, h, m, 1n+i, t)
    case Sp.Tree.con{+x, +rest} Con{False{}, +more} Tuple{_, t}:
      L.lin([Sp.Tree.words(x), Due(Li.Tree.app(rest, ks), Flags.app(more, gs)), Due(rest, more), Due(ks, gs)], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}], (due.app(rest, ks, more, gs, lo, hi, f, h, m, 1n+i, t), Unit{}), {==})
    case Sp.Tree.nil{} Nil{} _:
      K.le.refl(Due(ks, gs))
    case Sp.Tree.leaf{_} Nil{} _:
      K.le.refl(Due(ks, gs))
    case Sp.Tree.cell{_, _, _} Nil{} _:
      K.le.refl(Due(ks, gs))
    case Sp.Tree.con{_, _} Nil{} g:
      match g:
    case Sp.Tree.nil{} Con{_, _} g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} g:
      match g:
# the cell of the word c moves early, and its own words ks wait from now on
def due.early(q: Sp.Tree, es: List<&2, Bool>, c: Nat, +ks: Sp.Tree, +x: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +i: Nat, ex: {Tree.at(q, c) == x : Sp.Tree}, no: {Flags.at(es, c) == False{} : Bool}, s: Soon(q, es, lo, hi, f, h, m, i)) ->
  Sp.Le(Nat.add(Sp.Tree.words(x), Due(Li.Tree.app(q, ks), Flags.set(Flags.app(es, Flags.no(Sp.Tree.count(ks))), c))), Nat.add(Due(q, es), Sp.Tree.words(ks))):
  match q es c s:
    case Sp.Tree.con{+y, +rest} Con{False{}, +more} 0n Tuple{_, t}:
      +gs = Flags.no(Sp.Tree.count(ks))
      %ex : Sp.Le(Nat.add(Sp.Tree.words(_), Due(Li.Tree.app(rest, ks), Flags.app(more, gs))), Nat.add(Nat.add(Sp.Tree.words(y), Due(rest, more)), Sp.Tree.words(ks)))
      L.lin([Sp.Tree.words(y), Due(Li.Tree.app(rest, ks), Flags.app(more, gs)), Due(rest, more), Due(ks, gs), Sp.Tree.words(ks)], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{4n}},
        [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (due.app(rest, ks, more, gs, lo, hi, f, h, m, 1n+i, t), (due.no(ks), Unit{})), {==})
    case Sp.Tree.con{+y, +rest} Con{True{}, +more} 0n _:
      K.ft(Sp.Le(Nat.add(Sp.Tree.words(x), Due(Li.Tree.app(rest, ks), Flags.app(more, Flags.no(Sp.Tree.count(ks))))), Nat.add(Due(rest, more), Sp.Tree.words(ks))), no)
    case Sp.Tree.con{_, rest} Con{True{}, more} 1n+p Tuple{_, t}:
      due.early(rest, more, p, ks, x, lo, hi, f, h, m, 1n+i, ex, no, t)
    case Sp.Tree.con{+y, +rest} Con{False{}, +more} 1n+(+p) Tuple{_, t}:
      L.lin([Sp.Tree.words(x), Sp.Tree.words(y), Due(Li.Tree.app(rest, ks), Flags.set(Flags.app(more, Flags.no(Sp.Tree.count(ks))), p)), Due(rest, more), Sp.Tree.words(ks)], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{4n}},
        [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}], (due.early(rest, more, p, ks, x, lo, hi, f, h, m, 1n+i, ex, no, t), Unit{}), {==})
    case Sp.Tree.nil{} Nil{} +c0 _:
      K.ft(Sp.Le(Nat.add(Sp.Tree.words(x), Due(ks, Flags.set(Flags.no(Sp.Tree.count(ks)), c0))), Sp.Tree.words(ks)), no)
    case Sp.Tree.leaf{_} Nil{} +c0 _:
      K.ft(Sp.Le(Nat.add(Sp.Tree.words(x), Due(ks, Flags.set(Flags.no(Sp.Tree.count(ks)), c0))), Sp.Tree.words(ks)), no)
    case Sp.Tree.cell{_, _, _} Nil{} +c0 _:
      K.ft(Sp.Le(Nat.add(Sp.Tree.words(x), Due(ks, Flags.set(Flags.no(Sp.Tree.count(ks)), c0))), Sp.Tree.words(ks)), no)
    case Sp.Tree.con{_, _} Nil{} _ g:
      match g:
    case Sp.Tree.nil{} Con{_, _} _ g:
      match g:
    case Sp.Tree.leaf{_} Con{_, _} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} Con{_, _} _ g:
      match g:
