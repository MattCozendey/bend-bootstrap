# collector: ranges of words, and what they have become
# =====================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm

def Wds.app(xs: List<&2, Nt.Wd>, ys: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  K.app(Nt.Wd, xs, ys)

# Ranges
# ------

# the same words at two places: the first one, and the others
def same.first(+p: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +n: List<&2, Nt.Wd>, +b: Nat, h: {Hp.Mem.words(1n+p, n, b) == Hp.Mem.words(1n+p, m, a) : List<&2, Nt.Wd>}) -> {Nt.Mem.get(n, b) == Nt.Mem.get(m, a) : Nt.Wd}:
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+p, n, b), Hp.Mem.words(1n+p, m, a), h)

def same.rest(+p: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +n: List<&2, Nt.Wd>, +b: Nat, h: {Hp.Mem.words(1n+p, n, b) == Hp.Mem.words(1n+p, m, a) : List<&2, Nt.Wd>}) ->
  {Hp.Mem.words(p, n, 1n+b) == Hp.Mem.words(p, m, 1n+a) : List<&2, Nt.Wd>}:
  Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, n, b), Hp.Mem.words(1n+p, m, a), h)

# j words, then k words
def words.app(j: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +a: Nat) -> {Hp.Mem.words(Nat.add(j, k), m, a) == Wds.app(Hp.Mem.words(j, m, a), Hp.Mem.words(k, m, Nat.add(j, a))) : List<&2, Nt.Wd>}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      %K.add.succ(p, a) : {Con{Nt.Mem.get(m, a), Hp.Mem.words(Nat.add(p, k), m, 1n+a)} == Con{Nt.Mem.get(m, a), Wds.app(Hp.Mem.words(p, m, 1n+a), Hp.Mem.words(k, m, _))} : List<&2, Nt.Wd>}
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Con{Nt.Mem.get(m, a), ws}, Hp.Mem.words(Nat.add(p, k), m, 1n+a), Wds.app(Hp.Mem.words(p, m, 1n+a), Hp.Mem.words(k, m, Nat.add(p, 1n+a))),
        words.app(p, k, m, 1n+a))

# two ranges that are the same make one
def same.app(+j: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, g: {Hp.Mem.words(j, n, a) == Hp.Mem.words(j, m, a) : List<&2, Nt.Wd>},
  h: {Hp.Mem.words(k, n, Nat.add(j, a)) == Hp.Mem.words(k, m, Nat.add(j, a)) : List<&2, Nt.Wd>}) -> {Hp.Mem.words(Nat.add(j, k), n, a) == Hp.Mem.words(Nat.add(j, k), m, a) : List<&2, Nt.Wd>}:
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(Nat.add(j, k), n, a), Wds.app(Hp.Mem.words(j, n, a), Hp.Mem.words(k, n, Nat.add(j, a))), words.app(j, k, n, a)) : {_ == Hp.Mem.words(Nat.add(j, k), m, a) : List<&2, Nt.Wd>}
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(Nat.add(j, k), m, a), Wds.app(Hp.Mem.words(j, m, a), Hp.Mem.words(k, m, Nat.add(j, a))), words.app(j, k, m, a)) :
    {Wds.app(Hp.Mem.words(j, n, a), Hp.Mem.words(k, n, Nat.add(j, a))) == _ : List<&2, Nt.Wd>}
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(j, n, a), Hp.Mem.words(j, m, a), g) : {Wds.app(_, Hp.Mem.words(k, n, Nat.add(j, a))) == Wds.app(Hp.Mem.words(j, m, a), Hp.Mem.words(k, m, Nat.add(j, a))) : List<&2, Nt.Wd>}
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, n, Nat.add(j, a)), Hp.Mem.words(k, m, Nat.add(j, a)), h) : {Wds.app(Hp.Mem.words(j, m, a), _) == Wds.app(Hp.Mem.words(j, m, a), Hp.Mem.words(k, m, Nat.add(j, a))) : List<&2, Nt.Wd>}
  {==}

# Words that have become others
# -----------------------------

# the ranges may be elsewhere, when their words are the same
def moves.words(n: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +h2: List<&2, Nt.Wd>, +a2: Nat, +m2: List<&2, Nt.Wd>, +b2: Nat,
  +eh: {Hp.Mem.words(n, h2, a2) == Hp.Mem.words(n, h, a) : List<&2, Nt.Wd>}, +em: {Hp.Mem.words(n, m2, b2) == Hp.Mem.words(n, m, b) : List<&2, Nt.Wd>}, mv: Sm.Moves(n, lo, hi, f, h, a, m, b)) -> Sm.Moves(n, lo, hi, f, h2, a2, m2, b2):
  match n mv:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, ws}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(h2, a2), Nt.Mem.get(h, a), same.first(p, h, a, h2, a2, eh)) : Sm.Moved(lo, hi, f, _, Nt.Mem.get(m2, b2));
        %Equal.sym(Nt.Wd, Nt.Mem.get(m2, b2), Nt.Mem.get(m, b), same.first(p, m, b, m2, b2, em)) : Sm.Moved(lo, hi, f, Nt.Mem.get(h, a), _); w : Sm.Moved(lo, hi, f, Nt.Mem.get(h2, a2), Nt.Mem.get(m2, b2))),
        moves.words(p, lo, hi, f, h, 1n+a, m, 1n+b, h2, 1n+a2, m2, 1n+b2, same.rest(p, h, a, h2, a2, eh), same.rest(p, m, b, m2, b2, em), ws))

# one word more
def moves.snoc(n: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat, mv: Sm.Moves(n, lo, hi, f, h, a, m, b),
  w: Sm.Moved(lo, hi, f, Nt.Mem.get(h, Nat.add(n, a)), Nt.Mem.get(m, Nat.add(n, b)))) -> Sm.Moves(1n+n, lo, hi, f, h, a, m, b):
  match n mv:
    case 0n _:
      (w, Unit{})
    case 1n+(+p) Tuple{v, vs}:
      (v, moves.snoc(p, lo, hi, f, h, 1n+a, m, 1n+b, vs,
        (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Sm.Moved(lo, hi, f, Nt.Mem.get(h, _), Nt.Mem.get(m, Nat.add(p, 1n+b)));
         %Equal.sym(Nat, Nat.add(p, 1n+b), 1n+Nat.add(p, b), K.add.succ(p, b)) : Sm.Moved(lo, hi, f, Nt.Mem.get(h, 1n+Nat.add(p, a)), Nt.Mem.get(m, _)); w
          : Sm.Moved(lo, hi, f, Nt.Mem.get(h, Nat.add(p, 1n+a)), Nt.Mem.get(m, Nat.add(p, 1n+b))))))

# the first k of them
def moves.take(n: Nat, k: Nat, -lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, -m: List<&2, Nt.Wd>, -b: Nat, le: Sp.Le(k, n), mv: Sm.Moves(n, lo, hi, f, h, a, m, b)) -> Sm.Moves(k, lo, hi, f, h, a, m, b):
  match n k mv:
    case _ 0n _:
      Unit{}
    case 0n 1n+(+q) _:
      K.ff(Sm.Moves(1n+q, lo, hi, f, h, a, m, b), le)
    case 1n+p 1n+q Tuple{v, vs}:
      (v, moves.take(p, q, lo, hi, f, h, 1n+a, m, 1n+b, le, vs))

# k of them, after c others
def moves.part(n: Nat, c: Nat, +k: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat, le: Sp.Le(Nat.add(c, k), n), mv: Sm.Moves(n, lo, hi, f, h, a, m, b)) ->
  Sm.Moves(k, lo, hi, f, h, Nat.add(c, a), m, Nat.add(c, b)):
  match n c mv:
    case +n0 0n mv0:
      moves.take(n0, k, lo, hi, f, h, a, m, b, le, mv0)
    case 0n 1n+(+q) _:
      K.ff(Sm.Moves(k, lo, hi, f, h, Nat.add(1n+q, a), m, Nat.add(1n+q, b)), le)
    case 1n+(+p) 1n+(+q) Tuple{_, vs}:
      %K.add.succ(q, a) : Sm.Moves(k, lo, hi, f, h, _, m, 1n+Nat.add(q, b))
      %K.add.succ(q, b) : Sm.Moves(k, lo, hi, f, h, Nat.add(q, 1n+a), m, _)
      moves.part(p, q, k, lo, hi, f, h, 1n+a, m, 1n+b, le, vs)
