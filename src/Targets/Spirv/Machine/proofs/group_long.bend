import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../group.bend as G
import ./floats/root.bend as Rt
import ./group_ids.bend as Gi
import ./group_ok.bend as Go
import ./group_counted.bend as Cn
import ./took_need.bend as Nd
import ./took_lane.bend as Tl
import ./took_real.bend as Re

# The host gives a lane steps enough
# ==================================
#
# It gives 1 + t times the words of the module, for 1 + t turns.

def Len(ws: List<&2, U32>) -> Nat:
  List.length(&2, U32, ws)

# more than k pieces of 4096 words
def Long(k: Nat, ws: List<&2, U32>) -> Bool:
  match k ws:
    case _ Nil{}:
      False{}
    case 0n Con{_, _}:
      True{}
    case 1n+p Con{_, rest}:
      Long(p, List.drop(&2, U32, rest, 4095n))

def drop.ge(n: Nat, ws: List<&2, U32>, h: Li.Le(1n, Len(List.drop(&2, U32, ws, n)))) -> Li.Le(Nat.add(n, Len(List.drop(&2, U32, ws, n))), Len(ws)):
  match n ws:
    case 0n Nil{}:
      {==}
    case 0n Con{_, +rest}:
      K.le.refl(1n+Len(rest))
    case 1n+_ Nil{}:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+m Con{_, rest}:
      drop.ge(m, rest, h)

def long.con(+p: Nat, +rest: List<&2, U32>, +h: Li.Le(1n+Nat.mul(p, 4096n), Len(List.drop(&2, U32, rest, 4095n)))) -> Li.Le(4097n+Nat.mul(p, 4096n), 1n+Len(rest)):
  +d = Len(List.drop(&2, U32, rest, 4095n))
  Li.lin([Nat.mul(p, 4096n), d, Len(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{4095n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{4097n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, {==},
    (h, (drop.ge(4095n, rest, K.le.trans(1n, 1n+Nat.mul(p, 4096n), d, K.le.of_zero(Nat.mul(p, 4096n)), h)), {==})))

def long.le(k: Nat, ws: List<&2, U32>, h: {Long(k, ws) == True{} : Bool}) -> Li.Le(1n+Nat.mul(k, 4096n), Len(ws)):
  match k ws:
    case 0n Nil{}:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+p Nil{}:
      K.ff(Li.Le(1n+Nat.mul(1n+p, 4096n), 0n), h)
    case 0n Con{_, rest}:
      K.le.of_zero(Len(rest))
    case 1n++p Con{_, +rest}:
      long.con(p, rest, long.le(p, List.drop(&2, U32, rest, 4095n), h))

# the words are a parameter, so that nobody computes them
def words.of(+ws: List<&2, U32>, h: {Long(20n, ws) == True{} : Bool}) -> Li.Le(81921n, List.length(&2, U32, ws)):
  long.le(20n, ws, h)

def group(-u: Unit) -> {Long(20n, G.Group.words()) == True{} : Bool}:
  {==}

# LEMMA: the module has more than 81,920 words
def words() -> Li.Le(81921n, List.length(&2, U32, G.Group.words())):
  words.of(G.Group.words(), group(Unit{}))

# The steps
# ---------

# for t turns after the first one: what the first one takes, and as much for each other as it and the parking take
def by.turns(+g: Nd.Weights, +t: Nat, +w: Nat, +one: Li.Le(Cn.Bound(Tl.Steps(g, 0n)), w), +each: Li.Le(Nat.add(Nd.Wt(g), Nd.Parks(g)), w)) -> Li.Le(Cn.Bound(Tl.Steps(g, t)), Nat.mul(1n+t, w)):
  +a = Nd.Wt(g)
  +p = Nd.Parks(g)
  +m = {Rt.mul.mono.l(t, Nat.add(a, p), w, each) : Li.Le(Nat.mul(t, Nat.add(a, p)), Nat.mul(t, w))}
  +m2 = {(%Li.mul.add.r(t, a, p) : Li.Le(_, Nat.mul(t, w)); m) : Li.Le(Nat.add(Nat.mul(t, a), Nat.mul(t, p)), Nat.mul(t, w))}
  Li.lin([Nat.mul(8n, Nd.Wb(g)), Nd.Wd(g), Nd.Wr(g), a, Nat.mul(t, a), Nat.mul(t, p), w, Nat.mul(t, w)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{3n}}, Li.Ex.k{0n}}}}}}}}}}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{7n}}],
    Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{1884n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{47601n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}}}}}}}}},
    Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, {==}, (one, (m2, {==})))

def first() -> Li.Le(Cn.Bound(Tl.Steps(Re.Real(), 0n)), 81921n):
  {==}

def other() -> Li.Le(Nat.add(Nd.Wt(Re.Real()), Nd.Parks(Re.Real())), 81921n):
  {==}

# LAW: the steps that the host gives are enough, for each number of turns
def enough(+t: Nat, +w: Nat, +h: Li.Le(81921n, w)) -> Li.Le(Cn.Bound(Tl.Steps(Re.Real(), t)), Nat.mul(1n+t, w)):
  by.turns(Re.Real(), t, w, K.le.trans(Cn.Bound(Tl.Steps(Re.Real(), 0n)), 81921n, w, first(), h), K.le.trans(Nat.add(Nd.Wt(Re.Real()), Nd.Parks(Re.Real())), 81921n, w, other(), h))
