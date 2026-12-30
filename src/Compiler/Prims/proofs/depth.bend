# Prims: the depth is enough
# ==========================
#
# Each primitive has a rank: more than those of the defs that it calls. A check
# that is as deep as the ranks say does not change when it goes deeper.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ../../../Book/Same/proof.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F
import ./sound.bend as So

def le(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _:
      True{}
    case 1n+_ 0n:
      False{}
    case 1n+x 1n+y:
      le(x, y)

def le.trans(a: Nat, b: Nat, c: Nat, +h: {le(a, b) == True{} : Bool}, +g: {le(b, c) == True{} : Bool}) -> {le(a, c) == True{} : Bool}:
  match a b c:
    case 0n +b0 +c0:
      {==}
    case 1n++x 0n +c0:
      K.ff({le(1n+x, c0) == True{} : Bool}, h)
    case 1n++x 1n++y 0n:
      K.ff({False{} == True{} : Bool}, g)
    case 1n++x 1n++y 1n++z:
      le.trans(x, y, z, h, g)

# the ranks of ps are at most n
def ranks(ps: List<&2, Pm.Prim>, +n: Nat) -> Bool:
  match ps n:
    case Nil{} _:
      True{}
    case Con{_, _} 0n:
      False{}
    case Con{p, rest} 1n++m:
      Pm.Bool.all(le(I.depth(p), m), u => ranks(rest, 1n+m))

def ranks.up(ps: List<&2, Pm.Prim>, +a: Nat, +b: Nat, +h: {ranks(ps, a) == True{} : Bool}, +g: {le(a, b) == True{} : Bool}) -> {ranks(ps, b) == True{} : Bool}:
  match ps a b:
    case Nil{} +a0 +b0:
      {==}
    case Con{+p, +rest} 0n +b0:
      K.ff({ranks(Con{p, rest}, b0) == True{} : Bool}, h)
    case Con{+p, +rest} 1n++x 0n:
      K.ff({False{} == True{} : Bool}, g)
    case Con{+p, +rest} 1n++x 1n++y:
      +h1 = S.then.l(le(I.depth(p), x), u => ranks(rest, 1n+x), h)
      +h2 = S.then.r(le(I.depth(p), x), u => ranks(rest, 1n+x), h)
      %Equal.sym(Bool, le(I.depth(p), y), True{}, le.trans(I.depth(p), x, y, h1, g)) : {Pm.Bool.all(_, u => ranks(rest, 1n+y)) == True{} : Bool}
      ranks.up(rest, 1n+x, 1n+y, h2, g)

def us.depth.at(-p: Pm.Prim, a: I.At<p>) -> {ranks(G.us(p), I.depth(p)) == True{} : Bool}:
  match a:
    case I.At{+n, _, +e}:
      %e : {ranks(G.us(_), I.depth(p)) == True{} : Bool}
      %e : {ranks(G.us(I.nth(I.all(), n)), I.depth(_)) == True{} : Bool}
      I.nth.all(+x => ranks(G.us(x), I.depth(x)), I.all(), n, {==}, {==})

def us.depth(p: Pm.Prim) -> {ranks(G.us(p), I.depth(p)) == True{} : Bool}:
  us.depth.at(p, I.prim.at(p))

def us.flt(f: Pm.Flt) -> {ranks(G.us(Pm.Prim.flt{f}), I.flt.depth(f)) == True{} : Bool}:
  us.depth(Pm.Prim.flt{f})

def depth.top(p: Pm.Prim) -> {le(I.depth(p), Pm.Prims.depth()) == True{} : Bool}:
  I.prim.all(+x => le(I.depth(x), Pm.Prims.depth()), p, {==}, {==})

def top.flt(f: Pm.Flt) -> {le(I.flt.depth(f), Pm.Prims.depth()) == True{} : Bool}:
  depth.top(Pm.Prim.flt{f})

def us.ranks(+p: Pm.Prim, +n: Nat, h: {le(I.depth(p), n) == True{} : Bool}) -> {ranks(G.us(p), n) == True{} : Bool}:
  ranks.up(G.us(p), I.depth(p), n, us.depth(p), h)

# Answers that are the same
# -------------------------

def is.same.if(b: Bool, +q: Pm.Prim, +p: Pm.Prim, -us: List<&2, Pm.Prim>, -es: List<&2, List<&2, Word(8n)>>, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool,
  hb: {Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)) == b : Bool}, hu: {us == G.us(q) : List<&2, Pm.Prim>}, ih: @+e: {us == G.us(p) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Bool.all(b, u => ga(us, es)) == Pm.Bool.all(b, u => gb(us, es)) : Bool}:
  match b:
    case True{}:
      ih((%I.id.inj(q, p, S.nat.eq(Pm.Prim.id(q), Pm.Prim.id(p), hb)) : {us == G.us(_) : List<&2, Pm.Prim>}; hu))
    case False{}:
      {==}

# the answer whether f is p is the same with ga and with gb, when they say the
# same of the defs that f calls. R: what is known of the names of these defs
def is.same(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Us(f), hr: R(So.calls(f)), ih: @+us: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> R(es) -> @+e: {us == G.us(p) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Fit.is(f, p, ga) == Pm.Fit.is(f, p, gb) : Bool}:
  match f:
    case None{}:
      {==}
    case Some{Pm.Fit{+q, +us, +es}}:
      is.same.if(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), q, p, us, es, ga, gb, {==}, hf, e => ih(us, es, hr, e))

def all.same(-a: Bool, -b: Bool, -c: Bool, -d: Bool, h: {a == b : Bool}, g: {c == d : Bool}) -> {Pm.Bool.all(a, u => c) == Pm.Bool.all(b, u => d) : Bool}:
  %h : {Pm.Bool.all(a, u => c) == Pm.Bool.all(_, u => d) : Bool}
  %g : {Pm.Bool.all(a, u => c) == Pm.Bool.all(a, u => _) : Bool}
  {==}

def ranks.of(-us: List<&2, Pm.Prim>, -p: Pm.Prim, -n: Nat, h: {ranks(G.us(p), n) == True{} : Bool}, e: {us == G.us(p) : List<&2, Pm.Prim>}) -> {ranks(us, n) == True{} : Bool}:
  %Equal.sym(List<&2, Pm.Prim>, us, G.us(p), e) : {ranks(_, n) == True{} : Bool}
  h

# two depths that are enough give the same answer
def fuel(+px: List<&2, Word(8n)>, n: Nat, m: Nat, +t: Nm.Trie<Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +hn: {ranks(ps, n) == True{} : Bool}, +hm: {ranks(ps, m) == True{} : Bool}) ->
  {Pm.Prims.are(px, n, t, ps, cs) == Pm.Prims.are(px, m, t, ps, cs) : Bool}:
  match n m ps cs:
    case 0n 0n +ps0 +cs0:
      {==}
    case 0n 1n++y Nil{} Nil{}:
      {==}
    case 0n 1n++y Nil{} Con{+c, +cs2}:
      {==}
    case 0n 1n++y Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(px, 0n, t, Con{p, ps2}, cs0) == Pm.Prims.are(px, 1n+y, t, Con{p, ps2}, cs0) : Bool}, hn)
    case 1n++x 0n Nil{} Nil{}:
      {==}
    case 1n++x 0n Nil{} Con{+c, +cs2}:
      {==}
    case 1n++x 0n Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(px, 1n+x, t, Con{p, ps2}, cs0) == Pm.Prims.are(px, 0n, t, Con{p, ps2}, cs0) : Bool}, hm)
    case 1n++x 1n++y Nil{} Nil{}:
      {==}
    case 1n++x 1n++y Nil{} Con{+c, +cs2}:
      {==}
    case 1n++x 1n++y Con{+p, +ps2} Nil{}:
      {==}
    case 1n++x 1n++y Con{+p, +ps2} Con{+c, +cs2}:
      +dx = le(I.depth(p), x)
      +dy = le(I.depth(p), y)
      +rx = us.ranks(p, x, S.then.l(dx, u => ranks(ps2, 1n+x), hn))
      +ry = us.ranks(p, y, S.then.l(dy, u => ranks(ps2, 1n+y), hm))
      all.same(Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, x, t, vs, es)), Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, y, t, vs, es)), Pm.Prims.are(px, 1n+x, t, ps2, cs2), Pm.Prims.are(px, 1n+y, t, ps2, cs2),
        is.same(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, x, t, vs, es), vs => es => Pm.Prims.are(px, y, t, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Unit, F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), Unit{},
          vs => es => r => e => fuel(px, x, y, t, vs, es, ranks.of(vs, p, x, rx, e), ranks.of(vs, p, y, ry, e))),
        fuel(px, 1n+x, 1n+y, t, ps2, cs2, S.then.r(dx, u => ranks(ps2, 1n+x), hn), S.then.r(dy, u => ranks(ps2, 1n+y), hm)))
