# Prims: a Ren on names
# =====================
#
# A Ren whose names are apart is a swap: it tells names apart as they were, it
# undoes itself, and it keeps each label of Ren.kept.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../impl.bend as Pm
import ./kit.bend as K
import ../../../Book/Same/proof.bend as S

def Ok(-r: Pm.Ren) -> Data:
  {Pm.Ren.ok(r) == True{} : Bool}

# Bools
# -----

def has.l(+n: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: {Pm.Names.has(Con{n, rest}, k) == False{} : Bool}) -> {Sd.Name.is_eq(n, k) == False{} : Bool}:
  %Np.name.and(n, True{}, k) : {_ == False{} : Bool}
  Bo.or.f.l(Sd.Name.same(n, k), Pm.Names.has(rest, k), h)

def has.r(+n: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: {Pm.Names.has(Con{n, rest}, k) == False{} : Bool}) -> {Pm.Names.has(rest, k) == False{} : Bool}:
  Bo.or.f.r(Sd.Name.same(n, k), Pm.Names.has(rest, k), h)

# k is in ns and x is not: so they differ
def has.ne.go(b: Bool, +ns: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, x) == b : Bool},
  hk: {Pm.Names.has(ns, k) == True{} : Bool}, hx: {Pm.Names.has(ns, x) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +kx = Np.name.eq(k, x, e)
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Pm.Names.has(ns, x), False{}, (%kx : {True{} == Pm.Names.has(ns, _) : Bool}; Equal.sym(Bool, Pm.Names.has(ns, k), True{}, hk)), hx))
    case False{}:
      {==}

def has.ne(+ns: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  hk: {Pm.Names.has(ns, k) == True{} : Bool}, hx: {Pm.Names.has(ns, x) == False{} : Bool}) -> {Sd.Name.is_eq(k, x) == False{} : Bool}:
  has.ne.go(Sd.Name.is_eq(k, x), ns, k, x, {==}, hk, hx)

# The pairs of a swap
# -------------------

def fst(-A: Data, -B: Data, p: K.P2(A, B)) -> A:
  K.both(A, B, A, p, a => b => a)

def snd(-A: Data, -B: Data, p: K.P2(A, B)) -> B:
  K.both(A, B, B, p, a => b => b)

# what Ren.ok.go says of its first pair
def Head(-x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -bs: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2({Sd.Name.is_eq(x, y) == False{} : Bool},
    K.P2(K.P2({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}),
      K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}),
        K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}))))

def fresh.if(hit: Bool, +z: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>, h: {Pm.Ren.fresh.if(hit, z, bs) == True{} : Bool}) ->
  K.P2({hit == False{} : Bool}, {Pm.Names.has(bs, z) == False{} : Bool}):
  match hit:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {Pm.Names.has(bs, z) == False{} : Bool}), h)
    case False{}:
      ({==}, Kt.not.t(Pm.Names.has(bs, z), h))

def fresh.of(+z: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, h: {Pm.Ren.fresh(z, as, bs) == True{} : Bool}) ->
  K.P2({Pm.Names.has(as, z) == False{} : Bool}, {Pm.Names.has(bs, z) == False{} : Bool}):
  fresh.if(Pm.Names.has(as, z), z, bs, h)

def step.ok(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, ok: Bool, h: {Pm.Ren.ok.step(a, b, ok) == True{} : Bool}) -> {ok == True{} : Bool}:
  match a b ok:
    case _ _ True{}:
      {==}
    case Nil{} Nil{} False{}:
      K.ff({False{} == True{} : Bool}, h)
    case Nil{} Con{_, _} False{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{_, _} Nil{} False{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{_, _} Con{_, _} False{}:
      K.ff({False{} == True{} : Bool}, h)

def step.tail(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, ok: Bool, h: {Pm.Ren.ok.step(a, b, ok) == True{} : Bool}) -> {Pm.Ren.ok.go(a, b) == True{} : Bool}:
  match a b ok:
    case _ _ True{}:
      h
    case Nil{} Nil{} False{}:
      K.ff({Pm.Ren.ok.go(Nil{}, Nil{}) == True{} : Bool}, h)
    case Nil{} Con{y, bs} False{}:
      K.ff({Pm.Ren.ok.go(Nil{}, Con{y, bs}) == True{} : Bool}, h)
    case Con{x, as} Nil{} False{}:
      K.ff({Pm.Ren.ok.go(Con{x, as}, Nil{}) == True{} : Bool}, h)
    case Con{x, as} Con{y, bs} False{}:
      K.ff({Pm.Ren.ok.go(Con{x, as}, Con{y, bs}) == True{} : Bool}, h)

def head.k1(hit: Bool, +y: List<&2, Word(8n)>, h: {Pm.Ren.ok.k1(hit, y) == True{} : Bool}) ->
  K.P2({hit == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}):
  match hit:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}), h)
    case False{}:
      ({==}, Kt.not.t(Pm.Names.has(Pm.Ren.kept(), y), h))

def head.fy(ok: Bool, +x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, h: {Pm.Ren.ok.fy(ok, x, y) == True{} : Bool}) ->
  K.P2({ok == True{} : Bool}, K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})):
  match ok:
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})), h)
    case True{}:
      ({==}, head.k1(Pm.Names.has(Pm.Ren.kept(), x), y, h))

def head.fx(ok: Bool, +x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, h: {Pm.Ren.ok.fx(ok, x, y, as, bs) == True{} : Bool}) ->
  K.P2({ok == True{} : Bool}, K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}))):
  match ok:
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}))), h)
    case True{}:
      K.both({Pm.Ren.fresh(y, as, bs) == True{} : Bool}, K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}),
        K.P2({True{} == True{} : Bool}, K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool}))),
        head.fy(Pm.Ren.fresh(y, as, bs), x, y, h), hy => hk => ({==}, (fresh.of(y, as, bs, hy), hk)))

def head.eq(eq: Bool, +x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, h: {Pm.Ren.ok.head(eq, x, y, as, bs) == True{} : Bool}) ->
  K.P2({eq == False{} : Bool}, K.P2(K.P2({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}), K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})))):
  match eq:
    case True{}:
      K.ff(K.P2({True{} == False{} : Bool}, K.P2(K.P2({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}), K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})))), h)
    case False{}:
      K.both({Pm.Ren.fresh(x, as, bs) == True{} : Bool}, K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})),
        K.P2({False{} == False{} : Bool}, K.P2(K.P2({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}), K.P2(K.P2({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}), K.P2({Pm.Names.has(Pm.Ren.kept(), x) == False{} : Bool}, {Pm.Names.has(Pm.Ren.kept(), y) == False{} : Bool})))),
        head.fx(Pm.Ren.fresh(x, as, bs), x, y, as, bs, h), hx => rest => ({==}, (fresh.of(x, as, bs, hx), rest)))

def head.of(+x: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +y: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>,
  +h: {Pm.Ren.ok.go(Con{x, as}, Con{y, bs}) == True{} : Bool}) -> Head(x, y, as, bs):
  head.eq(Sd.Name.is_eq(x, y), x, y, as, bs,
    (%Np.name.and(x, True{}, y) : {Pm.Ren.ok.head(_, x, y, as, bs) == True{} : Bool};
     step.ok(as, bs, Pm.Ren.ok.head(Sd.Name.same(x, y), x, y, as, bs), h)))

def tail.of(+x: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +y: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>,
  +h: {Pm.Ren.ok.go(Con{x, as}, Con{y, bs}) == True{} : Bool}) -> {Pm.Ren.ok.go(as, bs) == True{} : Bool}:
  step.tail(as, bs, Pm.Ren.ok.head(Sd.Name.same(x, y), x, y, as, bs), h)

# Ren.at
# ------

def at.go(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == False{} : Bool}, e2: {b2 == False{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, u => g) == g : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} False{}:
      {==}
    case True{} _:
      K.ft({Pm.Ren.at(True{}, b2, x, y, u => g) == g : List<&2, Word(8n)>}, e1)
    case False{} True{}:
      K.ft({Pm.Ren.at(False{}, True{}, x, y, u => g) == g : List<&2, Word(8n)>}, e2)

def at.t(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == True{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, u => g) == y : List<&2, Word(8n)>}:
  match b1 b2:
    case True{} _:
      {==}
    case False{} _:
      K.ff({Pm.Ren.at(False{}, b2, x, y, u => g) == y : List<&2, Word(8n)>}, e1)

def at.y(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == False{} : Bool}, e2: {b2 == True{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, u => g) == x : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} True{}:
      {==}
    case True{} _:
      K.ft({Pm.Ren.at(True{}, b2, x, y, u => g) == x : List<&2, Word(8n)>}, e1)
    case False{} False{}:
      K.ff({Pm.Ren.at(False{}, False{}, x, y, u => g) == x : List<&2, Word(8n)>}, e2)

# The swap
# --------

def avoid.at(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -bs: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, -z: List<&2, Word(8n)>,
  +hx: {Sd.Name.is_eq(x, z) == False{} : Bool}, +hy: {Sd.Name.is_eq(y, z) == False{} : Bool},
  +ih: {Sd.Name.is_eq(Pm.Ren.go(as, bs, k), z) == False{} : Bool}) ->
  {Sd.Name.is_eq(Pm.Ren.at(b1, b2, x, y, u => Pm.Ren.go(as, bs, k)), z) == False{} : Bool}:
  match b1 b2:
    case True{} _:
      hy
    case False{} True{}:
      hx
    case False{} False{}:
      ih

# a name that is none of the swap's, and not z, goes to a name that is not z
def avoid(as: List<&2, List<&2, Word(8n)>>, bs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +z: List<&2, Word(8n)>,
  +ha: {Pm.Names.has(as, z) == False{} : Bool}, +hb: {Pm.Names.has(bs, z) == False{} : Bool}, +hk: {Sd.Name.is_eq(k, z) == False{} : Bool}) ->
  {Sd.Name.is_eq(Pm.Ren.go(as, bs, k), z) == False{} : Bool}:
  match as bs:
    case Con{+x, +as2} Con{+y, +bs2}:
      avoid.at(Sd.Name.same(k, x), Sd.Name.same(k, y), x, y, as2, bs2, k, z, has.l(x, as2, z, ha), has.l(y, bs2, z, hb),
        avoid(as2, bs2, k, z, has.r(x, as2, z, ha), has.r(y, bs2, z, hb), hk))
    case Nil{} _:
      hk
    case Con{_, _} Nil{}:
      hk

def kept.at(+x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -bs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  hd: Head(x, y, as, bs), +hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}, ih: {Pm.Ren.go(as, bs, k) == k : List<&2, Word(8n)>}) ->
  {Pm.Ren.at(Sd.Name.same(k, x), Sd.Name.same(k, y), x, y, u => Pm.Ren.go(as, bs, k)) == k : List<&2, Word(8n)>}:
  (+xy, r1) = hd
  (+fx, r2) = r1
  (+fy, r3) = r2
  (kx, ky) = r3
  Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.same(k, x), Sd.Name.same(k, y), x, y, u => Pm.Ren.go(as, bs, k)), Pm.Ren.go(as, bs, k), k,
    at.go(Sd.Name.same(k, x), Sd.Name.same(k, y), x, y, Pm.Ren.go(as, bs, k), Np.same.f(True{}, k, x, has.ne(Pm.Ren.kept(), k, x, hk, kx)), Np.same.f(True{}, k, y, has.ne(Pm.Ren.kept(), k, y, hk, ky))), ih)

def kept.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: {Pm.Ren.ok.go(a, b) == True{} : Bool}, +k: List<&2, Word(8n)>,
  +hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}) -> {Pm.Ren.go(a, b, k) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +bs}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Nil{}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      kept.at(x, y, as, bs, k, head.of(x, as, y, bs, h), hk, kept.go(as, bs, tail.of(x, as, y, bs, h), k, hk))

# FACT: r keeps each label of Ren.kept
def kept(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>, hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}) -> {Pm.Ren.name(r, k) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      kept.go(a, b, h, k, hk)

def inv.at(b1: Bool, b2: Bool, +x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +e1: {Sd.Name.is_eq(k, x) == b1 : Bool}, +e2: {Sd.Name.is_eq(k, y) == b2 : Bool}, hd: Head(x, y, as, bs), ih: {Pm.Ren.go(as, bs, Pm.Ren.go(as, bs, k)) == k : List<&2, Word(8n)>}) ->
  {Pm.Ren.go(Con{x, as}, Con{y, bs}, Pm.Ren.at(b1, b2, x, y, u => Pm.Ren.go(as, bs, k))) == k : List<&2, Word(8n)>}:
  match b1 b2:
    case True{} _:
      (+xy, r1) = hd
      (+fx, r2) = r1
      (+fy, r3) = r2
      (kx, ky) = r3
      Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.same(y, x), Sd.Name.same(y, y), x, y, u => Pm.Ren.go(as, bs, y)), x, k,
        at.y(Sd.Name.same(y, x), Sd.Name.same(y, y), x, y, Pm.Ren.go(as, bs, y), Np.same.f(True{}, y, x, Np.name.sym(x, y, xy)), Equal.trans(Bool, Sd.Name.same(y, y), Sd.Name.is_eq(y, y), True{}, Np.name.and(y, True{}, y), Np.name.refl(y))),
        Equal.sym(List<&2, Word(8n)>, k, x, Np.name.eq(k, x, e1)))
    case False{} True{}:
      (+xy, r1) = hd
      (+fx, r2) = r1
      (+fy, r3) = r2
      (kx, ky) = r3
      Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.same(x, x), Sd.Name.same(x, y), x, y, u => Pm.Ren.go(as, bs, x)), y, k,
        at.t(Sd.Name.same(x, x), Sd.Name.same(x, y), x, y, Pm.Ren.go(as, bs, x), Equal.trans(Bool, Sd.Name.same(x, x), Sd.Name.is_eq(x, x), True{}, Np.name.and(x, True{}, x), Np.name.refl(x))),
        Equal.sym(List<&2, Word(8n)>, k, y, Np.name.eq(k, y, e2)))
    case False{} False{}:
      (+xy, r1) = hd
      (+fx, r2) = r1
      (+fy, r3) = r2
      (kx, ky) = r3
      +g = Pm.Ren.go(as, bs, k)
      Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.same(g, x), Sd.Name.same(g, y), x, y, u => Pm.Ren.go(as, bs, g)), Pm.Ren.go(as, bs, g), k,
        at.go(Sd.Name.same(g, x), Sd.Name.same(g, y), x, y, Pm.Ren.go(as, bs, g), Np.same.f(True{}, g, x, avoid(as, bs, k, x, fst({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}, fx), snd({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}, fx), e1)), Np.same.f(True{}, g, y, avoid(as, bs, k, y, fst({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}, fy), snd({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}, fy), e2))), ih)

def inv.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: {Pm.Ren.ok.go(a, b) == True{} : Bool}, +k: List<&2, Word(8n)>) ->
  {Pm.Ren.go(a, b, Pm.Ren.go(a, b, k)) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +bs}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Nil{}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      inv.at(Sd.Name.same(k, x), Sd.Name.same(k, y), x, y, as, bs, k,
        Equal.sym(Bool, Sd.Name.same(k, x), Sd.Name.is_eq(k, x), Np.name.and(k, True{}, x)),
        Equal.sym(Bool, Sd.Name.same(k, y), Sd.Name.is_eq(k, y), Np.name.and(k, True{}, y)),
        head.of(x, as, y, bs, h), inv.go(as, bs, tail.of(x, as, y, bs, h), k))

# FACT: r undoes itself
def inv(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>) -> {Pm.Ren.name(r, Pm.Ren.name(r, k)) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      inv.go(a, b, h, k)

def inj.go(c: Bool, +r: Pm.Ren, +h: Ok(r), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)) == c : Bool}) -> {c == Sd.Name.is_eq(j, k) : Bool}:
  match c:
    case True{}:
      +same = Np.name.eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k), e)
      +jk = Equal.trans(List<&2, Word(8n)>, j, Pm.Ren.name(r, Pm.Ren.name(r, j)), k, Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, j)), j, inv(r, h, j)),
        (%Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, j), Pm.Ren.name(r, k), same) : {Pm.Ren.name(r, _) == k : List<&2, Word(8n)>}; inv(r, h, k)))
      %Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(_, k) : Bool}
      Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k))
    case False{}:
      Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Np.name.ne(j, k, jk =>
        K.ft(Empty, Equal.trans(Bool, True{}, Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)), False{},
          (%Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(Pm.Ren.name(r, _), Pm.Ren.name(r, k)) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k), Pm.Ren.name(r, k)), True{}, Np.name.refl(Pm.Ren.name(r, k)))), e))))

# FACT: r tells two names apart as they were
def inj(+r: Pm.Ren, +h: Ok(r), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)) == Sd.Name.is_eq(j, k) : Bool}:
  inj.go(Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)), r, h, j, k, {==})

# FACT: r undoes itself on a list of names
def names.inv(+r: Pm.Ren, +h: Ok(r), ks: List<&2, List<&2, Word(8n)>>) -> {Pm.Ren.names(r, Pm.Ren.names(r, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, inv(r, h, k)) : {Con{_, Pm.Ren.names(r, Pm.Ren.names(r, rest))} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, rest)), rest, names.inv(r, h, rest)) : {Con{k, _} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      {==}
