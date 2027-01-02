# Prims: a Ren on names
# =====================
#
# A Ren whose names are apart is a swap: it tells names apart as they were, it
# undoes itself, and it keeps each label of Ren.kept.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../impl.bend as Pm
import ./kit.bend as K
import ./same.bend as S
import ../../../Shared/proofs/split.bend as By

def Ok(-r: Pm.Ren) -> Data:
  {Pm.Ren.ok(r) == True{} : Bool}

# Bools
# -----

def not.t(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({a == False{} : Bool}, h)
    case False{}:
      {==}

def or.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def has.l(+n: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: {Pm.Names.has(Con{n, rest}, k) == False{} : Bool}) -> {Sd.Name.is_eq(n, k) == False{} : Bool}:
  or.l(Sd.Name.is_eq(n, k), Pm.Names.has(rest, k), h)

def has.r(+n: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: {Pm.Names.has(Con{n, rest}, k) == False{} : Bool}) -> {Pm.Names.has(rest, k) == False{} : Bool}:
  or.r(Sd.Name.is_eq(n, k), Pm.Names.has(rest, k), h)

def has.ne(+ns: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  hk: {Pm.Names.has(ns, k) == True{} : Bool}, hx: {Pm.Names.has(ns, x) == False{} : Bool}) -> {Sd.Name.is_eq(k, x) == False{} : Bool}:
  By.bool.of(Sd.Name.is_eq(k, x), b => {b == False{} : Bool}, e => (+kx = Np.name.eq(k, x, e); K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Pm.Names.has(ns, x), False{}, (%kx : {True{} == Pm.Names.has(ns, _) : Bool}; Equal.sym(Bool, Pm.Names.has(ns, k), True{}, hk)), hx))), e => {==})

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

def fresh.of(+z: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, h: {Pm.Ren.fresh(z, as, bs) == True{} : Bool}) ->
  K.P2({Pm.Names.has(as, z) == False{} : Bool}, {Pm.Names.has(bs, z) == False{} : Bool}):
  +o = not.t(Bool.or(Pm.Names.has(as, z), Pm.Names.has(bs, z)), h)
  (or.l(Pm.Names.has(as, z), Pm.Names.has(bs, z), o), or.r(Pm.Names.has(as, z), Pm.Names.has(bs, z), o))

def head.of(+x: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +y: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>,
  +h: {Pm.Ren.ok.go(Con{x, as}, Con{y, bs}) == True{} : Bool}) -> Head(x, y, as, bs):
  +c1 = Bool.not(Sd.Name.is_eq(x, y))
  +c2 = Pm.Ren.fresh(x, as, bs)
  +c3 = Pm.Ren.fresh(y, as, bs)
  +c4 = Bool.not(Pm.Names.has(Pm.Ren.kept(), x))
  +c5 = Bool.not(Pm.Names.has(Pm.Ren.kept(), y))
  +all = Bool.and(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))))
  +ha = S.all.l(all, u => Pm.Ren.ok.go(as, bs), h)
  +h2 = K.and.r(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))), ha)
  +h3 = K.and.r(c2, Bool.and(c3, Bool.and(c4, c5)), h2)
  +h4 = K.and.r(c3, Bool.and(c4, c5), h3)
  (not.t(Sd.Name.is_eq(x, y), K.and.l(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))), ha)),
    (fresh.of(x, as, bs, K.and.l(c2, Bool.and(c3, Bool.and(c4, c5)), h2)),
      (fresh.of(y, as, bs, K.and.l(c3, Bool.and(c4, c5), h3)),
        (not.t(Pm.Names.has(Pm.Ren.kept(), x), K.and.l(c4, c5, h4)), not.t(Pm.Names.has(Pm.Ren.kept(), y), K.and.r(c4, c5, h4))))))

def tail.of(+x: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +y: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>,
  +h: {Pm.Ren.ok.go(Con{x, as}, Con{y, bs}) == True{} : Bool}) -> {Pm.Ren.ok.go(as, bs) == True{} : Bool}:
  +all = Bool.and(Bool.not(Sd.Name.is_eq(x, y)), Bool.and(Pm.Ren.fresh(x, as, bs), Bool.and(Pm.Ren.fresh(y, as, bs), Bool.and(Bool.not(Pm.Names.has(Pm.Ren.kept(), x)), Bool.not(Pm.Names.has(Pm.Ren.kept(), y))))))
  S.all.r(all, u => Pm.Ren.ok.go(as, bs), h)

# Ren.at
# ------

def at.go(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == False{} : Bool}, e2: {b2 == False{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} False{}:
      {==}
    case True{} _:
      K.ft({Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}, e1)
    case False{} True{}:
      K.ft({Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}, e2)

def at.t(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == True{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, g) == y : List<&2, Word(8n)>}:
  match b1 b2:
    case True{} _:
      {==}
    case False{} _:
      K.ff({Pm.Ren.at(b1, b2, x, y, g) == y : List<&2, Word(8n)>}, e1)

def at.y(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: {b1 == False{} : Bool}, e2: {b2 == True{} : Bool}) -> {Pm.Ren.at(b1, b2, x, y, g) == x : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} True{}:
      {==}
    case True{} _:
      K.ft({Pm.Ren.at(b1, b2, x, y, g) == x : List<&2, Word(8n)>}, e1)
    case False{} False{}:
      K.ff({Pm.Ren.at(b1, b1, x, y, g) == x : List<&2, Word(8n)>}, e2)

# a name that is none of the swap's, and not z, goes to a name that is not z
def avoid(as: List<&2, List<&2, Word(8n)>>, bs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +z: List<&2, Word(8n)>,
  +ha: {Pm.Names.has(as, z) == False{} : Bool}, +hb: {Pm.Names.has(bs, z) == False{} : Bool}, +hk: {Sd.Name.is_eq(k, z) == False{} : Bool}) ->
  {Sd.Name.is_eq(Pm.Ren.go(as, bs, k), z) == False{} : Bool}:
  match as bs:
    case Con{+x, +as2} Con{+y, +bs2}:
      By.bool(Sd.Name.is_eq(k, x), b1 => {Sd.Name.is_eq(Pm.Ren.at(b1, Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as2, bs2, k)), z) == False{} : Bool}, By.bool(Sd.Name.is_eq(k, y), b2 => {Sd.Name.is_eq(Pm.Ren.at(True{}, b2, x, y, Pm.Ren.go(as2, bs2, k)), z) == False{} : Bool}, has.l(y, bs2, z, hb), has.l(y, bs2, z, hb)), By.bool(Sd.Name.is_eq(k, y), b2 => {Sd.Name.is_eq(Pm.Ren.at(False{}, b2, x, y, Pm.Ren.go(as2, bs2, k)), z) == False{} : Bool}, has.l(x, as2, z, ha), avoid(as2, bs2, k, z, has.r(x, as2, z, ha), has.r(y, bs2, z, hb), hk)))
    case Nil{} _:
      hk
    case Con{_, _} Nil{}:
      hk

def kept.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: {Pm.Ren.ok.go(a, b) == True{} : Bool}, +k: List<&2, Word(8n)>,
  +hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}) -> {Pm.Ren.go(a, b, k) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      {\{Tuple: +xy => \{Tuple: +fx => \{Tuple: +fy => \{Tuple: kx => ky => Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as, bs, k)), Pm.Ren.go(as, bs, k), k, at.go(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as, bs, k), has.ne(Pm.Ren.kept(), k, x, hk, kx), has.ne(Pm.Ren.kept(), k, y, hk, ky)), kept.go(as, bs, tail.of(x, as, y, bs, h), k, hk)); \{}}; \{}}; \{}}; \{}} : @hd2: Head(x, y, as, bs) -> {Pm.Ren.at(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as, bs, k)) == k : List<&2, Word(8n)>}}(head.of(x, as, y, bs, h))

# FACT: r keeps each label of Ren.kept
def kept(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>, hk: {Pm.Names.has(Pm.Ren.kept(), k) == True{} : Bool}) -> {Pm.Ren.name(r, k) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      kept.go(a, b, h, k, hk)

def inv.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: {Pm.Ren.ok.go(a, b) == True{} : Bool}, +k: List<&2, Word(8n)>) ->
  {Pm.Ren.go(a, b, Pm.Ren.go(a, b, k)) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      {\{True: _ => +e12 => +e22 => \{Tuple: +xy => \{Tuple: +fx => \{Tuple: +fy => \{Tuple: kx => ky => Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.is_eq(y, x), Sd.Name.is_eq(y, y), x, y, Pm.Ren.go(as, bs, y)), x, k, at.y(Sd.Name.is_eq(y, x), Sd.Name.is_eq(y, y), x, y, Pm.Ren.go(as, bs, y), Np.name.sym(x, y, xy), Np.name.refl(y)), Equal.sym(List<&2, Word(8n)>, k, x, Np.name.eq(k, x, e12))); \{}}; \{}}; \{}}; \{}}; \{False: \{True: +e12 => +e22 => \{Tuple: +xy => \{Tuple: +fx => \{Tuple: +fy => \{Tuple: kx => ky => Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.is_eq(x, x), Sd.Name.is_eq(x, y), x, y, Pm.Ren.go(as, bs, x)), y, k, at.t(Sd.Name.is_eq(x, x), Sd.Name.is_eq(x, y), x, y, Pm.Ren.go(as, bs, x), Np.name.refl(x)), Equal.sym(List<&2, Word(8n)>, k, y, Np.name.eq(k, y, e22))); \{}}; \{}}; \{}}; \{}}; \{False: +e12 => +e22 => \{Tuple: +xy => \{Tuple: +fx => \{Tuple: +fy => \{Tuple: kx => ky => (+g = Pm.Ren.go(as, bs, k); Equal.trans(List<&2, Word(8n)>, Pm.Ren.at(Sd.Name.is_eq(g, x), Sd.Name.is_eq(g, y), x, y, Pm.Ren.go(as, bs, g)), Pm.Ren.go(as, bs, g), k, at.go(Sd.Name.is_eq(g, x), Sd.Name.is_eq(g, y), x, y, Pm.Ren.go(as, bs, g), avoid(as, bs, k, x, fst({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}, fx), snd({Pm.Names.has(as, x) == False{} : Bool}, {Pm.Names.has(bs, x) == False{} : Bool}, fx), e12), avoid(as, bs, k, y, fst({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}, fy), snd({Pm.Names.has(as, y) == False{} : Bool}, {Pm.Names.has(bs, y) == False{} : Bool}, fy), e22)), inv.go(as, bs, tail.of(x, as, y, bs, h), k))); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @b12: Bool -> @b22: Bool -> @+e12: {Sd.Name.is_eq(k, x) == b12 : Bool} -> @+e22: {Sd.Name.is_eq(k, y) == b22 : Bool} -> @hd2: Head(x, y, as, bs) -> {Pm.Ren.go(Con{x, as}, Con{y, bs}, Pm.Ren.at(b12, b22, x, y, Pm.Ren.go(as, bs, k))) == k : List<&2, Word(8n)>}}(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), {==}, {==}, head.of(x, as, y, bs, h))

# FACT: r undoes itself
def inv(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>) -> {Pm.Ren.name(r, Pm.Ren.name(r, k)) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      inv.go(a, b, h, k)

# FACT: r tells two names apart as they were
def inj(+r: Pm.Ren, +h: Ok(r), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)) == Sd.Name.is_eq(j, k) : Bool}:
  By.bool.of(Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)), c => {c == Sd.Name.is_eq(j, k) : Bool}, +e => (+same = Np.name.eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k), e); +jk = Equal.trans(List<&2, Word(8n)>, j, Pm.Ren.name(r, Pm.Ren.name(r, j)), k, Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, j)), j, inv(r, h, j)), (%Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, j), Pm.Ren.name(r, k), same) : {Pm.Ren.name(r, _) == k : List<&2, Word(8n)>}; inv(r, h, k))); %Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(_, k) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k))), +e => Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Np.name.ne(j, k, jk => K.ft(Empty, Equal.trans(Bool, True{}, Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)), False{}, (%Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(Pm.Ren.name(r, _), Pm.Ren.name(r, k)) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k), Pm.Ren.name(r, k)), True{}, Np.name.refl(Pm.Ren.name(r, k)))), e)))))

# FACT: r undoes itself on a list of names
def names.inv(+r: Pm.Ren, +h: Ok(r), ks: List<&2, List<&2, Word(8n)>>) -> {Pm.Ren.names(r, Pm.Ren.names(r, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, inv(r, h, k)) : {Con{_, Pm.Ren.names(r, Pm.Ren.names(r, rest))} == ks : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, rest)), rest, names.inv(r, h, rest)) : {Con{k, _} == ks : List<&2, List<&2, Word(8n)>>}
      {==}
