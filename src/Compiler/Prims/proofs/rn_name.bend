# Prims: a Ren on names
# =====================
#
# A Ren whose names are apart is a swap: it tells names apart as they were, it
# undoes itself, and it keeps each label of Ren.kept.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../impl.bend as Pm
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo

def Ok(-r: Pm.Ren) -> Data:
  K1.Yes(Pm.Ren.ok(r))

# Bools
# -----

def has.ne(+ns: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  hk: K1.Yes(Sd.Names.has(ns, k)), hx: K1.No(Sd.Names.has(ns, x))) -> K1.No(Sd.Name.is_eq(k, x)):
  By.bool.of(Sd.Name.is_eq(k, x), b => K1.No(b), e => (+kx = Np.name.eq(k, x, e); K1.ft(K1.No(True{}), (%hx : {True{} == _ : Bool}; (%kx : {True{} == Sd.Names.has(ns, _) : Bool}; Equal.sym(Bool, Sd.Names.has(ns, k), True{}, hk))))), e => {==})

# The pairs of a swap
# -------------------

# what Ren.ok.go says of its first pair
def Head(-x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -as: List<&2, List<&2, Word(8n)>>, -bs: List<&2, List<&2, Word(8n)>>) -> Data:
  K1.P2(K1.No(Sd.Name.is_eq(x, y)), K1.P2(K1.P2(K1.No(Sd.Names.has(as, x)), K1.No(Sd.Names.has(bs, x))), K1.P2(K1.P2(K1.No(Sd.Names.has(as, y)), K1.No(Sd.Names.has(bs, y))), K1.P2(K1.No(Sd.Names.has(Pm.Ren.kept(), x)), K1.No(Sd.Names.has(Pm.Ren.kept(), y))))))

def fresh.of(+z: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +bs: List<&2, List<&2, Word(8n)>>, h: K1.Yes(Pm.Ren.fresh(z, as, bs))) ->
  K1.P2(K1.No(Sd.Names.has(as, z)), K1.No(Sd.Names.has(bs, z))):
  +o = K1.not.t(Bool.or(Sd.Names.has(as, z), Sd.Names.has(bs, z)), h)
  (K1.or.l(Sd.Names.has(as, z), Sd.Names.has(bs, z), o), K1.or.r(Sd.Names.has(as, z), Sd.Names.has(bs, z), o))

def head.of(+x: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +y: List<&2, Word(8n)>, +bs: List<&2, List<&2, Word(8n)>>,
  +h: K1.Yes(Pm.Ren.ok.go(Con{x, as}, Con{y, bs}))) -> Head(x, y, as, bs):
  +c1 = Bool.not(Sd.Name.is_eq(x, y))
  +c2 = Pm.Ren.fresh(x, as, bs)
  +c3 = Pm.Ren.fresh(y, as, bs)
  +c4 = Bool.not(Sd.Names.has(Pm.Ren.kept(), x))
  +c5 = Bool.not(Sd.Names.has(Pm.Ren.kept(), y))
  +all = Bool.and(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))))
  +ha = Bo.then.l(all, u => Pm.Ren.ok.go(as, bs), h)
  +h2 = K1.and.r(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))), ha)
  +h3 = K1.and.r(c2, Bool.and(c3, Bool.and(c4, c5)), h2)
  +h4 = K1.and.r(c3, Bool.and(c4, c5), h3)
  (K1.not.t(Sd.Name.is_eq(x, y), K1.and.l(c1, Bool.and(c2, Bool.and(c3, Bool.and(c4, c5))), ha)),
    (fresh.of(x, as, bs, K1.and.l(c2, Bool.and(c3, Bool.and(c4, c5)), h2)),
      (fresh.of(y, as, bs, K1.and.l(c3, Bool.and(c4, c5), h3)),
        (K1.not.t(Sd.Names.has(Pm.Ren.kept(), x), K1.and.l(c4, c5, h4)), K1.not.t(Sd.Names.has(Pm.Ren.kept(), y), K1.and.r(c4, c5, h4))))))

# Ren.at
# ------

def at.go(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: K1.No(b1), e2: K1.No(b2)) -> {Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} False{}:
      {==}
    case True{} _:
      K1.ft({Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}, e1)
    case False{} True{}:
      K1.ft({Pm.Ren.at(b1, b2, x, y, g) == g : List<&2, Word(8n)>}, e2)

def at.t(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: K1.Yes(b1)) -> {Pm.Ren.at(b1, b2, x, y, g) == y : List<&2, Word(8n)>}:
  match b1 b2:
    case True{} _:
      {==}
    case False{} _:
      K1.ff({Pm.Ren.at(b1, b2, x, y, g) == y : List<&2, Word(8n)>}, e1)

def at.y(b1: Bool, b2: Bool, -x: List<&2, Word(8n)>, -y: List<&2, Word(8n)>, -g: List<&2, Word(8n)>, e1: K1.No(b1), e2: K1.Yes(b2)) -> {Pm.Ren.at(b1, b2, x, y, g) == x : List<&2, Word(8n)>}:
  match b1 b2:
    case False{} True{}:
      {==}
    case True{} _:
      K1.ft({Pm.Ren.at(b1, b2, x, y, g) == x : List<&2, Word(8n)>}, e1)
    case False{} False{}:
      K1.ff({Pm.Ren.at(b1, b1, x, y, g) == x : List<&2, Word(8n)>}, e2)

# a name that is none of the swap's, and not z, goes to a name that is not z
def avoid(as: List<&2, List<&2, Word(8n)>>, bs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +z: List<&2, Word(8n)>,
  +ha: K1.No(Sd.Names.has(as, z)), +hb: K1.No(Sd.Names.has(bs, z)), +hk: K1.No(Sd.Name.is_eq(k, z))) ->
  K1.No(Sd.Name.is_eq(Pm.Ren.go(as, bs, k), z)):
  match as bs:
    case Con{+x, +as2} Con{+y, +bs2}:
      +t1 = K1.or.l(Sd.Name.is_eq(y, z), Sd.Names.has(bs2, z), hb)
      By.bool(Sd.Name.is_eq(k, x), b1 => K1.No(Sd.Name.is_eq(Pm.Ren.at(b1, Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as2, bs2, k)), z)), By.bool(Sd.Name.is_eq(k, y), b2 => K1.No(Sd.Name.is_eq(Pm.Ren.at(True{}, b2, x, y, Pm.Ren.go(as2, bs2, k)), z)), t1, t1), By.bool(Sd.Name.is_eq(k, y), b2 => K1.No(Sd.Name.is_eq(Pm.Ren.at(False{}, b2, x, y, Pm.Ren.go(as2, bs2, k)), z)), K1.or.l(Sd.Name.is_eq(x, z), Sd.Names.has(as2, z), ha), avoid(as2, bs2, k, z, K1.or.r(Sd.Name.is_eq(x, z), Sd.Names.has(as2, z), ha), K1.or.r(Sd.Name.is_eq(y, z), Sd.Names.has(bs2, z), hb), hk)))
    case Nil{} _:
      hk
    case Con{_, _} Nil{}:
      hk

def kept.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(Pm.Ren.ok.go(a, b)), +k: List<&2, Word(8n)>,
  +hk: K1.Yes(Sd.Names.has(Pm.Ren.kept(), k))) -> {Pm.Ren.go(a, b, k) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K1.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K1.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      +t13 = Sd.Byte.from_u32(97)
      +t12 = Sd.Byte.from_u32(50)
      +t11 = Sd.Byte.from_u32(100)
      -t10 = Pm.Ren.at(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as, bs, k))
      +t9 = Sd.Byte.from_u32(99)
      +t8 = Sd.Byte.from_u32(87)
      +t7 = Sd.Byte.from_u32(111)
      +t6 = Sd.Byte.from_u32(108)
      +t5 = Sd.Byte.from_u32(117)
      +t4 = Sd.Byte.from_u32(114)
      +t3 = Sd.Byte.from_u32(84)
      +t2 = Sd.Byte.from_u32(81)
      +t1 = Sd.Byte.from_u32(101)
      {\{Tuple: xy => \{Tuple: fx => \{Tuple: fy => \{Tuple: kx => ky => (%kept.go(as, bs, Bo.then.r(Bool.and(Bool.not(Sd.Name.is_eq(x, y)), Bool.and(Bool.not(Bool.or(Sd.Names.has(as, x), Sd.Names.has(bs, x))), Bool.and(Bool.not(Bool.or(Sd.Names.has(as, y), Sd.Names.has(bs, y))), Bool.and(Bool.not(Sd.Names.has(Con{Con{t2, Con{Sd.Byte.from_u32(48), Nil{}}}, Con{Con{t2, Con{Sd.Byte.from_u32(49), Nil{}}}, Con{Con{t2, Con{t12, Nil{}}}, Con{Con{Sd.Byte.from_u32(40), Con{Sd.Byte.from_u32(41), Nil{}}}, Con{Con{t3, Con{t4, Con{t5, Con{t1, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(70), Con{t13, Con{t6, Con{Sd.Byte.from_u32(115), Con{t1, Nil{}}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(78), Con{Sd.Byte.from_u32(105), Con{t6, Nil{}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(67), Con{t7, Con{Sd.Byte.from_u32(110), Nil{}}}}}, Con{Con{Sd.Byte.from_u32(90), Con{t1, Con{t4, Con{t7, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(83), Con{t5, Con{t9, Con{t9, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(85), Con{Sd.Byte.from_u32(51), Con{t12, Nil{}}}}, Con{Con{t3, Con{t5, Con{Sd.Byte.from_u32(112), Con{t6, Con{t1, Nil{}}}}}}, Con{Con{Sd.Byte.from_u32(76), Con{t3, Nil{}}}, Con{Con{Sd.Byte.from_u32(69), Con{t2, Nil{}}}, Con{Con{Sd.Byte.from_u32(71), Con{t3, Nil{}}}, Con{Con{t8, Con{t7, Con{t4, Con{t11, Con{Sd.Byte.from_u32(46), Con{t13, Con{t11, Con{t9, Nil{}}}}}}}}}, Nil{}}}}}}}}}}}}}}}}}, x)), Bool.not(Sd.Names.has(Con{Con{t2, Con{Sd.Byte.from_u32(48), Nil{}}}, Con{Con{t2, Con{Sd.Byte.from_u32(49), Nil{}}}, Con{Con{t2, Con{t12, Nil{}}}, Con{Con{Sd.Byte.from_u32(40), Con{Sd.Byte.from_u32(41), Nil{}}}, Con{Con{t3, Con{t4, Con{t5, Con{t1, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(70), Con{t13, Con{t6, Con{Sd.Byte.from_u32(115), Con{t1, Nil{}}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(78), Con{Sd.Byte.from_u32(105), Con{t6, Nil{}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(67), Con{t7, Con{Sd.Byte.from_u32(110), Nil{}}}}}, Con{Con{Sd.Byte.from_u32(90), Con{t1, Con{t4, Con{t7, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(83), Con{t5, Con{t9, Con{t9, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(85), Con{Sd.Byte.from_u32(51), Con{t12, Nil{}}}}, Con{Con{t3, Con{t5, Con{Sd.Byte.from_u32(112), Con{t6, Con{t1, Nil{}}}}}}, Con{Con{Sd.Byte.from_u32(76), Con{t3, Nil{}}}, Con{Con{Sd.Byte.from_u32(69), Con{t2, Nil{}}}, Con{Con{Sd.Byte.from_u32(71), Con{t3, Nil{}}}, Con{Con{t8, Con{t7, Con{t4, Con{t11, Con{Sd.Byte.from_u32(46), Con{t13, Con{t11, Con{t9, Nil{}}}}}}}}}, Nil{}}}}}}}}}}}}}}}}}, y)))))), y0 => Pm.Ren.ok.go(as, bs), h), k, hk) : {t10 == _ : List<&2, Word(8n)>}; at.go(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), x, y, Pm.Ren.go(as, bs, k), has.ne(Pm.Ren.kept(), k, x, hk, kx), has.ne(Pm.Ren.kept(), k, y, hk, ky))); \{}}; \{}}; \{}}; \{}} : @hd2: Head(x, y, as, bs) -> {t10 == k : List<&2, Word(8n)>}}(head.of(x, as, y, bs, h))

# FACT: r keeps each label of Ren.kept
def kept(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>, hk: K1.Yes(Sd.Names.has(Pm.Ren.kept(), k))) -> {Pm.Ren.name(r, k) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      kept.go(a, b, h, k, hk)

def inv.go(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>, +h: K1.Yes(Pm.Ren.ok.go(a, b)), +k: List<&2, Word(8n)>) ->
  {Pm.Ren.go(a, b, Pm.Ren.go(a, b, k)) == k : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K1.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K1.ff({k == k : List<&2, Word(8n)>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      +t12 = Sd.Byte.from_u32(97)
      +t11 = Sd.Byte.from_u32(50)
      +t10 = Sd.Byte.from_u32(100)
      +t9 = Sd.Byte.from_u32(99)
      +t8 = Sd.Byte.from_u32(87)
      +t7 = Sd.Byte.from_u32(111)
      +t6 = Sd.Byte.from_u32(108)
      +t5 = Sd.Byte.from_u32(117)
      +t4 = Sd.Byte.from_u32(114)
      +t3 = Sd.Byte.from_u32(84)
      +t2 = Sd.Byte.from_u32(81)
      +t1 = Sd.Byte.from_u32(101)
      {\{True: _ => e12 => e22 => \{Tuple: xy => \{Tuple: fx => \{Tuple: fy => \{Tuple: kx => ky => (%Equal.sym(List<&2, Word(8n)>, k, x, Np.name.eq(k, x, e12)) : {Pm.Ren.at(Sd.Name.is_eq(y, x), Sd.Name.is_eq(y, y), x, y, Pm.Ren.go(as, bs, y)) == _ : List<&2, Word(8n)>}; at.y(Sd.Name.is_eq(y, x), Sd.Name.is_eq(y, y), x, y, Pm.Ren.go(as, bs, y), Np.name.sym(x, y, xy), Np.name.refl(y))); \{}}; \{}}; \{}}; \{}}; \{False: \{True: e12 => e22 => \{Tuple: xy => \{Tuple: fx => \{Tuple: fy => \{Tuple: kx => ky => (%Equal.sym(List<&2, Word(8n)>, k, y, Np.name.eq(k, y, e22)) : {Pm.Ren.at(Sd.Name.is_eq(x, x), Sd.Name.is_eq(x, y), x, y, Pm.Ren.go(as, bs, x)) == _ : List<&2, Word(8n)>}; at.t(Sd.Name.is_eq(x, x), Sd.Name.is_eq(x, y), x, y, Pm.Ren.go(as, bs, x), Np.name.refl(x))); \{}}; \{}}; \{}}; \{}}; \{False: e12 => e22 => \{Tuple: xy => \{Tuple: +fx => \{Tuple: +fy => \{Tuple: kx => ky => (+g = Pm.Ren.go(as, bs, k); (%inv.go(as, bs, Bo.then.r(Bool.and(Bool.not(Sd.Name.is_eq(x, y)), Bool.and(Bool.not(Bool.or(Sd.Names.has(as, x), Sd.Names.has(bs, x))), Bool.and(Bool.not(Bool.or(Sd.Names.has(as, y), Sd.Names.has(bs, y))), Bool.and(Bool.not(Sd.Names.has(Con{Con{t2, Con{Sd.Byte.from_u32(48), Nil{}}}, Con{Con{t2, Con{Sd.Byte.from_u32(49), Nil{}}}, Con{Con{t2, Con{t11, Nil{}}}, Con{Con{Sd.Byte.from_u32(40), Con{Sd.Byte.from_u32(41), Nil{}}}, Con{Con{t3, Con{t4, Con{t5, Con{t1, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(70), Con{t12, Con{t6, Con{Sd.Byte.from_u32(115), Con{t1, Nil{}}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(78), Con{Sd.Byte.from_u32(105), Con{t6, Nil{}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(67), Con{t7, Con{Sd.Byte.from_u32(110), Nil{}}}}}, Con{Con{Sd.Byte.from_u32(90), Con{t1, Con{t4, Con{t7, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(83), Con{t5, Con{t9, Con{t9, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(85), Con{Sd.Byte.from_u32(51), Con{t11, Nil{}}}}, Con{Con{t3, Con{t5, Con{Sd.Byte.from_u32(112), Con{t6, Con{t1, Nil{}}}}}}, Con{Con{Sd.Byte.from_u32(76), Con{t3, Nil{}}}, Con{Con{Sd.Byte.from_u32(69), Con{t2, Nil{}}}, Con{Con{Sd.Byte.from_u32(71), Con{t3, Nil{}}}, Con{Con{t8, Con{t7, Con{t4, Con{t10, Con{Sd.Byte.from_u32(46), Con{t12, Con{t10, Con{t9, Nil{}}}}}}}}}, Nil{}}}}}}}}}}}}}}}}}, x)), Bool.not(Sd.Names.has(Con{Con{t2, Con{Sd.Byte.from_u32(48), Nil{}}}, Con{Con{t2, Con{Sd.Byte.from_u32(49), Nil{}}}, Con{Con{t2, Con{t11, Nil{}}}, Con{Con{Sd.Byte.from_u32(40), Con{Sd.Byte.from_u32(41), Nil{}}}, Con{Con{t3, Con{t4, Con{t5, Con{t1, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(70), Con{t12, Con{t6, Con{Sd.Byte.from_u32(115), Con{t1, Nil{}}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(78), Con{Sd.Byte.from_u32(105), Con{t6, Nil{}}}}}, Con{Con{t8, Con{Sd.Byte.from_u32(67), Con{t7, Con{Sd.Byte.from_u32(110), Nil{}}}}}, Con{Con{Sd.Byte.from_u32(90), Con{t1, Con{t4, Con{t7, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(83), Con{t5, Con{t9, Con{t9, Nil{}}}}}, Con{Con{Sd.Byte.from_u32(85), Con{Sd.Byte.from_u32(51), Con{t11, Nil{}}}}, Con{Con{t3, Con{t5, Con{Sd.Byte.from_u32(112), Con{t6, Con{t1, Nil{}}}}}}, Con{Con{Sd.Byte.from_u32(76), Con{t3, Nil{}}}, Con{Con{Sd.Byte.from_u32(69), Con{t2, Nil{}}}, Con{Con{Sd.Byte.from_u32(71), Con{t3, Nil{}}}, Con{Con{t8, Con{t7, Con{t4, Con{t10, Con{Sd.Byte.from_u32(46), Con{t12, Con{t10, Con{t9, Nil{}}}}}}}}}, Nil{}}}}}}}}}}}}}}}}}, y)))))), y0 => Pm.Ren.ok.go(as, bs), h), k) : {Pm.Ren.at(Sd.Name.is_eq(g, x), Sd.Name.is_eq(g, y), x, y, Pm.Ren.go(as, bs, g)) == _ : List<&2, Word(8n)>}; at.go(Sd.Name.is_eq(g, x), Sd.Name.is_eq(g, y), x, y, Pm.Ren.go(as, bs, g), avoid(as, bs, k, x, K1.p2.fst(K1.No(Sd.Names.has(as, x)), K1.No(Sd.Names.has(bs, x)), fx), K1.p2.snd(K1.No(Sd.Names.has(as, x)), K1.No(Sd.Names.has(bs, x)), fx), e12), avoid(as, bs, k, y, K1.p2.fst(K1.No(Sd.Names.has(as, y)), K1.No(Sd.Names.has(bs, y)), fy), K1.p2.snd(K1.No(Sd.Names.has(as, y)), K1.No(Sd.Names.has(bs, y)), fy), e22)))); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @b12: Bool -> @b22: Bool -> @+e12: {Sd.Name.is_eq(k, x) == b12 : Bool} -> @+e22: {Sd.Name.is_eq(k, y) == b22 : Bool} -> @hd2: Head(x, y, as, bs) -> {Pm.Ren.go(Con{x, as}, Con{y, bs}, Pm.Ren.at(b12, b22, x, y, Pm.Ren.go(as, bs, k))) == k : List<&2, Word(8n)>}}(Sd.Name.is_eq(k, x), Sd.Name.is_eq(k, y), {==}, {==}, head.of(x, as, y, bs, h))

# FACT: r undoes itself
def inv(+r: Pm.Ren, +h: Ok(r), +k: List<&2, Word(8n)>) -> {Pm.Ren.name(r, Pm.Ren.name(r, k)) == k : List<&2, Word(8n)>}:
  match r:
    case Pm.Ren{+a, +b}:
      inv.go(a, b, h, k)

# FACT: r tells two names apart as they were
def inj(+r: Pm.Ren, +h: Ok(r), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(Pm.Ren.name(r, j), Pm.Ren.name(r, k)) == Sd.Name.is_eq(j, k) : Bool}:
  +t2 = Pm.Ren.name(r, j)
  +t1 = Pm.Ren.name(r, k)
  By.bool.of(Sd.Name.is_eq(t2, t1), c => {c == Sd.Name.is_eq(j, k) : Bool}, +e => (+same = Np.name.eq(t2, t1, e); +jk = Equal.trans(List<&2, Word(8n)>, j, Pm.Ren.name(r, t2), k, Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, t2), j, inv(r, h, j)), (%Equal.sym(List<&2, Word(8n)>, t2, t1, same) : {Pm.Ren.name(r, _) == k : List<&2, Word(8n)>}; inv(r, h, k))); %Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(_, k) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k))), e => Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Np.name.ne(j, k, jk => K1.ft(Empty, (%e : {True{} == _ : Bool}; (%Equal.sym(List<&2, Word(8n)>, j, k, jk) : {True{} == Sd.Name.is_eq(Pm.Ren.name(r, _), t1) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(t1, t1), True{}, Np.name.refl(t1))))))))

# FACT: r undoes itself on a list of names
def names.inv(+r: Pm.Ren, +h: Ok(r), ks: List<&2, List<&2, Word(8n)>>) -> {Pm.Ren.names(r, Pm.Ren.names(r, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, inv(r, h, k)) : {Con{_, Pm.Ren.names(r, Pm.Ren.names(r, rest))} == ks : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, rest)), rest, names.inv(r, h, rest)) : {Con{k, _} == ks : List<&2, List<&2, Word(8n)>>}
      {==}
