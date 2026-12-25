import Base
import ../../Compiler/shared/wasm/kit.bend as K
import ./run_ends_size.bend as Z

# The order on many labels
# ========================
#
# A run replaces one label by many smaller ones (Lean: DM, the order of Dershowitz and Manna).
# Labels are compared in full, so the order is: sort both lists, the largest label first, and
# compare them from the left. sort is by insertion, and an insertion on both sides changes no
# comparison, so the laws of the order are equations on insertion.

# Comparisons
# -----------

def Cmp.flip(o: Cmp) -> Cmp:
  match o:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

# what the comparisons of a with b and of b with c say of a with c
def Trans(p: Cmp, q: Cmp, r: Cmp) -> Data:
  match p q:
    case LT{} LT{}:
      {r == LT{} : Cmp}
    case LT{} EQ{}:
      {r == LT{} : Cmp}
    case LT{} GT{}:
      Unit
    case EQ{} LT{}:
      {r == LT{} : Cmp}
    case EQ{} EQ{}:
      {r == EQ{} : Cmp}
    case EQ{} GT{}:
      {r == GT{} : Cmp}
    case GT{} LT{}:
      Unit
    case GT{} EQ{}:
      {r == GT{} : Cmp}
    case GT{} GT{}:
      {r == GT{} : Cmp}

def then.trans(p: Cmp, q: Cmp, -r: Cmp, p2: Cmp, q2: Cmp, -r2: Cmp, h: Trans(p, q, r), h2: Trans(p2, q2, r2)) -> Trans(Z.Label.then(p, p2), Z.Label.then(q, q2), Z.Label.then(r, r2)):
  match p q p2 q2:
    case LT{} LT{} LT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} LT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} LT{} GT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} EQ{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} EQ{} GT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} GT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} GT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} LT{} GT{} GT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} LT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} LT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} LT{} GT{}:
      Unit{}
    case LT{} EQ{} EQ{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} EQ{} GT{}:
      Unit{}
    case LT{} EQ{} GT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} GT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case LT{} EQ{} GT{} GT{}:
      Unit{}
    case LT{} GT{} LT{} LT{}:
      Unit{}
    case LT{} GT{} LT{} EQ{}:
      Unit{}
    case LT{} GT{} LT{} GT{}:
      Unit{}
    case LT{} GT{} EQ{} LT{}:
      Unit{}
    case LT{} GT{} EQ{} EQ{}:
      Unit{}
    case LT{} GT{} EQ{} GT{}:
      Unit{}
    case LT{} GT{} GT{} LT{}:
      Unit{}
    case LT{} GT{} GT{} EQ{}:
      Unit{}
    case LT{} GT{} GT{} GT{}:
      Unit{}
    case EQ{} LT{} LT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} LT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} LT{} GT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} EQ{} LT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} EQ{} GT{}:
      %Equal.sym(Cmp, r, LT{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      {==}
    case EQ{} LT{} GT{} LT{}:
      Unit{}
    case EQ{} LT{} GT{} EQ{}:
      Unit{}
    case EQ{} LT{} GT{} GT{}:
      Unit{}
    case EQ{} EQ{} LT{} LT{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      h2
    case EQ{} EQ{} LT{} EQ{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      h2
    case EQ{} EQ{} LT{} GT{}:
      Unit{}
    case EQ{} EQ{} EQ{} LT{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == LT{} : Cmp}
      h2
    case EQ{} EQ{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == EQ{} : Cmp}
      h2
    case EQ{} EQ{} EQ{} GT{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      h2
    case EQ{} EQ{} GT{} LT{}:
      Unit{}
    case EQ{} EQ{} GT{} EQ{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      h2
    case EQ{} EQ{} GT{} GT{}:
      %Equal.sym(Cmp, r, EQ{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      h2
    case EQ{} GT{} LT{} LT{}:
      Unit{}
    case EQ{} GT{} LT{} EQ{}:
      Unit{}
    case EQ{} GT{} LT{} GT{}:
      Unit{}
    case EQ{} GT{} EQ{} LT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case EQ{} GT{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case EQ{} GT{} EQ{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case EQ{} GT{} GT{} LT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case EQ{} GT{} GT{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case EQ{} GT{} GT{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} LT{} LT{} LT{}:
      Unit{}
    case GT{} LT{} LT{} EQ{}:
      Unit{}
    case GT{} LT{} LT{} GT{}:
      Unit{}
    case GT{} LT{} EQ{} LT{}:
      Unit{}
    case GT{} LT{} EQ{} EQ{}:
      Unit{}
    case GT{} LT{} EQ{} GT{}:
      Unit{}
    case GT{} LT{} GT{} LT{}:
      Unit{}
    case GT{} LT{} GT{} EQ{}:
      Unit{}
    case GT{} LT{} GT{} GT{}:
      Unit{}
    case GT{} EQ{} LT{} LT{}:
      Unit{}
    case GT{} EQ{} LT{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} EQ{} LT{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} EQ{} EQ{} LT{}:
      Unit{}
    case GT{} EQ{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} EQ{} EQ{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} EQ{} GT{} LT{}:
      Unit{}
    case GT{} EQ{} GT{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} EQ{} GT{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} LT{} LT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} LT{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} LT{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} EQ{} LT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} EQ{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} EQ{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} GT{} LT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} GT{} EQ{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}
    case GT{} GT{} GT{} GT{}:
      %Equal.sym(Cmp, r, GT{}, h) : {Z.Label.then(_, r2) == GT{} : Cmp}
      {==}

def then.flip(p: Cmp, -q: Cmp, -r: Cmp, h: {q == Cmp.flip(p) : Cmp}, -s: Cmp, g: {s == Cmp.flip(r) : Cmp}) -> {Z.Label.then(q, s) == Cmp.flip(Z.Label.then(p, r)) : Cmp}:
  match p:
    case LT{}:
      %Equal.sym(Cmp, q, Cmp.flip(LT{}), h) : {Z.Label.then(_, s) == Cmp.flip(Z.Label.then(LT{}, r)) : Cmp}
      {==}
    case EQ{}:
      %Equal.sym(Cmp, q, Cmp.flip(EQ{}), h) : {Z.Label.then(_, s) == Cmp.flip(Z.Label.then(EQ{}, r)) : Cmp}
      g
    case GT{}:
      %Equal.sym(Cmp, q, Cmp.flip(GT{}), h) : {Z.Label.then(_, s) == Cmp.flip(Z.Label.then(GT{}, r)) : Cmp}
      {==}

def first.lt(q: Cmp) -> Trans(LT{}, q, LT{}):
  match q:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Unit{}

def last.gt(p: Cmp) -> Trans(p, GT{}, GT{}):
  match p:
    case LT{}:
      Unit{}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def nat.trans(a: Nat, b: Nat, c: Nat) -> Trans(Nat.cmp(a, b), Nat.cmp(b, c), Nat.cmp(a, c)):
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+_:
      {==}
    case 0n 1n+_ 0n:
      Unit{}
    case 0n 1n+(+b) 1n+(+c):
      first.lt(Nat.cmp(b, c))
    case 1n+_ 0n 0n:
      {==}
    case 1n+_ 0n 1n+_:
      Unit{}
    case 1n+(+a) 1n+(+b) 0n:
      last.gt(Nat.cmp(a, b))
    case 1n+a 1n+b 1n+c:
      nat.trans(a, b, c)

def nat.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == Cmp.flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      nat.flip(a, b)

def absurd(-G: Data, o: Cmp, n: {Cmp.is_eq(o) == False{} : Bool}, h: {o == EQ{} : Cmp}) -> G:
  K.ft(G, (%h : {Cmp.is_eq(_) == False{} : Bool}; n))

def is.eq(-o: Cmp, h: {o == EQ{} : Cmp}) -> {Cmp.is_eq(o) == True{} : Bool}:
  %Equal.sym(Cmp, o, EQ{}, h) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

# Labels
# ------

def label.trans(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>) -> Trans(Z.Label.cmp(a, b), Z.Label.cmp(b, c), Z.Label.cmp(a, c)):
  match a b c:
    case Nil{} Nil{} Nil{}:
      {==}
    case Nil{} Nil{} Con{_, _}:
      {==}
    case Nil{} Con{_, _} Nil{}:
      Unit{}
    case Nil{} Con{+y, +ys} Con{+z, +zs}:
      first.lt(Z.Label.cmp(Con{y, ys}, Con{z, zs}))
    case Con{_, _} Nil{} Nil{}:
      {==}
    case Con{_, _} Nil{} Con{_, _}:
      Unit{}
    case Con{+x, +xs} Con{+y, +ys} Nil{}:
      last.gt(Z.Label.cmp(Con{x, xs}, Con{y, ys}))
    case Con{+x, +xs} Con{+y, +ys} Con{+z, +zs}:
      then.trans(Nat.cmp(x, y), Nat.cmp(y, z), Nat.cmp(x, z), Z.Label.cmp(xs, ys), Z.Label.cmp(ys, zs), Z.Label.cmp(xs, zs), nat.trans(x, y, z), label.trans(xs, ys, zs))

def label.flip(+a: List<&2, Nat>, +b: List<&2, Nat>) -> {Z.Label.cmp(b, a) == Cmp.flip(Z.Label.cmp(a, b)) : Cmp}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      then.flip(Nat.cmp(x, y), Nat.cmp(y, x), Z.Label.cmp(xs, ys), nat.flip(x, y), Z.Label.cmp(ys, xs), label.flip(xs, ys))

def label.refl(+a: List<&2, Nat>) -> {Z.Label.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Nat.cmp(x, x), EQ{}, K.cmp.refl(x)) : {Z.Label.then(_, Z.Label.cmp(xs, xs)) == EQ{} : Cmp}
      label.refl(xs)

def label.eq.at(p: Cmp, +x: Nat, -y: Nat, +xs: List<&2, Nat>, -ys: List<&2, Nat>, ep: {Nat.cmp(x, y) == p : Cmp}, h: {Z.Label.then(p, Z.Label.cmp(xs, ys)) == EQ{} : Cmp}, r: @z: {Z.Label.cmp(xs, ys) == EQ{} : Cmp} -> {xs == ys : List<&2, Nat>}, e: @z: {Nat.cmp(x, y) == EQ{} : Cmp} -> {x == y : Nat}) -> {Con{x, xs} == Con{y, ys} : List<&2, Nat>}:
  match p:
    case EQ{}:
      %e(ep) : {Con{x, xs} == Con{_, ys} : List<&2, Nat>}
      %r(h) : {Con{x, xs} == Con{x, _} : List<&2, Nat>}
      {==}
    case LT{}:
      absurd({Con{x, xs} == Con{y, ys} : List<&2, Nat>}, LT{}, {==}, h)
    case GT{}:
      absurd({Con{x, xs} == Con{y, ys} : List<&2, Nat>}, GT{}, {==}, h)

def label.eq(+a: List<&2, Nat>, +b: List<&2, Nat>, h: {Z.Label.cmp(a, b) == EQ{} : Cmp}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      absurd({Nil{} == Con{y, ys} : List<&2, Nat>}, LT{}, {==}, h)
    case Con{+x, +xs} Nil{}:
      absurd({Con{x, xs} == Nil{} : List<&2, Nat>}, GT{}, {==}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      label.eq.at(Nat.cmp(x, y), x, y, xs, ys, {==}, h, z => label.eq(xs, ys, z), z => K.eq.nat(x, y, is.eq(Nat.cmp(x, y), z)))

# Lists of labels
# ---------------

def Labels.cmp(a: List<&2, List<&2, Nat>>, b: List<&2, List<&2, Nat>>) -> Cmp:
  match a b:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{x, xs} Con{y, ys}:
      Z.Label.then(Z.Label.cmp(x, y), Labels.cmp(xs, ys))

def labels.trans(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>) -> Trans(Labels.cmp(a, b), Labels.cmp(b, c), Labels.cmp(a, c)):
  match a b c:
    case Nil{} Nil{} Nil{}:
      {==}
    case Nil{} Nil{} Con{_, _}:
      {==}
    case Nil{} Con{_, _} Nil{}:
      Unit{}
    case Nil{} Con{+y, +ys} Con{+z, +zs}:
      first.lt(Labels.cmp(Con{y, ys}, Con{z, zs}))
    case Con{_, _} Nil{} Nil{}:
      {==}
    case Con{_, _} Nil{} Con{_, _}:
      Unit{}
    case Con{+x, +xs} Con{+y, +ys} Nil{}:
      last.gt(Labels.cmp(Con{x, xs}, Con{y, ys}))
    case Con{+x, +xs} Con{+y, +ys} Con{+z, +zs}:
      then.trans(Z.Label.cmp(x, y), Z.Label.cmp(y, z), Z.Label.cmp(x, z), Labels.cmp(xs, ys), Labels.cmp(ys, zs), Labels.cmp(xs, zs), label.trans(x, y, z), labels.trans(xs, ys, zs))

def labels.flip(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> {Labels.cmp(b, a) == Cmp.flip(Labels.cmp(a, b)) : Cmp}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      then.flip(Z.Label.cmp(x, y), Z.Label.cmp(y, x), Labels.cmp(xs, ys), label.flip(x, y), Labels.cmp(ys, xs), labels.flip(xs, ys))

def labels.refl(+a: List<&2, List<&2, Nat>>) -> {Labels.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Z.Label.cmp(x, x), EQ{}, label.refl(x)) : {Z.Label.then(_, Labels.cmp(xs, xs)) == EQ{} : Cmp}
      labels.refl(xs)

def labels.eq.at(p: Cmp, +x: List<&2, Nat>, -y: List<&2, Nat>, +xs: List<&2, List<&2, Nat>>, -ys: List<&2, List<&2, Nat>>, ep: {Z.Label.cmp(x, y) == p : Cmp}, h: {Z.Label.then(p, Labels.cmp(xs, ys)) == EQ{} : Cmp}, r: @z: {Labels.cmp(xs, ys) == EQ{} : Cmp} -> {xs == ys : List<&2, List<&2, Nat>>}, e: @z: {Z.Label.cmp(x, y) == EQ{} : Cmp} -> {x == y : List<&2, Nat>}) -> {Con{x, xs} == Con{y, ys} : List<&2, List<&2, Nat>>}:
  match p:
    case EQ{}:
      %e(ep) : {Con{x, xs} == Con{_, ys} : List<&2, List<&2, Nat>>}
      %r(h) : {Con{x, xs} == Con{x, _} : List<&2, List<&2, Nat>>}
      {==}
    case LT{}:
      absurd({Con{x, xs} == Con{y, ys} : List<&2, List<&2, Nat>>}, LT{}, {==}, h)
    case GT{}:
      absurd({Con{x, xs} == Con{y, ys} : List<&2, List<&2, Nat>>}, GT{}, {==}, h)

def labels.eq(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: {Labels.cmp(a, b) == EQ{} : Cmp}) -> {a == b : List<&2, List<&2, Nat>>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      absurd({Nil{} == Con{y, ys} : List<&2, List<&2, Nat>>}, LT{}, {==}, h)
    case Con{+x, +xs} Nil{}:
      absurd({Con{x, xs} == Nil{} : List<&2, List<&2, Nat>>}, GT{}, {==}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      labels.eq.at(Z.Label.cmp(x, y), x, y, xs, ys, {==}, h, z => labels.eq(xs, ys, z), z => label.eq(x, y, z))

# Insertion
# ---------

def Labels.put(b: Bool, x: List<&2, Nat>, y: List<&2, Nat>, rest: List<&2, List<&2, Nat>>, more: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match b:
    case True{}:
      Con{y, more}
    case False{}:
      Con{x, Con{y, rest}}

# x in front of the first label that is not larger
def Labels.ins(+x: List<&2, Nat>, m: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match m:
    case Nil{}:
      Con{x, Nil{}}
    case Con{+y, +rest}:
      Labels.put(Cmp.is_lt(Z.Label.cmp(x, y)), x, y, rest, Labels.ins(x, rest))

# the labels xs put into m
def Labels.adds(xs: List<&2, List<&2, Nat>>, m: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}:
      m
    case Con{+x, rest}:
      Labels.ins(x, Labels.adds(rest, m))

def Labels.sort(xs: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  Labels.adds(xs, Nil{})

def ins.on(+x: List<&2, Nat>, +y: List<&2, Nat>, +rest: List<&2, List<&2, Nat>>, h: {Z.Label.cmp(x, y) == LT{} : Cmp}) -> {Labels.ins(x, Con{y, rest}) == Con{y, Labels.ins(x, rest)} : List<&2, List<&2, Nat>>}:
  %Equal.sym(Cmp, Z.Label.cmp(x, y), LT{}, h) : {Labels.put(Cmp.is_lt(_), x, y, rest, Labels.ins(x, rest)) == Con{y, Labels.ins(x, rest)} : List<&2, List<&2, Nat>>}
  {==}

def ins.off(+x: List<&2, Nat>, +y: List<&2, Nat>, +rest: List<&2, List<&2, Nat>>, h: {Cmp.is_lt(Z.Label.cmp(x, y)) == False{} : Bool}) -> {Labels.ins(x, Con{y, rest}) == Con{x, Con{y, rest}} : List<&2, List<&2, Nat>>}:
  %Equal.sym(Bool, Cmp.is_lt(Z.Label.cmp(x, y)), False{}, h) : {Labels.put(_, x, y, rest, Labels.ins(x, rest)) == Con{x, Con{y, rest}} : List<&2, List<&2, Nat>>}
  {==}

def is.lt(o: Cmp, h: {Cmp.is_lt(o) == True{} : Bool}) -> {o == LT{} : Cmp}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

def not.lt(-o: Cmp, -p: Cmp, e: {o == p : Cmp}, h: {Cmp.is_lt(p) == False{} : Bool}) -> {Cmp.is_lt(o) == False{} : Bool}:
  %Equal.sym(Cmp, o, p, e) : {Cmp.is_lt(_) == False{} : Bool}
  h

def flip.of(-o: Cmp, -p: Cmp, e: {o == p : Cmp}) -> {Cmp.flip(o) == Cmp.flip(p) : Cmp}:
  %e : {Cmp.flip(o) == Cmp.flip(_) : Cmp}
  {==}

def trans.lt.at(-p: Cmp, -q: Cmp, -r: Cmp, ep: {p == LT{} : Cmp}, eq: {q == LT{} : Cmp}, t: Trans(p, q, r)) -> Trans(LT{}, LT{}, r):
  %ep : Trans(_, LT{}, r)
  %eq : Trans(p, _, r)
  t

def trans.lt(-p: Cmp, -q: Cmp, -r: Cmp, ep: {p == LT{} : Cmp}, eq: {q == LT{} : Cmp}, t: Trans(p, q, r)) -> {r == LT{} : Cmp}:
  trans.lt.at(p, q, r, ep, eq, t)

# two labels in front of the same rest
def swap.top(o: Cmp, +x: List<&2, Nat>, +y: List<&2, Nat>, +r: List<&2, List<&2, Nat>>, +eo: {Z.Label.cmp(x, y) == o : Cmp}, gx: {Labels.ins(x, r) == Con{x, r} : List<&2, List<&2, Nat>>}, gy: {Labels.ins(y, r) == Con{y, r} : List<&2, List<&2, Nat>>}) -> {Labels.ins(x, Con{y, r}) == Labels.ins(y, Con{x, r}) : List<&2, List<&2, Nat>>}:
  match o:
    case LT{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, r}), Con{y, Labels.ins(x, r)}, ins.on(x, y, r, eo)) : {_ == Labels.ins(y, Con{x, r}) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, r), Con{x, r}, gx) : {Con{y, _} == Labels.ins(y, Con{x, r}) : List<&2, List<&2, Nat>>}
      Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{x, r}), Con{y, Con{x, r}}, ins.off(y, x, r, not.lt(Z.Label.cmp(y, x), GT{}, Equal.trans(Cmp, Z.Label.cmp(y, x), Cmp.flip(Z.Label.cmp(x, y)), GT{}, label.flip(x, y), flip.of(Z.Label.cmp(x, y), LT{}, eo)), {==})))
    case EQ{}:
      %label.eq(x, y, eo) : {Labels.ins(x, Con{_, r}) == Labels.ins(_, Con{x, r}) : List<&2, List<&2, Nat>>}
      {==}
    case GT{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, r}), Con{x, Con{y, r}}, ins.off(x, y, r, not.lt(Z.Label.cmp(x, y), GT{}, eo, {==}))) : {_ == Labels.ins(y, Con{x, r}) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{x, r}), Con{x, Labels.ins(y, r)}, ins.on(y, x, r, Equal.trans(Cmp, Z.Label.cmp(y, x), Cmp.flip(Z.Label.cmp(x, y)), LT{}, label.flip(x, y), flip.of(Z.Label.cmp(x, y), GT{}, eo)))) : {Con{x, Con{y, r}} == _ : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, r), Con{y, r}, gy) : {Con{x, Con{y, r}} == Con{x, _} : List<&2, List<&2, Nat>>}
      {==}

# x < z and y not < z
def under.over(o: Cmp, +x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, +h: {Z.Label.cmp(x, z) == LT{} : Cmp}, eo: {Z.Label.cmp(y, z) == o : Cmp}, n: {Cmp.is_lt(o) == False{} : Bool}) -> {Z.Label.cmp(x, y) == LT{} : Cmp}:
  match o:
    case LT{}:
      K.ft({Z.Label.cmp(x, y) == LT{} : Cmp}, n)
    case EQ{}:
      %Equal.sym(List<&2, Nat>, y, z, label.eq(y, z, eo)) : {Z.Label.cmp(x, _) == LT{} : Cmp}
      h
    case GT{}:
      trans.lt(Z.Label.cmp(x, z), Z.Label.cmp(z, y), Z.Label.cmp(x, y), h, Equal.trans(Cmp, Z.Label.cmp(z, y), Cmp.flip(Z.Label.cmp(y, z)), LT{}, label.flip(y, z), flip.of(Z.Label.cmp(y, z), GT{}, eo)), label.trans(x, z, y))

def swap.mix(+x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, +r: List<&2, List<&2, Nat>>, +hx: {Z.Label.cmp(x, z) == LT{} : Cmp}, +ny: {Cmp.is_lt(Z.Label.cmp(y, z)) == False{} : Bool}) -> {Labels.ins(x, Labels.ins(y, Con{z, r})) == Labels.ins(y, Labels.ins(x, Con{z, r})) : List<&2, List<&2, Nat>>}:
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{z, r}), Con{y, Con{z, r}}, ins.off(y, z, r, ny)) : {Labels.ins(x, _) == Labels.ins(y, Labels.ins(x, Con{z, r})) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, Con{z, r}}), Con{y, Labels.ins(x, Con{z, r})}, ins.on(x, y, Con{z, r}, under.over(Z.Label.cmp(y, z), x, y, z, hx, {==}, ny))) : {_ == Labels.ins(y, Labels.ins(x, Con{z, r})) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, r}), Con{z, Labels.ins(x, r)}, ins.on(x, z, r, hx)) : {Con{y, _} == Labels.ins(y, _) : List<&2, List<&2, Nat>>}
  Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{z, Labels.ins(x, r)}), Con{y, Con{z, Labels.ins(x, r)}}, ins.off(y, z, Labels.ins(x, r), ny))

def swap.if(a: Bool, b: Bool, +x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, +r: List<&2, List<&2, Nat>>, +ea: {Cmp.is_lt(Z.Label.cmp(x, z)) == a : Bool}, +eb: {Cmp.is_lt(Z.Label.cmp(y, z)) == b : Bool}, ih: {Labels.ins(x, Labels.ins(y, r)) == Labels.ins(y, Labels.ins(x, r)) : List<&2, List<&2, Nat>>}) -> {Labels.ins(x, Labels.ins(y, Con{z, r})) == Labels.ins(y, Labels.ins(x, Con{z, r})) : List<&2, List<&2, Nat>>}:
  match a b:
    case True{} True{}:
      +hx = {is.lt(Z.Label.cmp(x, z), ea) : {Z.Label.cmp(x, z) == LT{} : Cmp}}
      +hy = {is.lt(Z.Label.cmp(y, z), eb) : {Z.Label.cmp(y, z) == LT{} : Cmp}}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{z, r}), Con{z, Labels.ins(y, r)}, ins.on(y, z, r, hy)) : {Labels.ins(x, _) == Labels.ins(y, Labels.ins(x, Con{z, r})) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, r}), Con{z, Labels.ins(x, r)}, ins.on(x, z, r, hx)) : {Labels.ins(x, Con{z, Labels.ins(y, r)}) == Labels.ins(y, _) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, Labels.ins(y, r)}), Con{z, Labels.ins(x, Labels.ins(y, r))}, ins.on(x, z, Labels.ins(y, r), hx)) : {_ == Labels.ins(y, Con{z, Labels.ins(x, r)}) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{z, Labels.ins(x, r)}), Con{z, Labels.ins(y, Labels.ins(x, r))}, ins.on(y, z, Labels.ins(x, r), hy)) : {Con{z, Labels.ins(x, Labels.ins(y, r))} == _ : List<&2, List<&2, Nat>>}
      %ih : {Con{z, Labels.ins(x, Labels.ins(y, r))} == Con{z, _} : List<&2, List<&2, Nat>>}
      {==}
    case True{} False{}:
      swap.mix(x, y, z, r, is.lt(Z.Label.cmp(x, z), ea), eb)
    case False{} True{}:
      Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Labels.ins(x, Con{z, r})), Labels.ins(x, Labels.ins(y, Con{z, r})), swap.mix(y, x, z, r, is.lt(Z.Label.cmp(y, z), eb), ea))
    case False{} False{}:
      +gx = {ins.off(x, z, r, ea) : {Labels.ins(x, Con{z, r}) == Con{x, Con{z, r}} : List<&2, List<&2, Nat>>}}
      +gy = {ins.off(y, z, r, eb) : {Labels.ins(y, Con{z, r}) == Con{y, Con{z, r}} : List<&2, List<&2, Nat>>}}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, r}), Con{x, Con{z, r}}, gx) : {Labels.ins(x, Labels.ins(y, Con{z, r})) == Labels.ins(y, _) : List<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(y, Con{z, r}), Con{y, Con{z, r}}, gy) : {Labels.ins(x, _) == Labels.ins(y, Con{x, Con{z, r}}) : List<&2, List<&2, Nat>>}
      swap.top(Z.Label.cmp(x, y), x, y, Con{z, r}, {==}, gx, gy)

# the order of two insertions does not matter
def ins.swap(+x: List<&2, Nat>, +y: List<&2, Nat>, m: List<&2, List<&2, Nat>>) -> {Labels.ins(x, Labels.ins(y, m)) == Labels.ins(y, Labels.ins(x, m)) : List<&2, List<&2, Nat>>}:
  match m:
    case Nil{}:
      swap.top(Z.Label.cmp(x, y), x, y, Nil{}, {==}, {==}, {==})
    case Con{+z, +r}:
      swap.if(Cmp.is_lt(Z.Label.cmp(x, z)), Cmp.is_lt(Z.Label.cmp(y, z)), x, y, z, r, {==}, {==}, ins.swap(x, y, r))

def then.first(-o: Cmp, -p: Cmp, -r: Cmp, e: {o == p : Cmp}, h: {Z.Label.then(p, r) == p : Cmp}) -> {Z.Label.then(o, r) == p : Cmp}:
  %Equal.sym(Cmp, o, p, e) : {Z.Label.then(_, r) == p : Cmp}
  h

def ins.nil(b: Bool, +x: List<&2, Nat>, +z: List<&2, Nat>, +r: List<&2, List<&2, Nat>>, eb: {Cmp.is_lt(Z.Label.cmp(x, z)) == b : Bool}) -> {Labels.cmp(Con{x, Nil{}}, Labels.ins(x, Con{z, r})) == LT{} : Cmp}:
  match b:
    case True{}:
      +h = {is.lt(Z.Label.cmp(x, z), eb) : {Z.Label.cmp(x, z) == LT{} : Cmp}}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, r}), Con{z, Labels.ins(x, r)}, ins.on(x, z, r, h)) : {Labels.cmp(Con{x, Nil{}}, _) == LT{} : Cmp}
      then.first(Z.Label.cmp(x, z), LT{}, Labels.cmp(Nil{}, Labels.ins(x, r)), h, {==})
    case False{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, r}), Con{x, Con{z, r}}, ins.off(x, z, r, eb)) : {Labels.cmp(Con{x, Nil{}}, _) == LT{} : Cmp}
      %Equal.sym(Cmp, Z.Label.cmp(x, x), EQ{}, label.refl(x)) : {Z.Label.then(_, LT{}) == LT{} : Cmp}
      {==}

def flip.both(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +d: List<&2, List<&2, Nat>>, h: {Labels.cmp(b, a) == Labels.cmp(d, c) : Cmp}) -> {Labels.cmp(a, b) == Labels.cmp(c, d) : Cmp}:
  %Equal.sym(Cmp, Labels.cmp(a, b), Cmp.flip(Labels.cmp(b, a)), labels.flip(b, a)) : {_ == Labels.cmp(c, d) : Cmp}
  %Equal.sym(Cmp, Labels.cmp(c, d), Cmp.flip(Labels.cmp(d, c)), labels.flip(d, c)) : {Cmp.flip(Labels.cmp(b, a)) == _ : Cmp}
  flip.of(Labels.cmp(b, a), Labels.cmp(d, c), h)

# x not < z, and x < y
def below.over(o: Cmp, +z: List<&2, Nat>, +x: List<&2, Nat>, +y: List<&2, Nat>, eo: {Z.Label.cmp(x, z) == o : Cmp}, n: {Cmp.is_lt(Z.Label.cmp(x, z)) == False{} : Bool}, +h: {Z.Label.cmp(x, y) == LT{} : Cmp}) -> {Z.Label.cmp(z, y) == LT{} : Cmp}:
  match o:
    case LT{}:
      K.ft({Z.Label.cmp(z, y) == LT{} : Cmp}, (%eo : {Cmp.is_lt(_) == False{} : Bool}; n))
    case EQ{}:
      %label.eq(x, z, eo) : {Z.Label.cmp(_, y) == LT{} : Cmp}
      h
    case GT{}:
      trans.lt(Z.Label.cmp(z, x), Z.Label.cmp(x, y), Z.Label.cmp(z, y), Equal.trans(Cmp, Z.Label.cmp(z, x), Cmp.flip(Z.Label.cmp(x, z)), LT{}, label.flip(x, z), flip.of(Z.Label.cmp(x, z), GT{}, eo)), h, label.trans(z, x, y))

# x < y, and x not < z
def cmp.mix(+x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, +m: List<&2, List<&2, Nat>>, +n: List<&2, List<&2, Nat>>, +hy: {Z.Label.cmp(x, y) == LT{} : Cmp}, +nz: {Cmp.is_lt(Z.Label.cmp(x, z)) == False{} : Bool}) -> {Labels.cmp(Labels.ins(x, Con{z, n}), Labels.ins(x, Con{y, m})) == Labels.cmp(Con{z, n}, Con{y, m}) : Cmp}:
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, n}), Con{x, Con{z, n}}, ins.off(x, z, n, nz)) : {Labels.cmp(_, Labels.ins(x, Con{y, m})) == Labels.cmp(Con{z, n}, Con{y, m}) : Cmp}
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, m}), Con{y, Labels.ins(x, m)}, ins.on(x, y, m, hy)) : {Labels.cmp(Con{x, Con{z, n}}, _) == Labels.cmp(Con{z, n}, Con{y, m}) : Cmp}
  Equal.trans(Cmp, Labels.cmp(Con{x, Con{z, n}}, Con{y, Labels.ins(x, m)}), LT{}, Labels.cmp(Con{z, n}, Con{y, m}),
    then.first(Z.Label.cmp(x, y), LT{}, Labels.cmp(Con{z, n}, Labels.ins(x, m)), hy, {==}),
    Equal.sym(Cmp, Labels.cmp(Con{z, n}, Con{y, m}), LT{}, then.first(Z.Label.cmp(z, y), LT{}, Labels.cmp(n, m), below.over(Z.Label.cmp(x, z), z, x, y, {==}, nz, hy), {==})))

def cmp.if(a: Bool, b: Bool, +x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, +m: List<&2, List<&2, Nat>>, +n: List<&2, List<&2, Nat>>, ea: {Cmp.is_lt(Z.Label.cmp(x, y)) == a : Bool}, eb: {Cmp.is_lt(Z.Label.cmp(x, z)) == b : Bool}, ih: {Labels.cmp(Labels.ins(x, m), Labels.ins(x, n)) == Labels.cmp(m, n) : Cmp}) -> {Labels.cmp(Labels.ins(x, Con{y, m}), Labels.ins(x, Con{z, n})) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}:
  match a b:
    case True{} True{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, m}), Con{y, Labels.ins(x, m)}, ins.on(x, y, m, is.lt(Z.Label.cmp(x, y), ea))) : {Labels.cmp(_, Labels.ins(x, Con{z, n})) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, n}), Con{z, Labels.ins(x, n)}, ins.on(x, z, n, is.lt(Z.Label.cmp(x, z), eb))) : {Labels.cmp(Con{y, Labels.ins(x, m)}, _) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}
      %ih : {Z.Label.then(Z.Label.cmp(y, z), Labels.cmp(Labels.ins(x, m), Labels.ins(x, n))) == Z.Label.then(Z.Label.cmp(y, z), _) : Cmp}
      {==}
    case False{} False{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{y, m}), Con{x, Con{y, m}}, ins.off(x, y, m, ea)) : {Labels.cmp(_, Labels.ins(x, Con{z, n})) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.ins(x, Con{z, n}), Con{x, Con{z, n}}, ins.off(x, z, n, eb)) : {Labels.cmp(Con{x, Con{y, m}}, _) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}
      %Equal.sym(Cmp, Z.Label.cmp(x, x), EQ{}, label.refl(x)) : {Z.Label.then(_, Labels.cmp(Con{y, m}, Con{z, n})) == Labels.cmp(Con{y, m}, Con{z, n}) : Cmp}
      {==}
    case False{} True{}:
      cmp.mix(x, z, y, n, m, is.lt(Z.Label.cmp(x, z), eb), ea)
    case True{} False{}:
      flip.both(Labels.ins(x, Con{y, m}), Labels.ins(x, Con{z, n}), Con{y, m}, Con{z, n}, cmp.mix(x, y, z, m, n, is.lt(Z.Label.cmp(x, y), ea), eb))

# an insertion on both sides changes no comparison
def ins.cmp(+x: List<&2, Nat>, m: List<&2, List<&2, Nat>>, n: List<&2, List<&2, Nat>>) -> {Labels.cmp(Labels.ins(x, m), Labels.ins(x, n)) == Labels.cmp(m, n) : Cmp}:
  match m n:
    case Nil{} Nil{}:
      labels.refl(Con{x, Nil{}})
    case Nil{} Con{+z, +r}:
      ins.nil(Cmp.is_lt(Z.Label.cmp(x, z)), x, z, r, {==})
    case Con{+z, +r} Nil{}:
      flip.both(Labels.ins(x, Con{z, r}), Con{x, Nil{}}, Con{z, r}, Nil{}, ins.nil(Cmp.is_lt(Z.Label.cmp(x, z)), x, z, r, {==}))
    case Con{+y, +m} Con{+z, +n}:
      cmp.if(Cmp.is_lt(Z.Label.cmp(x, y)), Cmp.is_lt(Z.Label.cmp(x, z)), x, y, z, m, n, {==}, {==}, ins.cmp(x, m, n))

# The order
# ---------

# a has no larger labels than b
def Le(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> Data:
  {Cmp.is_le(Labels.cmp(Labels.sort(a), Labels.sort(b))) == True{} : Bool}

# a is smaller than b
def Lt(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> Data:
  {Labels.cmp(Labels.sort(a), Labels.sort(b)) == LT{} : Cmp}

def adds.ins(xs: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +m: List<&2, List<&2, Nat>>) -> {Labels.adds(xs, Labels.ins(x, m)) == Labels.ins(x, Labels.adds(xs, m)) : List<&2, List<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.adds(rest, Labels.ins(x, m)), Labels.ins(x, Labels.adds(rest, m)), adds.ins(rest, x, m)) : {Labels.ins(y, _) == Labels.ins(x, Labels.ins(y, Labels.adds(rest, m))) : List<&2, List<&2, Nat>>}
      ins.swap(y, x, Labels.adds(rest, m))

def adds.swap(xs: List<&2, List<&2, Nat>>, +ys: List<&2, List<&2, Nat>>, +m: List<&2, List<&2, Nat>>) -> {Labels.adds(xs, Labels.adds(ys, m)) == Labels.adds(ys, Labels.adds(xs, m)) : List<&2, List<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, List<&2, Nat>>, Labels.adds(ys, Labels.ins(x, Labels.adds(rest, m))), Labels.ins(x, Labels.adds(ys, Labels.adds(rest, m))), adds.ins(ys, x, Labels.adds(rest, m))) : {Labels.ins(x, Labels.adds(rest, Labels.adds(ys, m))) == _ : List<&2, List<&2, Nat>>}
      %adds.swap(rest, ys, m) : {Labels.ins(x, Labels.adds(rest, Labels.adds(ys, m))) == Labels.ins(x, _) : List<&2, List<&2, Nat>>}
      {==}

def adds.app(xs: List<&2, List<&2, Nat>>, +ys: List<&2, List<&2, Nat>>, +m: List<&2, List<&2, Nat>>) -> {Labels.adds(List.append(&2, List<&2, Nat>, xs, ys), m) == Labels.adds(xs, Labels.adds(ys, m)) : List<&2, List<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %adds.app(rest, ys, m) : {Labels.ins(x, Labels.adds(List.append(&2, List<&2, Nat>, rest, ys), m)) == Labels.ins(x, _) : List<&2, List<&2, Nat>>}
      {==}

def adds.cmp(xs: List<&2, List<&2, Nat>>, +m: List<&2, List<&2, Nat>>, +n: List<&2, List<&2, Nat>>) -> {Labels.cmp(Labels.adds(xs, m), Labels.adds(xs, n)) == Labels.cmp(m, n) : Cmp}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Cmp, Labels.cmp(Labels.ins(x, Labels.adds(rest, m)), Labels.ins(x, Labels.adds(rest, n))), Labels.cmp(Labels.adds(rest, m), Labels.adds(rest, n)), Labels.cmp(m, n), ins.cmp(x, Labels.adds(rest, m), Labels.adds(rest, n)), adds.cmp(rest, m, n))

def is.le.trans(p: Cmp, q: Cmp, -r: Cmp, t: Trans(p, q, r), h: {Cmp.is_le(p) == True{} : Bool}, g: {Cmp.is_le(q) == True{} : Bool}) -> {Cmp.is_le(r) == True{} : Bool}:
  match p q:
    case LT{} LT{}:
      %Equal.sym(Cmp, r, LT{}, t) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case LT{} EQ{}:
      %Equal.sym(Cmp, r, LT{}, t) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case EQ{} LT{}:
      %Equal.sym(Cmp, r, LT{}, t) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case EQ{} EQ{}:
      %Equal.sym(Cmp, r, EQ{}, t) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case GT{} _:
      K.ff({Cmp.is_le(r) == True{} : Bool}, h)
    case LT{} GT{}:
      K.ff({Cmp.is_le(r) == True{} : Bool}, g)
    case EQ{} GT{}:
      K.ff({Cmp.is_le(r) == True{} : Bool}, g)

def cmp.no(-G: Data, o: Cmp, n: {Cmp.is_lt(o) == False{} : Bool}, h: {o == LT{} : Cmp}) -> G:
  K.ft(G, (%h : {Cmp.is_lt(_) == False{} : Bool}; n))

def is.lt.trans(p: Cmp, q: Cmp, -r: Cmp, t: Trans(p, q, r), h: {Cmp.is_le(p) == True{} : Bool}, g: {q == LT{} : Cmp}) -> {r == LT{} : Cmp}:
  match p q:
    case LT{} LT{}:
      t
    case EQ{} LT{}:
      t
    case GT{} _:
      K.ff({r == LT{} : Cmp}, h)
    case LT{} EQ{}:
      cmp.no({r == LT{} : Cmp}, EQ{}, {==}, g)
    case EQ{} EQ{}:
      cmp.no({r == LT{} : Cmp}, EQ{}, {==}, g)
    case LT{} GT{}:
      cmp.no({r == LT{} : Cmp}, GT{}, {==}, g)
    case EQ{} GT{}:
      cmp.no({r == LT{} : Cmp}, GT{}, {==}, g)

def is.lt.le(p: Cmp, q: Cmp, -r: Cmp, t: Trans(p, q, r), h: {p == LT{} : Cmp}, g: {Cmp.is_le(q) == True{} : Bool}) -> {r == LT{} : Cmp}:
  match p q:
    case LT{} LT{}:
      t
    case LT{} EQ{}:
      t
    case LT{} GT{}:
      K.ff({r == LT{} : Cmp}, g)
    case EQ{} _:
      cmp.no({r == LT{} : Cmp}, EQ{}, {==}, h)
    case GT{} _:
      cmp.no({r == LT{} : Cmp}, GT{}, {==}, h)

def le.trans(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, h: Le(a, b), g: Le(b, c)) -> Le(a, c):
  is.le.trans(Labels.cmp(Labels.sort(a), Labels.sort(b)), Labels.cmp(Labels.sort(b), Labels.sort(c)), Labels.cmp(Labels.sort(a), Labels.sort(c)), labels.trans(Labels.sort(a), Labels.sort(b), Labels.sort(c)), h, g)

def le.lt(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, h: Le(a, b), g: Lt(b, c)) -> Lt(a, c):
  is.lt.trans(Labels.cmp(Labels.sort(a), Labels.sort(b)), Labels.cmp(Labels.sort(b), Labels.sort(c)), Labels.cmp(Labels.sort(a), Labels.sort(c)), labels.trans(Labels.sort(a), Labels.sort(b), Labels.sort(c)), h, g)

def lt.le(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, h: Lt(a, b), g: Le(b, c)) -> Lt(a, c):
  is.lt.le(Labels.cmp(Labels.sort(a), Labels.sort(b)), Labels.cmp(Labels.sort(b), Labels.sort(c)), Labels.cmp(Labels.sort(a), Labels.sort(c)), labels.trans(Labels.sort(a), Labels.sort(b), Labels.sort(c)), h, g)

def lt.weak(-a: List<&2, List<&2, Nat>>, -b: List<&2, List<&2, Nat>>, h: Lt(a, b)) -> Le(a, b):
  %Equal.sym(Cmp, Labels.cmp(Labels.sort(a), Labels.sort(b)), LT{}, h) : {Cmp.is_le(_) == True{} : Bool}
  {==}

# lists that sort to the same are no larger
def le.same(-a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: {Labels.sort(a) == Labels.sort(b) : List<&2, List<&2, Nat>>}) -> Le(a, b):
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.sort(a), Labels.sort(b), h) : {Cmp.is_le(Labels.cmp(_, Labels.sort(b))) == True{} : Bool}
  %Equal.sym(Cmp, Labels.cmp(Labels.sort(b), Labels.sort(b)), EQ{}, labels.refl(Labels.sort(b))) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def le.refl(+a: List<&2, List<&2, Nat>>) -> Le(a, a):
  le.same(a, a, {==})

def nil.le(m: List<&2, List<&2, Nat>>) -> {Cmp.is_le(Labels.cmp(Nil{}, m)) == True{} : Bool}:
  match m:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def le.nil(+a: List<&2, List<&2, Nat>>) -> Le(Nil{}, a):
  nil.le(Labels.sort(a))

def sort.app(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> {Labels.sort(List.append(&2, List<&2, Nat>, a, b)) == Labels.adds(a, Labels.sort(b)) : List<&2, List<&2, Nat>>}:
  adds.app(a, b, Nil{})

# the order of two parts does not matter
def le.comm(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> Le(List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, b, a)):
  le.same(List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, b, a), (%Equal.sym(List<&2, List<&2, Nat>>, Labels.sort(List.append(&2, List<&2, Nat>, a, b)), Labels.adds(a, Labels.sort(b)), sort.app(a, b)) : {_ == Labels.sort(List.append(&2, List<&2, Nat>, b, a)) : List<&2, List<&2, Nat>>}; %Equal.sym(List<&2, List<&2, Nat>>, Labels.sort(List.append(&2, List<&2, Nat>, b, a)), Labels.adds(b, Labels.sort(a)), sort.app(b, a)) : {Labels.adds(a, Labels.sort(b)) == _ : List<&2, List<&2, Nat>>}; adds.swap(a, b, Nil{})))

def cmp.left(+p: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>) -> {Labels.cmp(Labels.sort(List.append(&2, List<&2, Nat>, p, a)), Labels.sort(List.append(&2, List<&2, Nat>, p, b))) == Labels.cmp(Labels.sort(a), Labels.sort(b)) : Cmp}:
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.sort(List.append(&2, List<&2, Nat>, p, a)), Labels.adds(p, Labels.sort(a)), sort.app(p, a)) : {Labels.cmp(_, Labels.sort(List.append(&2, List<&2, Nat>, p, b))) == Labels.cmp(Labels.sort(a), Labels.sort(b)) : Cmp}
  %Equal.sym(List<&2, List<&2, Nat>>, Labels.sort(List.append(&2, List<&2, Nat>, p, b)), Labels.adds(p, Labels.sort(b)), sort.app(p, b)) : {Labels.cmp(Labels.adds(p, Labels.sort(a)), _) == Labels.cmp(Labels.sort(a), Labels.sort(b)) : Cmp}
  adds.cmp(p, Labels.sort(a), Labels.sort(b))

def le.left(+p: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: Le(a, b)) -> Le(List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, p, b)):
  %Equal.sym(Cmp, Labels.cmp(Labels.sort(List.append(&2, List<&2, Nat>, p, a)), Labels.sort(List.append(&2, List<&2, Nat>, p, b))), Labels.cmp(Labels.sort(a), Labels.sort(b)), cmp.left(p, a, b)) : {Cmp.is_le(_) == True{} : Bool}
  h

def lt.left(+p: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: Lt(a, b)) -> Lt(List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, p, b)):
  Equal.trans(Cmp, Labels.cmp(Labels.sort(List.append(&2, List<&2, Nat>, p, a)), Labels.sort(List.append(&2, List<&2, Nat>, p, b))), Labels.cmp(Labels.sort(a), Labels.sort(b)), LT{}, cmp.left(p, a, b), h)

def le.right(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +p: List<&2, List<&2, Nat>>, h: Le(a, b)) -> Le(List.append(&2, List<&2, Nat>, a, p), List.append(&2, List<&2, Nat>, b, p)):
  le.trans(List.append(&2, List<&2, Nat>, a, p), List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, b, p), le.comm(a, p), le.trans(List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, p, b), List.append(&2, List<&2, Nat>, b, p), le.left(p, a, b, h), le.comm(p, b)))

def lt.right(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +p: List<&2, List<&2, Nat>>, h: Lt(a, b)) -> Lt(List.append(&2, List<&2, Nat>, a, p), List.append(&2, List<&2, Nat>, b, p)):
  le.lt(List.append(&2, List<&2, Nat>, a, p), List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, b, p), le.comm(a, p), lt.le(List.append(&2, List<&2, Nat>, p, a), List.append(&2, List<&2, Nat>, p, b), List.append(&2, List<&2, Nat>, b, p), lt.left(p, a, b, h), le.comm(p, b)))

# both parts
def le.app(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +d: List<&2, List<&2, Nat>>, h: Le(a, b), g: Le(c, d)) -> Le(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d)):
  le.trans(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, c), List.append(&2, List<&2, Nat>, b, d), le.right(a, b, c, h), le.left(b, c, d, g))

def lt.app(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +d: List<&2, List<&2, Nat>>, h: Le(a, b), g: Lt(c, d)) -> Lt(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d)):
  le.lt(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, c), List.append(&2, List<&2, Nat>, b, d), le.right(a, b, c, h), lt.left(b, c, d, g))

# more labels are no smaller
def le.more(+a: List<&2, List<&2, Nat>>, +p: List<&2, List<&2, Nat>>) -> Le(a, List.append(&2, List<&2, Nat>, a, p)):
  %K.app.nil(List<&2, Nat>, a) : Le(_, List.append(&2, List<&2, Nat>, a, p))
  le.left(a, Nil{}, p, le.nil(p))

def le.more.left(+a: List<&2, List<&2, Nat>>, +p: List<&2, List<&2, Nat>>) -> Le(a, List.append(&2, List<&2, Nat>, p, a)):
  le.trans(a, List.append(&2, List<&2, Nat>, a, p), List.append(&2, List<&2, Nat>, p, a), le.more(a, p), le.comm(a, p))

# Smaller labels
# --------------

# each label of xs is below x
def Below(xs: List<&2, List<&2, Nat>>, +x: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2({Z.Label.cmp(y, x) == LT{} : Cmp}, Below(rest, x))

def Top(m: List<&2, List<&2, Nat>>, +x: List<&2, Nat>) -> Data:
  match m:
    case Nil{}:
      Unit
    case Con{+y, _}:
      {Z.Label.cmp(y, x) == LT{} : Cmp}

def top.ins(b: Bool, -x: List<&2, Nat>, -y: List<&2, Nat>, -z: List<&2, Nat>, -r: List<&2, List<&2, Nat>>, -s: List<&2, List<&2, Nat>>, h: {Z.Label.cmp(y, x) == LT{} : Cmp}, g: {Z.Label.cmp(z, x) == LT{} : Cmp}) -> Top(Labels.put(b, y, z, r, s), x):
  match b:
    case True{}:
      g
    case False{}:
      h

def top.add(m: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +y: List<&2, Nat>, h: {Z.Label.cmp(y, x) == LT{} : Cmp}, t: Top(m, x)) -> Top(Labels.ins(y, m), x):
  match m:
    case Nil{}:
      h
    case Con{+z, +r}:
      top.ins(Cmp.is_lt(Z.Label.cmp(y, z)), x, y, z, r, Labels.ins(y, r), h, t)

def top.sort(xs: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, b: Below(xs, x)) -> Top(Labels.sort(xs), x):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (h, t) = b
      top.add(Labels.sort(rest), x, y, h, top.sort(rest, x, t))

def top.lt(m: List<&2, List<&2, Nat>>, -x: List<&2, Nat>, t: Top(m, x)) -> {Labels.cmp(m, Con{x, Nil{}}) == LT{} : Cmp}:
  match m:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      then.first(Z.Label.cmp(y, x), LT{}, Labels.cmp(r, Nil{}), t, {==})

# many smaller labels are smaller than one
def lt.one(+xs: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, b: Below(xs, x)) -> Lt(xs, Con{x, Nil{}}):
  top.lt(Labels.sort(xs), x, top.sort(xs, x, b))

def below.app(xs: List<&2, List<&2, Nat>>, +ys: List<&2, List<&2, Nat>>, -x: List<&2, Nat>, b: Below(xs, x), c: Below(ys, x)) -> Below(List.append(&2, List<&2, Nat>, xs, ys), x):
  match xs:
    case Nil{}:
      c
    case Con{_, +rest}:
      (h, t) = b
      (h, below.app(rest, ys, x, t, c))
