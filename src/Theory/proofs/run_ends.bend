import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../live.bend as Lv
import ../claims.bend as Cl
import ../ends.bend as En
import ./run_live_steps.bend as St
import ./run_live.bend as Rl
import ./run_ends_size.bend as Z
import ./run_ends_order.bend as O
import ./run_ends_labels.bend as L
import ./run_ends_step.bend as Sp
import ../../Shared/proofs/nums.bend as Nu

# Each run ends
# =============
#
# Lean: dm_wf, label_wf and halts. Bend has no induction on a relation that a proof may use more
# than once, so the induction here is on the numbers of a label (Gentzen): go shows that what
# holds below the sorted labels M holds below M and any more labels ys, by induction on a bound of
# each number of ys, the first number first, and then on ys.

# Numbers of a label
# ------------------

def Digits.head(x: List<&2, Nat>) -> Nat:
  match x:
    case Nil{}: 0n
    case Con{a, _}: a

def Digits.tail(x: List<&2, Nat>) -> List<&2, Nat>:
  match x:
    case Nil{}: Nil{}
    case Con{_, r}: r

def cmp.is_lt(+a: Nat, +b: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  %K.lt.cmp(a, b) : {_ == True{} : Bool}
  %Equal.sym(Cmp, Nat.cmp(a, b), LT{}, h) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def cmp.is_eq(a: Nat, b: Nat, h: {Nat.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+(+q): K.ff({0n == 1n+q : Nat}, (%h : {Cmp.is_lt(_) == True{} : Bool}; {==}))
    case 1n+(+p) 0n: K.ff({1n+p == 0n : Nat}, (%h : {Cmp.is_gt(_) == True{} : Bool}; {==}))
    case 1n+(+p) 1n+(+q): (%cmp.is_eq(p, q, h) : {1n+p == 1n+_ : Nat}; {==})

def lt.next(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  K.le.lt(a, 1n+b, K.le.both(a, b, h))

def lt.within(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  K.lt.le(a, 1n+b, h)

def then.le(o: Cmp, r: Cmp, h: {Cmp.is_le(Z.Label.then(o, r)) == True{} : Bool}) -> {Cmp.is_le(o) == True{} : Bool}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

# x is below y at one of the first n numbers, and the same before it
def Digits.Lt(n: Nat, +x: List<&2, Nat>, +y: List<&2, Nat>) -> Data:
  match n:
    case 0n: Empty
    case 1n+m: Either<&2, &2, {Nat.is_lt(Digits.head(x), Digits.head(y)) == True{} : Bool}, Sigma<&2, &2, {Digits.head(x) == Digits.head(y) : Nat}, _ => Digits.Lt(m, Digits.tail(x), Digits.tail(y))>>

# each of the first n numbers of x is at most that of y
def Digits.Le(n: Nat, +x: List<&2, Nat>, +y: List<&2, Nat>) -> Data:
  match n:
    case 0n: Unit
    case 1n+m: K.P2({Nat.is_le(Digits.head(x), Digits.head(y)) == True{} : Bool}, Digits.Le(m, Digits.tail(x), Digits.tail(y)))

def up.at(o: Cmp, -m: Nat, +x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, eo: {Nat.cmp(Digits.head(y), Digits.head(z)) == o : Cmp}, e: {Digits.head(x) == Digits.head(y) : Nat}, le: {Nat.is_le(Digits.head(y), Digits.head(z)) == True{} : Bool}, r: Digits.Lt(m, Digits.tail(x), Digits.tail(z))) -> Digits.Lt(1n+m, x, z):
  match o:
    case LT{}: Inl{(%Equal.sym(Nat, Digits.head(x), Digits.head(y), e) : {Nat.is_lt(_, Digits.head(z)) == True{} : Bool}; cmp.is_lt(Digits.head(y), Digits.head(z), eo))}
    case EQ{}: Inr{(Equal.trans(Nat, Digits.head(x), Digits.head(y), Digits.head(z), e, cmp.is_eq(Digits.head(y), Digits.head(z), eo)), r)}
    case GT{}: K.ff(Digits.Lt(1n+m, x, z), (%eo : {Cmp.is_le(_) == True{} : Bool}; le))

def digits.up(n: Nat, +x: List<&2, Nat>, +y: List<&2, Nat>, +z: List<&2, Nat>, h: Digits.Lt(n, x, y), g: Digits.Le(n, y, z)) -> Digits.Lt(n, x, z):
  match n h g:
    case 0n e _: e
    case 1n+(+m) Inl{l} Tuple{le, _}: Inl{K.lt.le.lt(Digits.head(x), Digits.head(y), Digits.head(z), l, le)}
    case 1n+(+m) Inr{Tuple{e, r}} Tuple{+le, more}: up.at(Nat.cmp(Digits.head(y), Digits.head(z)), m, x, y, z, {==}, e, le, digits.up(m, Digits.tail(x), Digits.tail(y), Digits.tail(z), r, more))

def then.of(o: Cmp, -r: Cmp, h: {Z.Label.then(o, r) == LT{} : Cmp}) -> Either<&2, &2, {o == LT{} : Cmp}, Sigma<&2, &2, {o == EQ{} : Cmp}, _ => {r == LT{} : Cmp}>>:
  match o:
    case LT{}: Inl{{==}}
    case EQ{}: Inr{({==}, h)}
    case GT{}: O.cmp.no(Either<&2, &2, {GT{} == LT{} : Cmp}, Sigma<&2, &2, {GT{} == EQ{} : Cmp}, _ => {r == LT{} : Cmp}>>, GT{}, {==}, h)

def Wide(+x: List<&2, Nat>, +n: Nat) -> Data:
  {List.length(&2, Nat, x) == n : Nat}

def digits.con(-m: Nat, +a: Nat, +x: List<&2, Nat>, +b: Nat, +y: List<&2, Nat>, c: Either<&2, &2, {Nat.cmp(a, b) == LT{} : Cmp}, Sigma<&2, &2, {Nat.cmp(a, b) == EQ{} : Cmp}, _ => {Z.Label.cmp(x, y) == LT{} : Cmp}>>, r: @z: {Z.Label.cmp(x, y) == LT{} : Cmp} -> Digits.Lt(m, x, y)) -> Digits.Lt(1n+m, Con{a, x}, Con{b, y}):
  match c:
    case Inl{l}: Inl{cmp.is_lt(a, b, l)}
    case Inr{Tuple{e, h}}: Inr{(cmp.is_eq(a, b, e), r(h))}

# the order on labels of n numbers, by their numbers
def digits.lt(n: Nat, x: List<&2, Nat>, y: List<&2, Nat>, wx: Wide(x, n), wy: Wide(y, n), h: {Z.Label.cmp(x, y) == LT{} : Cmp}) -> Digits.Lt(n, x, y):
  match n x y:
    case 0n Nil{} Nil{}: O.cmp.no(Empty, EQ{}, {==}, h)
    case 0n Con{_, +x} +y: K.zero.succ(Empty, List.length(&2, Nat, x), Equal.sym(Nat, 1n+List.length(&2, Nat, x), 0n, wx))
    case 0n Nil{} Con{_, +y}: K.zero.succ(Empty, List.length(&2, Nat, y), Equal.sym(Nat, 1n+List.length(&2, Nat, y), 0n, wy))
    case 1n+(+m) Nil{} +y: K.zero.succ(Digits.Lt(1n+m, Nil{}, y), m, wx)
    case 1n+(+m) Con{+a, +x} Nil{}: K.zero.succ(Digits.Lt(1n+m, Con{a, x}, Nil{}), m, wy)
    case 1n+(+m) Con{+a, +x} Con{+b, +y}: digits.con(m, a, x, b, y, then.of(Nat.cmp(a, b), Z.Label.cmp(x, y), h), z => digits.lt(m, x, y, K.succ.inj(List.length(&2, Nat, x), m, wx), K.succ.inj(List.length(&2, Nat, y), m, wy), z))

# Sorted labels
# -------------

# each label of m is at most n
def Cap(m: List<&2, List<&2, Nat>>, +n: List<&2, Nat>) -> Data:
  match m:
    case Nil{}: Unit
    case Con{+y, r}: K.P2({Cmp.is_le(Z.Label.cmp(y, n)) == True{} : Bool}, Cap(r, n))

def Wides(m: List<&2, List<&2, Nat>>) -> Data:
  match m:
    case Nil{}: Unit
    case Con{+y, r}: K.P2(Wide(y, Nu.n17()), Wides(r))

def Sorted(m: List<&2, List<&2, Nat>>) -> Data:
  match m:
    case Nil{}: Unit
    case Con{+y, +r}: K.P2(Cap(r, y), Sorted(r))

def cap.up(m: List<&2, List<&2, Nat>>, +n: List<&2, Nat>, +k: List<&2, Nat>, c: Cap(m, n), +h: {Cmp.is_le(Z.Label.cmp(n, k)) == True{} : Bool}) -> Cap(m, k):
  match m:
    case Nil{}: Unit{}
    case Con{+y, +r}:
      (a, b) = c
      (O.is.le.trans(Z.Label.cmp(y, n), Z.Label.cmp(n, k), Z.Label.cmp(y, k), O.label.trans(y, n, k), a, h), cap.up(r, n, k, b, h))

def put.cap(b: Bool, -x: List<&2, Nat>, -y: List<&2, Nat>, -r: List<&2, List<&2, Nat>>, -s: List<&2, List<&2, Nat>>, -n: List<&2, Nat>, hx: {Cmp.is_le(Z.Label.cmp(x, n)) == True{} : Bool}, hy: {Cmp.is_le(Z.Label.cmp(y, n)) == True{} : Bool}, hr: Cap(r, n), hs: Cap(s, n)) -> Cap(O.Labels.put(b, x, y, r, s), n):
  match b:
    case True{}: (hy, hs)
    case False{}: (hx, (hy, hr))

def ins.cap(m: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +n: List<&2, Nat>, c: Cap(m, n), +h: {Cmp.is_le(Z.Label.cmp(x, n)) == True{} : Bool}) -> Cap(O.Labels.ins(x, m), n):
  match m:
    case Nil{}: (h, Unit{})
    case Con{+y, +r}:
      (a, +b) = c
      put.cap(Cmp.is_lt(Z.Label.cmp(x, y)), x, y, r, O.Labels.ins(x, r), n, h, a, b, ins.cap(r, x, n, b, h))

def le.flip(o: Cmp, -p: Cmp, e: {p == O.Cmp.flip(o) : Cmp}, n: {Cmp.is_lt(o) == False{} : Bool}) -> {Cmp.is_le(p) == True{} : Bool}:
  match o:
    case LT{}: K.ft({Cmp.is_le(p) == True{} : Bool}, n)
    case EQ{}: (%Equal.sym(Cmp, p, EQ{}, e) : {Cmp.is_le(_) == True{} : Bool}; {==})
    case GT{}: (%Equal.sym(Cmp, p, LT{}, e) : {Cmp.is_le(_) == True{} : Bool}; {==})

def le.lt(-o: Cmp, h: {o == LT{} : Cmp}) -> {Cmp.is_le(o) == True{} : Bool}:
  %Equal.sym(Cmp, o, LT{}, h) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def put.sorted(b: Bool, +x: List<&2, Nat>, +y: List<&2, Nat>, +r: List<&2, List<&2, Nat>>, +s: List<&2, List<&2, Nat>>, eb: {Cmp.is_lt(Z.Label.cmp(x, y)) == b : Bool}, +c: Cap(r, y), sr: Sorted(r), cs: @z: {Cmp.is_le(Z.Label.cmp(x, y)) == True{} : Bool} -> Cap(s, y), ss: Sorted(s)) -> Sorted(O.Labels.put(b, x, y, r, s)):
  match b:
    case True{}: (cs(le.lt(Z.Label.cmp(x, y), O.is.lt(Z.Label.cmp(x, y), eb))), ss)
    case False{}:
      +h = {le.flip(Z.Label.cmp(x, y), Z.Label.cmp(y, x), O.label.flip(x, y), eb) : {Cmp.is_le(Z.Label.cmp(y, x)) == True{} : Bool}}
      ((h, cap.up(r, y, x, c, h)), (c, sr))

def ins.sorted(m: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, s: Sorted(m)) -> Sorted(O.Labels.ins(x, m)):
  match m:
    case Nil{}: (Unit{}, Unit{})
    case Con{+y, +r}:
      (+c, +t) = s
      put.sorted(Cmp.is_lt(Z.Label.cmp(x, y)), x, y, r, O.Labels.ins(x, r), {==}, c, t, z => ins.cap(r, x, y, c, z), ins.sorted(r, x, t))

def sort.sorted(m: List<&2, List<&2, Nat>>) -> Sorted(O.Labels.sort(m)):
  match m:
    case Nil{}: Unit{}
    case Con{+x, +r}: ins.sorted(O.Labels.sort(r), x, sort.sorted(r))

def put.wide(b: Bool, -x: List<&2, Nat>, -y: List<&2, Nat>, -r: List<&2, List<&2, Nat>>, -s: List<&2, List<&2, Nat>>, hx: Wide(x, Nu.n17()), hy: Wide(y, Nu.n17()), hr: Wides(r), hs: Wides(s)) -> Wides(O.Labels.put(b, x, y, r, s)):
  match b:
    case True{}: (hy, hs)
    case False{}: (hx, (hy, hr))

def ins.wide(m: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, c: Wides(m), +h: Wide(x, Nu.n17())) -> Wides(O.Labels.ins(x, m)):
  match m:
    case Nil{}: (h, Unit{})
    case Con{+y, +r}:
      (a, +b) = c
      put.wide(Cmp.is_lt(Z.Label.cmp(x, y)), x, y, r, O.Labels.ins(x, r), h, a, b, ins.wide(r, x, b, h))

def sort.wide(m: List<&2, List<&2, Nat>>, w: Wides(m)) -> Wides(O.Labels.sort(m)):
  match m:
    case Nil{}: Unit{}
    case Con{+x, +r}:
      (h, t) = w
      ins.wide(O.Labels.sort(r), x, sort.wide(r, t), h)

# Labels of a term
# ----------------

def wide.app(a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: Wides(a), g: Wides(b)) -> Wides(List.append(&2, List<&2, Nat>, a, b)):
  match a:
    case Nil{}: g
    case Con{_, +r}:
      (x, t) = h
      (x, wide.app(r, b, t, g))

def wide.part(q: Bk.Quan, -m: List<&2, List<&2, Nat>>, h: Wides(m)) -> Wides(L.Quan.part(q, m)):
  match q:
    case Bk.Quan.Q0{}: Unit{}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def pad.wide(n: Nat, ss: List<&2, Maybe<&2, Nat>>) -> {List.length(&2, Nat, Z.Sizes.pad(n, ss)) == Nat.add(n, n) : Nat}:
  match n ss:
    case 0n _: {==}
    case 1n+(+m) Nil{}: (%Equal.sym(Nat, List.length(&2, Nat, Z.Sizes.pad(m, Nil{})), Nat.add(m, m), pad.wide(m, Nil{})) : {2n+_ == 1n+Nat.add(m, 1n+m) : Nat}; %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), K.add.succ(m, m)) : {2n+Nat.add(m, m) == 1n+_ : Nat}; {==})
    case 1n+(+m) Con{None{}, +r}: (%Equal.sym(Nat, List.length(&2, Nat, Z.Sizes.pad(m, r)), Nat.add(m, m), pad.wide(m, r)) : {2n+_ == 1n+Nat.add(m, 1n+m) : Nat}; %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), K.add.succ(m, m)) : {2n+Nat.add(m, m) == 1n+_ : Nat}; {==})
    case 1n+(+m) Con{Some{_}, +r}: (%Equal.sym(Nat, List.length(&2, Nat, Z.Sizes.pad(m, r)), Nat.add(m, m), pad.wide(m, r)) : {2n+_ == 1n+Nat.add(m, 1n+m) : Nat}; %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), K.add.succ(m, m)) : {2n+Nat.add(m, m) == 1n+_ : Nat}; {==})

def label.wide(+i: Nat, +ys: List<&2, Maybe<&2, Nat>>) -> Wide(Z.Label.of(i, ys), Nu.n17()):
  %Equal.sym(Nat, List.length(&2, Nat, Z.Sizes.pad(8n, ys)), Nu.n16(), pad.wide(8n, ys)) : {1n+_ == Nu.n17() : Nat}
  {==}

def ref.wide(m: Maybe<&2, Nat>, +ys: List<&2, Maybe<&2, Nat>>) -> Wides(L.Ref.labels(m, ys)):
  match m:
    case None{}: Unit{}
    case Some{+i}: (label.wide(i, ys), Unit{})

def labels.wide.Goal(ds0: List<&2, Bk.Def>, ys0: List<&2, Maybe<&2, Nat>>, s: Bk.Term) -> Type:
  Wides(L.Term.labels(s, ds0, ys0))

def labels.wide.One(ds0: List<&2, Bk.Def>, env: List<&2, Maybe<&2, Nat>>, x: Bk.Term) -> Type:
  K.P2(Wide(L.Label.zero(), Nu.n17()), Wides(L.Term.labels(x, ds0, Nil{})))

def labels.wide.Both(ds0: List<&2, Bk.Def>, env: List<&2, Maybe<&2, Nat>>, x: Bk.Term, y: Bk.Term) -> Type:
  K.P2(Wide(L.Label.zero(), Nu.n17()), Wides(List.append(&2, List<&2, Nat>, L.Term.labels(x, ds0, Nil{}), L.Term.labels(y, ds0, Nil{}))))

def labels.wide.one(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +x: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, x)) -> labels.wide.One(ds0, ys0, x):
  ({==}, iha(Nil{}))

def labels.wide.both(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +x: Bk.Term, +y: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, x),
  ihb: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, y)) -> labels.wide.Both(ds0, ys0, x, y):
  ({==}, wide.app(L.Term.labels(x, ds0, Nil{}), L.Term.labels(y, ds0, Nil{}), iha(Nil{}), ihb(Nil{})))

def labels.wide.let(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z1),
  ihb: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z2)) -> labels.wide.Goal(ds0, ys0, Bk.Term.Let{z0, z1, z2}):
  ({==}, wide.app(L.Quan.part(z0, L.Term.labels(z1, ds0, Nil{})), L.Term.labels(z2, ds0, Nil{}), wide.part(z0, L.Term.labels(z1, ds0, Nil{}), iha(Nil{})), ihb(Nil{})))

def labels.wide.lam(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +q0: Bk.Quan, +x: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, x)) -> labels.wide.Goal(ds0, ys0, Bk.Term.Lam{q0, x}):
  ({==}, iha(Nil{}))

def labels.wide.app(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z1),
  ihb: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z2)) -> labels.wide.Goal(ds0, ys0, Bk.Term.App{z0, z1, z2}):
  wide.app(L.Term.labels(z1, ds0, Con{Z.Arg.size(ds0, z0, z2), ys0}), L.Quan.part(z0, L.Term.labels(z2, ds0, Nil{})), iha(Con{Z.Arg.size(ds0, z0, z2), ys0}), wide.part(z0, L.Term.labels(z2, ds0, Nil{}), ihb(Nil{})))

def labels.wide.tup(+ds0: List<&2, Bk.Def>, +ys0: List<&2, Maybe<&2, Nat>>, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z1),
  ihb: @+env: List<&2, Maybe<&2, Nat>> -> labels.wide.Goal(ds0, env, z2)) -> labels.wide.Goal(ds0, ys0, Bk.Term.Tup{z0, z1, z2}):
  wide.app(L.Quan.part(z0, L.Term.labels(z1, ds0, Nil{})), L.Term.labels(z2, ds0, Nil{}), wide.part(z0, L.Term.labels(z1, ds0, Nil{}), iha(Nil{})), ihb(Nil{}))

def labels.wide(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> Wides(L.Term.labels(t, ds, ys)):
  Vt.term.live_ind(~List<&2, Bk.Def>, ~List<&2, Maybe<&2, Nat>>,
    ~labels.wide.Goal, ~(_ => _ => Unit), ~labels.wide.One, ~labels.wide.Both,
    ~(_ => _ => Unit{}),
    ~(_ => _ => _ => Unit{}),
    ~(ds0 => ys0 => z0 => ref.wide(Lv.Book.index(ds0, z0), ys0)),
    ~labels.wide.one, ~labels.wide.both, ~labels.wide.let, ~labels.wide.lam, ~labels.wide.app, ~labels.wide.tup,
    t, ds, ys, {==})

# Below more labels
# -----------------

# each label of ys has 17 numbers and is below b
def Under(ys: List<&2, List<&2, Nat>>, +b: List<&2, Nat>) -> Data:
  match ys:
    case Nil{}: Unit
    case Con{+y, r}: K.P2(Wide(y, Nu.n17()), K.P2(Digits.Lt(Nu.n17(), y, b), Under(r, b)))

def under.up(ys: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +b: List<&2, Nat>, h: Under(ys, x), +g: Digits.Le(Nu.n17(), x, b)) -> Under(ys, b):
  match ys:
    case Nil{}: Unit{}
    case Con{+y, +r}:
      (w, Tuple{l, t}) = h
      (w, (digits.up(Nu.n17(), y, x, b, l, g), under.up(r, x, b, t, g)))

# N is below M, or M and more labels, each below x
type Split<-N: List<&2, List<&2, Nat>>, -M: List<&2, List<&2, Nat>>, -x: List<&2, Nat>> is Data:
  Split.less{l: {O.Labels.cmp(N, M) == LT{} : Cmp}}
  Split.more{zs: List<&2, List<&2, Nat>>, e: {N == List.append(&2, List<&2, Nat>, M, zs) : List<&2, List<&2, Nat>>}, h: Under(zs, x)}

def cap.under(ys: List<&2, List<&2, Nat>>, +n: List<&2, Nat>, +x: List<&2, Nat>, c: Cap(ys, n), w: Wides(ys), +wx: Wide(x, Nu.n17()), +h: {Z.Label.cmp(n, x) == LT{} : Cmp}) -> Under(ys, x):
  match ys:
    case Nil{}: Unit{}
    case Con{+y, +r}:
      (a, ct) = c
      (+wy, wt) = w
      (wy, (digits.lt(Nu.n17(), y, x, wy, wx, O.is.lt.trans(Z.Label.cmp(y, n), Z.Label.cmp(n, x), Z.Label.cmp(y, x), O.label.trans(y, n, x), a, h)), cap.under(r, n, x, ct, wt, wx, h)))

def nil.no(-G: Data, m: List<&2, List<&2, Nat>>, h: {O.Labels.cmp(m, Nil{}) == LT{} : Cmp}) -> G:
  match m:
    case Nil{}: O.cmp.no(G, EQ{}, {==}, h)
    case Con{_, _}: O.cmp.no(G, GT{}, {==}, h)

def split.one(+n: List<&2, Nat>, +ns: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +cn: Cap(ns, n), +wn: Wide(n, Nu.n17()), +ws: Wides(ns), +wx: Wide(x, Nu.n17()), c: Either<&2, &2, {Z.Label.cmp(n, x) == LT{} : Cmp}, Sigma<&2, &2, {Z.Label.cmp(n, x) == EQ{} : Cmp}, _ => {O.Labels.cmp(ns, Nil{}) == LT{} : Cmp}>>) -> Split<Con{n, ns}, Nil{}, x>:
  match c:
    case Inl{+l}: Split.more{Con{n, ns}, {==}, (wn, (digits.lt(Nu.n17(), n, x, wn, wx, l), cap.under(ns, n, x, cn, ws, wx, l)))}
    case Inr{Tuple{_, h}}: nil.no(Split<Con{n, ns}, Nil{}, x>, ns, h)

def split.con(-x: List<&2, Nat>, +n: List<&2, Nat>, +m: List<&2, Nat>, +ns: List<&2, List<&2, Nat>>, +ms: List<&2, List<&2, Nat>>, +e: {n == m : List<&2, Nat>}, r: Split<ns, ms, x>) -> Split<Con{n, ns}, Con{m, ms}, x>:
  match r:
    case Split.less{l}: Split.less{(%e : {Z.Label.then(Z.Label.cmp(n, _), O.Labels.cmp(ns, ms)) == LT{} : Cmp}; %Equal.sym(Cmp, Z.Label.cmp(n, n), EQ{}, O.label.refl(n)) : {Z.Label.then(_, O.Labels.cmp(ns, ms)) == LT{} : Cmp}; l)}
    case Split.more{+zs, +ez, h}: Split.more{zs, (%e : {Con{n, ns} == Con{_, List.append(&2, List<&2, Nat>, ms, zs)} : List<&2, List<&2, Nat>>}; %ez : {Con{n, ns} == Con{n, _} : List<&2, List<&2, Nat>>}; {==}), h}

def split.two(-x: List<&2, Nat>, +n: List<&2, Nat>, +m: List<&2, Nat>, +ns: List<&2, List<&2, Nat>>, +ms: List<&2, List<&2, Nat>>, c: Either<&2, &2, {Z.Label.cmp(n, m) == LT{} : Cmp}, Sigma<&2, &2, {Z.Label.cmp(n, m) == EQ{} : Cmp}, _ => {O.Labels.cmp(ns, List.append(&2, List<&2, Nat>, ms, Con{x, Nil{}})) == LT{} : Cmp}>>, r: @z: {O.Labels.cmp(ns, List.append(&2, List<&2, Nat>, ms, Con{x, Nil{}})) == LT{} : Cmp} -> Split<ns, ms, x>) -> Split<Con{n, ns}, Con{m, ms}, x>:
  match c:
    case Inl{l}: Split.less{O.then.first(Z.Label.cmp(n, m), LT{}, O.Labels.cmp(ns, ms), l, {==})}
    case Inr{Tuple{e, h}}: split.con(x, n, m, ns, ms, O.label.eq(n, m, e), r(h))

def split(M: List<&2, List<&2, Nat>>, N: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, s: Sorted(N), w: Wides(N), +wx: Wide(x, Nu.n17()), l: {O.Labels.cmp(N, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}})) == LT{} : Cmp}) -> Split<N, M, x>:
  match M N:
    case Nil{} Nil{}: Split.more{Nil{}, {==}, Unit{}}
    case Nil{} Con{+n, +ns}:
      (+cn, _) = s
      (+wn, +ws) = w
      split.one(n, ns, x, cn, wn, ws, wx, then.of(Z.Label.cmp(n, x), O.Labels.cmp(ns, Nil{}), l))
    case Con{_, _} Nil{}: Split.less{{==}}
    case Con{+m, +ms} Con{+n, +ns}:
      (_, +t) = s
      (_, +ws) = w
      split.two(x, n, m, ns, ms, then.of(Z.Label.cmp(n, m), O.Labels.cmp(ns, List.append(&2, List<&2, Nat>, ms, Con{x, Nil{}})), l), z => split(ms, ns, x, t, ws, wx, z))

# Runs
# ----

def Halts(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Type:
  Sigma<Nat, n => Sigma<Bk.Term, u => Sigma<{Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}, _ => {Ev.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}>>>

# each term of the sorted labels N has a run that ends
def Runs(-ds: List<&2, Bk.Def>, -N: List<&2, List<&2, Nat>>) -> Type:
  @+t: Bk.Term -> @+g: {Rl.Term.good(t, ds) == True{} : Bool} -> @+e: {O.Labels.sort(L.Term.labels(t, ds, Nil{})) == N : List<&2, List<&2, Nat>>} -> Halts(ds, t)

def Lower(-ds: List<&2, Bk.Def>, -M: List<&2, List<&2, Nat>>) -> Type:
  @+N: List<&2, List<&2, Nat>> -> @+s: Sorted(N) -> @+w: Wides(N) -> @l: {O.Labels.cmp(N, M) == LT{} : Cmp} -> Runs(ds, N)

def halts.next(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, es: {Ev.Eval.step(ds, t) == Some{v} : Maybe<Bk.Term>}, h: Halts(ds, v)) -> Halts(ds, t):
  (n, r) = h
  (u, q) = r
  (e, x) = q
  (1n+n, (u, ((%Equal.sym(Maybe<Bk.Term>, Ev.Eval.step(ds, t), Some{v}, es) : {Ev.Eval.run(n, ds, _) == Some{u} : Maybe<Bk.Term>}; e), x)))

def prog.at(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, -M: List<&2, List<&2, Nat>>, u: Lower(ds, M), +t: Bk.Term, +g: {Rl.Term.good(t, ds) == True{} : Bool}, +e: {O.Labels.sort(L.Term.labels(t, ds, Nil{})) == M : List<&2, List<&2, Nat>>}, em: {Ev.Eval.step(ds, t) == m : Maybe<Bk.Term>}) -> Halts(ds, t):
  match m:
    case None{}: (0n, (t, ({==}, em)))
    case Some{+v}:
      +es = {em : {Ev.Eval.step(ds, t) == Some{v} : Maybe<Bk.Term>}}
      halts.next(ds, t, v, es, u(O.Labels.sort(L.Term.labels(v, ds, Nil{})), sort.sorted(L.Term.labels(v, ds, Nil{})), sort.wide(L.Term.labels(v, ds, Nil{}), labels.wide(v, ds, Nil{})), (%e : {O.Labels.cmp(O.Labels.sort(L.Term.labels(v, ds, Nil{})), _) == LT{} : Cmp}; Sp.step.lower(ds, book, short, t, v, St.step_rel(ds, t, v, es), t, {==}, g, Nil{}, v, {==})), v, Rl.step.keeps(ds, book, t, v, St.step_rel(ds, t, v, es), t, {==}, g), {==}))

# the runs at M end, when those below M do
def prog(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, -M: List<&2, List<&2, Nat>>, u: Lower(ds, M)) -> Runs(ds, M):
  +t => +g => +e => prog.at(Ev.Eval.step(ds, t), ds, book, short, M, u, t, g, e, {==})

def add(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +N: List<&2, List<&2, Nat>>, -M: List<&2, List<&2, Nat>>, -x: List<&2, Nat>, +s: Sorted(N), +w: Wides(N), c: Split<N, M, x>, u: Lower(ds, M), rec: @+zs: List<&2, List<&2, Nat>> -> @h: Under(zs, x) -> @u: Lower(ds, M) -> Lower(ds, List.append(&2, List<&2, Nat>, M, zs))) -> Runs(ds, N):
  match c:
    case Split.less{l}: u(N, s, w, l)
    case Split.more{+zs, +e, h}: prog(ds, book, short, N, (%Equal.sym(List<&2, List<&2, Nat>>, N, List.append(&2, List<&2, Nat>, M, zs), e) : Lower(ds, _); rec(zs, h, u)))

def app.one(M: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +r: List<&2, List<&2, Nat>>) -> {List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), r) == List.append(&2, List<&2, Nat>, M, Con{x, r}) : List<&2, List<&2, Nat>>}:
  match M:
    case Nil{}: {==}
    case Con{+m, +ms}: (%app.one(ms, x, r) : {Con{m, List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, ms, Con{x, Nil{}}), r)} == Con{m, _} : List<&2, List<&2, Nat>>}; {==})

def app.nil(M: List<&2, List<&2, Nat>>) -> {List.append(&2, List<&2, Nat>, M, Nil{}) == M : List<&2, List<&2, Nat>>}:
  match M:
    case Nil{}: {==}
    case Con{+m, +ms}: (%app.nil(ms) : {Con{m, List.append(&2, List<&2, Nat>, ms, Nil{})} == Con{m, _} : List<&2, List<&2, Nat>>}; {==})

# Bounded lexicographic induction
# -------------------------------

def drop(k: Nat, x: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n: x
    case 1n+m: drop(m, Digits.tail(x))

def dig(k: Nat, x: List<&2, Nat>) -> Nat:
  Digits.head(drop(k, x))

def copy(k: Nat, +x: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n: Nil{}
    case 1n+m: Con{Digits.head(x), copy(m, Digits.tail(x))}

def le.copy(k: Nat, +x: List<&2, Nat>) -> Digits.Le(k, x, copy(k, x)):
  match k:
    case 0n: Unit{}
    case 1n+m: (K.le.refl(Digits.head(x)), le.copy(m, Digits.tail(x)))

def Pos(a: Nat) -> Data:
  match a:
    case 0n: Empty
    case 1n+_: Unit

def pos(x: Nat, p: Nat, l: {Nat.is_lt(x, p) == True{} : Bool}) -> Pos(p):
  match p:
    case 0n: K.lt.zero(Empty, x, l)
    case 1n+_: Unit{}

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

def le.pred(x: Nat, p: Nat, l: {Nat.is_lt(x, p) == True{} : Bool}) -> {Nat.is_le(x, K.pred(p)) == True{} : Bool}:
  match p:
    case 0n: K.lt.zero({Nat.is_le(x, 0n) == True{} : Bool}, x, l)
    case 1n+(+q): lt.within(x, q, l)

def PosAll(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{a, r}: K.P2(Pos(a), PosAll(r))

def bound(a0: Nat, a1: Nat, a2: Nat, a3: Nat, a4: Nat, a5: Nat, a6: Nat, a7: Nat, a8: Nat, a9: Nat, a10: Nat, a11: Nat, a12: Nat, a13: Nat, a14: Nat, a15: Nat, a16: Nat) -> List<&2, Nat>:
  Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Nil{}}}}}}}}}}}}}}}}}}

def pbound(a0: Nat, a1: Nat, a2: Nat, a3: Nat, a4: Nat, a5: Nat, a6: Nat, a7: Nat, a8: Nat, a9: Nat, a10: Nat, a11: Nat, a12: Nat, a13: Nat, a14: Nat, a15: Nat, a16: Nat) -> List<&2, Nat>:
  Con{K.pred(a0), Con{K.pred(a1), Con{K.pred(a2), Con{K.pred(a3), Con{K.pred(a4), Con{K.pred(a5), Con{K.pred(a6), Con{K.pred(a7), Con{K.pred(a8), Con{K.pred(a9), Con{K.pred(a10), Con{K.pred(a11), Con{K.pred(a12), Con{K.pred(a13), Con{K.pred(a14), Con{K.pred(a15), Con{K.pred(a16), Nil{}}}}}}}}}}}}}}}}}}

def copy.suc(k: Nat, +x: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n: Nil{}
    case 1n+m: Con{1n+Digits.head(x), copy.suc(m, Digits.tail(x))}

def pos.suc(k: Nat, +x: List<&2, Nat>) -> PosAll(copy.suc(k, x)):
  match k:
    case 0n: Unit{}
    case 1n+m: (Unit{}, pos.suc(m, Digits.tail(x)))

def step.add(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +M: List<&2, List<&2, Nat>>, +x: List<&2, Nat>, +wx: Wide(x, Nu.n17()), u: Lower(ds, M), rec: @+zs: List<&2, List<&2, Nat>> -> @h: Under(zs, x) -> @v: Lower(ds, M) -> Lower(ds, List.append(&2, List<&2, Nat>, M, zs))) -> Lower(ds, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}})):
  +N => +s => +w => m => add(ds, book, short, N, M, x, s, w, split(M, N, x, s, w, wx, m), u, rec)

def go(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +a0: Nat, +a1: Nat, +a2: Nat, +a3: Nat, +a4: Nat, +a5: Nat, +a6: Nat, +a7: Nat, +a8: Nat, +a9: Nat, +a10: Nat, +a11: Nat, +a12: Nat, +a13: Nat, +a14: Nat, +a15: Nat, +a16: Nat, +ks: PosAll(bound(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)), ys: List<&2, List<&2, Nat>>, +M: List<&2, List<&2, Nat>>, under: Under(ys, pbound(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)), u: Lower(ds, M)) -> Lower(ds, List.append(&2, List<&2, Nat>, M, ys)):
  match a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ks ys under:
    case 0n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tuple{e, _} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 0n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{e, _}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{e, _}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 1n+_ 0n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}}}}}} _ _: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, ys)), e)
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) _ Nil{} _:
      %Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, M, Nil{}), M, app.nil(M)) : Lower(ds, _)
      u
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inl{+l}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, p0, 1n+dig(1n, x), 1n+dig(2n, x), 1n+dig(3n, x), 1n+dig(4n, x), 1n+dig(5n, x), 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (pos(dig(0n, x), p0, l), pos.suc(Nu.n16(), drop(1n, x))), zs, M, under.up(zs, x, Con{K.pred(p0), copy(Nu.n16(), drop(1n, x))}, h, (le.pred(dig(0n, x), p0, l), le.copy(Nu.n16(), drop(1n, x)))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inl{+l}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, p1, 1n+dig(2n, x), 1n+dig(3n, x), 1n+dig(4n, x), 1n+dig(5n, x), 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (pos(dig(1n, x), p1, l), pos.suc(15n, drop(2n, x)))), zs, M, under.up(zs, x, Con{p0, Con{K.pred(p1), copy(15n, drop(2n, x))}}, h, (le.eq(dig(0n, x), p0, e0), (le.pred(dig(1n, x), p1, l), le.copy(15n, drop(2n, x))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inl{+l}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, p2, 1n+dig(3n, x), 1n+dig(4n, x), 1n+dig(5n, x), 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (pos(dig(2n, x), p2, l), pos.suc(14n, drop(3n, x))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{K.pred(p2), copy(14n, drop(3n, x))}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.pred(dig(2n, x), p2, l), le.copy(14n, drop(3n, x)))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inl{+l}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, p3, 1n+dig(4n, x), 1n+dig(5n, x), 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (pos(dig(3n, x), p3, l), pos.suc(13n, drop(4n, x)))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{K.pred(p3), copy(13n, drop(4n, x))}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.pred(dig(3n, x), p3, l), le.copy(13n, drop(4n, x))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inl{+l}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, p4, 1n+dig(5n, x), 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(4n, x), p4, l), pos.suc(12n, drop(5n, x))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{K.pred(p4), copy(12n, drop(5n, x))}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.pred(dig(4n, x), p4, l), le.copy(12n, drop(5n, x)))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inl{+l}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, p5, 1n+dig(6n, x), 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(5n, x), p5, l), pos.suc(11n, drop(6n, x)))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{K.pred(p5), copy(11n, drop(6n, x))}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.pred(dig(5n, x), p5, l), le.copy(11n, drop(6n, x))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inl{+l}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, p6, 1n+dig(7n, x), 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(6n, x), p6, l), pos.suc(10n, drop(7n, x))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{K.pred(p6), copy(10n, drop(7n, x))}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.pred(dig(6n, x), p6, l), le.copy(10n, drop(7n, x)))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inl{+l}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, p7, 1n+dig(8n, x), 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(7n, x), p7, l), pos.suc(9n, drop(8n, x)))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{K.pred(p7), copy(9n, drop(8n, x))}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.pred(dig(7n, x), p7, l), le.copy(9n, drop(8n, x))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inl{+l}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, p8, 1n+dig(9n, x), 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(8n, x), p8, l), pos.suc(8n, drop(9n, x))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{K.pred(p8), copy(8n, drop(9n, x))}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.pred(dig(8n, x), p8, l), le.copy(8n, drop(9n, x)))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inl{+l}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, p9, 1n+dig(10n, x), 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(9n, x), p9, l), pos.suc(7n, drop(10n, x)))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{K.pred(p9), copy(7n, drop(10n, x))}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.pred(dig(9n, x), p9, l), le.copy(7n, drop(10n, x))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inl{+l}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, p10, 1n+dig(11n, x), 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(10n, x), p10, l), pos.suc(6n, drop(11n, x))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{K.pred(p10), copy(6n, drop(11n, x))}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.pred(dig(10n, x), p10, l), le.copy(6n, drop(11n, x)))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, p11, 1n+dig(12n, x), 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(11n, x), p11, l), pos.suc(5n, drop(12n, x)))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{K.pred(p11), copy(5n, drop(12n, x))}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.pred(dig(11n, x), p11, l), le.copy(5n, drop(12n, x))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inr{Tuple{e11, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, p12, 1n+dig(13n, x), 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(12n, x), p12, l), pos.suc(4n, drop(13n, x))))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{p11, Con{K.pred(p12), copy(4n, drop(13n, x))}}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.eq(dig(11n, x), p11, e11), (le.pred(dig(12n, x), p12, l), le.copy(4n, drop(13n, x)))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inr{Tuple{e11, Inr{Tuple{e12, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, p13, 1n+dig(14n, x), 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(13n, x), p13, l), pos.suc(3n, drop(14n, x)))))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{p11, Con{p12, Con{K.pred(p13), copy(3n, drop(14n, x))}}}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.eq(dig(11n, x), p11, e11), (le.eq(dig(12n, x), p12, e12), (le.pred(dig(13n, x), p13, l), le.copy(3n, drop(14n, x))))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inr{Tuple{e11, Inr{Tuple{e12, Inr{Tuple{e13, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, p14, 1n+dig(15n, x), 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(14n, x), p14, l), pos.suc(2n, drop(15n, x))))))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{p11, Con{p12, Con{p13, Con{K.pred(p14), copy(2n, drop(15n, x))}}}}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.eq(dig(11n, x), p11, e11), (le.eq(dig(12n, x), p12, e12), (le.eq(dig(13n, x), p13, e13), (le.pred(dig(14n, x), p14, l), le.copy(2n, drop(15n, x)))))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inr{Tuple{e11, Inr{Tuple{e12, Inr{Tuple{e13, Inr{Tuple{e14, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, p15, 1n+dig(Nu.n16(), x), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(15n, x), p15, l), pos.suc(1n, drop(Nu.n16(), x)))))))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{p11, Con{p12, Con{p13, Con{p14, Con{K.pred(p15), copy(1n, drop(Nu.n16(), x))}}}}}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.eq(dig(11n, x), p11, e11), (le.eq(dig(12n, x), p12, e12), (le.eq(dig(13n, x), p13, e13), (le.eq(dig(14n, x), p14, e14), (le.pred(dig(15n, x), p15, l), le.copy(1n, drop(Nu.n16(), x))))))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) +ks Con{+x, +rest} Tuple{+wx, Tuple{Inr{Tuple{e0, Inr{Tuple{e1, Inr{Tuple{e2, Inr{Tuple{e3, Inr{Tuple{e4, Inr{Tuple{e5, Inr{Tuple{e6, Inr{Tuple{e7, Inr{Tuple{e8, Inr{Tuple{e9, Inr{Tuple{e10, Inr{Tuple{e11, Inr{Tuple{e12, Inr{Tuple{e13, Inr{Tuple{e14, Inr{Tuple{e15, Inl{+l}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, lr}}:
      %app.one(M, x, rest) : Lower(ds, _)
      go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, 1n+p16, ks, rest, List.append(&2, List<&2, Nat>, M, Con{x, Nil{}}), lr, step.add(ds, book, short, M, x, wx, u, +zs => h => v => go(ds, book, short, 1n+p0, 1n+p1, 1n+p2, 1n+p3, 1n+p4, 1n+p5, 1n+p6, 1n+p7, 1n+p8, 1n+p9, 1n+p10, 1n+p11, 1n+p12, 1n+p13, 1n+p14, 1n+p15, p16, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (pos(dig(Nu.n16(), x), p16, l), pos.suc(0n, drop(Nu.n17(), x))))))))))))))))))), zs, M, under.up(zs, x, Con{p0, Con{p1, Con{p2, Con{p3, Con{p4, Con{p5, Con{p6, Con{p7, Con{p8, Con{p9, Con{p10, Con{p11, Con{p12, Con{p13, Con{p14, Con{p15, Con{K.pred(p16), copy(0n, drop(Nu.n17(), x))}}}}}}}}}}}}}}}}}, h, (le.eq(dig(0n, x), p0, e0), (le.eq(dig(1n, x), p1, e1), (le.eq(dig(2n, x), p2, e2), (le.eq(dig(3n, x), p3, e3), (le.eq(dig(4n, x), p4, e4), (le.eq(dig(5n, x), p5, e5), (le.eq(dig(6n, x), p6, e6), (le.eq(dig(7n, x), p7, e7), (le.eq(dig(8n, x), p8, e8), (le.eq(dig(9n, x), p9, e9), (le.eq(dig(10n, x), p10, e10), (le.eq(dig(11n, x), p11, e11), (le.eq(dig(12n, x), p12, e12), (le.eq(dig(13n, x), p13, e13), (le.eq(dig(14n, x), p14, e14), (le.eq(dig(15n, x), p15, e15), (le.pred(dig(Nu.n16(), x), p16, l), le.copy(0n, drop(Nu.n17(), x)))))))))))))))))))), v)))
    case 1n+(+p0) 1n+(+p1) 1n+(+p2) 1n+(+p3) 1n+(+p4) 1n+(+p5) 1n+(+p6) 1n+(+p7) 1n+(+p8) 1n+(+p9) 1n+(+p10) 1n+(+p11) 1n+(+p12) 1n+(+p13) 1n+(+p14) 1n+(+p15) 1n+(+p16) _ Con{+x, +rest} Tuple{_, Tuple{Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, Inr{Tuple{_, e}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, _}}: Empty.absurd(Lower(ds, List.append(&2, List<&2, Nat>, M, Con{x, rest})), e)

# Claim.halts
# -----------

def head.le(y: List<&2, Nat>, n: List<&2, Nat>, h: {Cmp.is_le(Z.Label.cmp(y, n)) == True{} : Bool}) -> {Nat.is_le(Digits.head(y), Digits.head(n)) == True{} : Bool}:
  match y n:
    case Nil{} +n: K.le.of_zero(Digits.head(n))
    case Con{+a, +x} Nil{}: K.ff({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case Con{+a, +x} Con{+b, +y}: (%K.le.cmp(a, b) : {_ == True{} : Bool}; then.le(Nat.cmp(a, b), Z.Label.cmp(x, y), h))

def under.first(ys: List<&2, List<&2, Nat>>, +n: List<&2, Nat>, c: Cap(ys, n), w: Wides(ys)) -> Under(ys, pbound(2n+Digits.head(n), 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n)):
  match ys:
    case Nil{}: Unit{}
    case Con{+y, +r}:
      (a, ct) = c
      (wy, wt) = w
      (wy, (Inl{lt.next(Digits.head(y), Digits.head(n), head.le(y, n, a))}, under.first(r, n, ct, wt)))

def lower.nil(-ds: List<&2, Bk.Def>) -> Lower(ds, Nil{}):
  +N => +s => +w => l => Empty.absurd(Runs(ds, N), nil.no(Empty, N, l))

def runs(N: List<&2, List<&2, Nat>>, +ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, s: Sorted(N), w: Wides(N)) -> Runs(ds, N):
  match N:
    case Nil{}: prog(ds, book, short, Nil{}, lower.nil(ds))
    case Con{+n, +r}:
      (c, _) = s
      (+wn, wr) = w
      prog(ds, book, short, Con{n, r}, go(ds, book, short, 2n+Digits.head(n), 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, (Unit{}, pos.suc(Nu.n16(), Nil{})), Con{n, r}, Nil{}, (wn, (Inl{lt.next(Digits.head(n), Digits.head(n), K.le.refl(Digits.head(n)))}, under.first(r, n, c, wr))), lower.nil(ds)))

def good.halts(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +t: Bk.Term, +g: {Rl.Term.good(t, ds) == True{} : Bool}) -> Halts(ds, t):
  runs(O.Labels.sort(L.Term.labels(t, ds, Nil{})), ds, book, short, sort.sorted(L.Term.labels(t, ds, Nil{})), sort.wide(L.Term.labels(t, ds, Nil{}), labels.wide(t, ds, Nil{})))(t, g, {==})

def halts() -> En.Claim.halts():
  +ds => +book => +short => +t => +live => good.halts(ds, book, short, t, Rl.live.good(ds, t, live))
