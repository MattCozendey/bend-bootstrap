import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/num/int.bend as I
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/f32.bend as Zf32

# A new value for one variable
# ============================

def Two(+s: U32, +u: U32) -> Bool:
  Bool.not(U32.is_eq(s, u)) && Bool.not(U32.is_eq(u, s))

def Apart(+s: U32, ss: List<&2, U32>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{u, rest}:
      Two(s, u) && Apart(s, rest)

# whether no two variables are the same
def Distinct(ss: List<&2, U32>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, +rest}:
      Apart(s, rest) && Distinct(rest)

def In(+s: U32, ss: List<&2, U32>) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{u, rest}:
      Bool.pick(Bool, U32.is_eq(u, s), True{}, In(s, rest))

def apart.in(ss: List<&2, U32>, +s: U32, +t: U32, +h: K.Yes(Apart(s, ss)), g: K.Yes(In(t, ss))) -> K.No(U32.is_eq(s, t)):
  match ss:
    case Nil{}:
      K.ft(K.No(U32.is_eq(s, t)), Equal.sym(Bool, False{}, True{}, g))
    case Con{+u, +rest}:
      By.bool.of(U32.is_eq(u, t), b => @g2: K.Yes(Bool.pick(Bool, b, True{}, In(t, rest))) -> K.No(U32.is_eq(s, t)), e => g2 => (%Q.eq.of(u, t, e) : K.No(U32.is_eq(s, _)); K.not_has(U32.is_eq(s, u), K.and.l(Bool.not(U32.is_eq(s, u)), Bool.not(U32.is_eq(u, s)), K.and.l(Two(s, u), Apart(s, rest), h)))), e => g2 => apart.in(rest, s, t, K.and.r(Two(s, u), Apart(s, rest), h), g2))(g)

def slot.keep(+vt: F.Vals(), +s: U32, +t: U32, +v: U32, +x: Sx.Val, h: E.Slot(vt, s, v), g: K.No(U32.is_eq(s, t))) -> E.Slot(Tr.Tree.set(Sx.Val, vt, t, x), s, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vt, t, x), s), Tr.Tree.get(Sx.Val, vt, s), T.other(Sx.Val, s, t, x, vt, g)) :
    {_ == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}
  h

def slots.keep(ss: List<&2, U32>, vs: List<&2, U32>, +vt: F.Vals(), +t: U32, +x: Sx.Val, h: E.Slots(ss, vs, vt), +g: K.Yes(Apart(t, ss))) -> E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)):
  match ss vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+s, +rest} Con{+v, more} Tuple{a, b}:
      (slot.keep(vt, s, t, v, x, a, K.not_has(U32.is_eq(s, t), K.and.r(Bool.not(U32.is_eq(t, s)), Bool.not(U32.is_eq(s, t)), K.and.l(Two(t, s), Apart(t, rest), g)))), slots.keep(rest, more, vt, t, x, b, K.and.r(Two(t, s), Apart(t, rest), g)))
    case Nil{} Con{_, _} z:
      Empty.absurd(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)), z)
    case Con{+s, _} Nil{} z:
      Empty.absurd(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)), z)

# the variable i is at s, it has a value, and with the value x there the variables have the values vs
def Put(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +ss: List<&2, U32>, +vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, U32, +s => K.P2(K.P2(F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), i), Sp.Var(s, Tt.Ty.word())), Sigma<&2, &2, U32, v => E.Slot(vt, s, v)>),
    K.P2(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x))), K.Yes(In(s, ss))))>

def Var.ok(ss: List<&2, U32>, +j: U32, +i: U32) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{_, rest}:
      Bool.pick(Bool, U32.is_eq(j, i), True{}, Var.ok(rest, U32.inc(j), i))

def put.go(ss: List<&2, U32>, vs: List<&2, U32>, +j: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +i: U32, +x: U32, h: F.Vars(ss, j, f, vals), g: E.Slots(ss, vs, vt),
  o: K.Yes(Var.ok(ss, j, i)), +d: K.Yes(Distinct(ss))) -> Put(f, vals, vt, ss, Me.With(U32, vs, i, j, x), i, x):
  match ss vs h g:
    case Nil{} Nil{} _ _:
      K.ft(Put(f, vals, vt, ss, ss, i, x), Equal.sym(Bool, False{}, True{}, o))
    case Con{+s, +rest} Con{+v, +more} Tuple{(a, _), b} Tuple{+c, +e}:
      -t1 = Me.With(U32, more, i, U32.inc(j), x)
      By.bool.of(U32.is_eq(j, i), b2 => @o2: K.Yes(Bool.pick(Bool, b2, True{}, Var.ok(rest, U32.inc(j), i))) -> Put(f, vals, vt, Con{s, rest}, Bool.pick(List<&2, U32>, b2, Con{x, more}, Con{v, t1}), i, x), e2 => o2 => (s, (((%Q.eq.of(j, i, e2) : F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), _), Sp.Var(s, Tt.Ty.word())); a), (v, c)), ((T.set(Sx.Val, s, Sp.Lit(x), vt), slots.keep(rest, more, vt, s, Sp.Lit(x), e, K.and.l(Apart(s, rest), Distinct(rest), d))), (%Equal.sym(Bool, U32.is_eq(s, s), True{}, Q.eq.same(s)) : K.Yes(Bool.pick(Bool, _, True{}, In(s, rest))); {==})))), e2 => o2 => {\{Tuple: +t => \{Tuple: p => \{Tuple: q => +k => (t, (p, ((slot.keep(vt, s, t, v, Sp.Lit(x), c, apart.in(rest, s, t, K.and.l(Apart(s, rest), Distinct(rest), d), k)), q), By.bool(U32.is_eq(s, t), c2 => K.Yes(Bool.pick(Bool, c2, True{}, In(t, rest))), {==}, k)))); \{}}; \{}}; \{}} : @h2: Put(f, vals, vt, rest, t1, i, x) -> Put(f, vals, vt, Con{s, rest}, Con{v, t1}, i, x)}(put.go(rest, more, U32.inc(j), f, vals, vt, i, x, b, e, o2, K.and.r(Apart(s, rest), Distinct(rest), d))))(o)
    case Nil{} Con{_, _} _ z:
      Empty.absurd(Put(f, vals, vt, ss, Me.With(U32, vs, i, j, x), i, x), z)
    case Con{_, _} Nil{} _ z:
      Empty.absurd(Put(f, vals, vt, ss, vs, i, x), z)

def put(+f: F.Fix, +vals: F.Vals(), +vs: List<&2, U32>, +vt: F.Vals(), +i: U32, +x: U32, h: F.Globals(f, vals), g: E.Slots(F.Fix.ss(f), vs, vt), o: K.Yes(Var.ok(F.Fix.ss(f), 0, i)),
  d: K.Yes(Distinct(F.Fix.ss(f)))) -> Put(f, vals, vt, F.Fix.ss(f), Me.With(U32, vs, i, 0, x), i, x):
  match h:
    case ((_, a), _):
      put.go(F.Fix.ss(f), vs, 0, f, vals, vt, i, x, a, g, o, d)

# The number of a case
# --------------------

def pad.cmp(n: Nat, +m: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, a), Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      W.cmp.same(m, Word.zero(m))
    case 1n++p WCon{+x, +s} WCon{+y, +t}:
      %pad.cmp(p, m, s, t) : {Word.cmp.fin(x, y, Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, s), Sd.Word.pad(p, m, t))) == Word.cmp.fin(x, y, _) : Cmp}
      {==}

def case.is(i: U32, k: U32) -> {I.Int.is_eq(64n, Sd.Word.pad(32n, 32n, Zf32.Float32.bits(i)), Sd.Word.pad(32n, 32n, Zf32.Float32.bits(k))) == U32.is_eq(i, k) : Bool}:
  match i k:
    case U32{+a} U32{+b}:
      %pad.cmp(32n, 32n, a, b) : {Cmp.is_eq(Word.cmp(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b))) == Cmp.is_eq(_) : Bool}
      {==}
