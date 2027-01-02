import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ../../../../Shared/proofs/split.bend as By

# A new value for one variable
# ============================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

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

def apart.in(ss: List<&2, U32>, +s: U32, +t: U32, +h: Yes(Apart(s, ss)), g: Yes(In(t, ss))) -> {U32.is_eq(s, t) == False{} : Bool}:
  match ss:
    case Nil{}:
      T.clash({U32.is_eq(s, t) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, g))
    case Con{+u, +rest}:
      By.bool.of(U32.is_eq(u, t), b => @g2: Yes(Bool.pick(Bool, b, True{}, In(t, rest))) -> {U32.is_eq(s, t) == False{} : Bool}, e => g2 => (%U.u32.eq(u, t, e) : {U32.is_eq(s, _) == False{} : Bool}; F.not.of(U32.is_eq(s, u), Al.and.l(Bool.not(U32.is_eq(s, u)), Bool.not(U32.is_eq(u, s)), Al.and.l(Two(s, u), Apart(s, rest), h)))), e => g2 => apart.in(rest, s, t, Al.and.r(Two(s, u), Apart(s, rest), h), g2))(g)

def slot.keep(+vt: F.Vals(), +s: U32, +t: U32, +v: U32, +x: Sx.Val, h: E.Slot(vt, s, v), g: {U32.is_eq(s, t) == False{} : Bool}) -> E.Slot(Tr.Tree.set(Sx.Val, vt, t, x), s, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vt, t, x), s), Tr.Tree.get(Sx.Val, vt, s), T.other(Sx.Val, s, t, x, vt, g)) :
    {_ == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}
  h

def slots.keep(ss: List<&2, U32>, vs: List<&2, U32>, +vt: F.Vals(), +t: U32, +x: Sx.Val, h: E.Slots(ss, vs, vt), +g: Yes(Apart(t, ss))) -> E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)):
  match ss vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+s, +rest} Con{+v, more} Tuple{a, b}:
      (slot.keep(vt, s, t, v, x, a, F.not.of(U32.is_eq(s, t), Al.and.r(Bool.not(U32.is_eq(t, s)), Bool.not(U32.is_eq(s, t)), Al.and.l(Two(t, s), Apart(t, rest), g)))), slots.keep(rest, more, vt, t, x, b, Al.and.r(Two(t, s), Apart(t, rest), g)))
    case Nil{} Con{_, _} z:
      Empty.absurd(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)), z)
    case Con{+s, _} Nil{} z:
      Empty.absurd(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)), z)

# the variable i is at s, it has a value, and with the value x there the variables have the values vs
def Put(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +ss: List<&2, U32>, +vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, U32, +s => K.P2(K.P2(F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), i), Sp.Var(s, Tt.Ty.word())), Sigma<&2, &2, U32, v => E.Slot(vt, s, v)>),
    K.P2(E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x))), Yes(In(s, ss))))>

def Var.ok(ss: List<&2, U32>, +j: U32, +i: U32) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{_, rest}:
      Bool.pick(Bool, U32.is_eq(j, i), True{}, Var.ok(rest, U32.inc(j), i))

def put.go(ss: List<&2, U32>, vs: List<&2, U32>, +j: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +i: U32, +x: U32, h: F.Vars(ss, j, f, vals), g: E.Slots(ss, vs, vt),
  o: Yes(Var.ok(ss, j, i)), +d: Yes(Distinct(ss))) -> Put(f, vals, vt, ss, Me.With(U32, vs, i, j, x), i, x):
  match ss vs h g:
    case Nil{} Nil{} _ _:
      T.clash(Put(f, vals, vt, ss, ss, i, x), Equal.sym(Bool, False{}, True{}, o))
    case Con{+s, +rest} Con{+v, +more} Tuple{(a, _), b} Tuple{+c, +e}:
      By.bool.of(U32.is_eq(j, i), b2 => @o2: Yes(Bool.pick(Bool, b2, True{}, Var.ok(rest, U32.inc(j), i))) -> Put(f, vals, vt, Con{s, rest}, Bool.pick(List<&2, U32>, b2, Con{x, more}, Con{v, Me.With(U32, more, i, U32.inc(j), x)}), i, x), e2 => o2 => (s, (((%U.u32.eq(j, i, e2) : F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), _), Sp.Var(s, Tt.Ty.word())); a), (v, c)), ((T.set(Sx.Val, s, Sp.Lit(x), vt), slots.keep(rest, more, vt, s, Sp.Lit(x), e, Al.and.l(Apart(s, rest), Distinct(rest), d))), (%Equal.sym(Bool, U32.is_eq(s, s), True{}, Al.u32.same(s)) : Yes(Bool.pick(Bool, _, True{}, In(s, rest))); {==})))), e2 => o2 => {\{Tuple: +t => \{Tuple: p => \{Tuple: q => +k => (t, (p, ((slot.keep(vt, s, t, v, Sp.Lit(x), c, apart.in(rest, s, t, Al.and.l(Apart(s, rest), Distinct(rest), d), k)), q), By.bool(U32.is_eq(s, t), c2 => Yes(Bool.pick(Bool, c2, True{}, In(t, rest))), {==}, k)))); \{}}; \{}}; \{}} : @h2: Put(f, vals, vt, rest, Me.With(U32, more, i, U32.inc(j), x), i, x) -> Put(f, vals, vt, Con{s, rest}, Con{v, Me.With(U32, more, i, U32.inc(j), x)}, i, x)}(put.go(rest, more, U32.inc(j), f, vals, vt, i, x, b, e, o2, Al.and.r(Apart(s, rest), Distinct(rest), d))))(o)
    case Nil{} Con{_, _} _ z:
      Empty.absurd(Put(f, vals, vt, ss, Me.With(U32, vs, i, j, x), i, x), z)
    case Con{_, _} Nil{} _ z:
      Empty.absurd(Put(f, vals, vt, ss, vs, i, x), z)

def put(+f: F.Fix, +vals: F.Vals(), +vs: List<&2, U32>, +vt: F.Vals(), +i: U32, +x: U32, h: F.Globals(f, vals), g: E.Slots(F.Fix.ss(f), vs, vt), o: Yes(Var.ok(F.Fix.ss(f), 0, i)),
  d: Yes(Distinct(F.Fix.ss(f)))) -> Put(f, vals, vt, F.Fix.ss(f), Me.With(U32, vs, i, 0, x), i, x):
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
      Equal.cong(Cmp, Cmp, z => Word.cmp.fin(x, y, z), Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, s), Sd.Word.pad(p, m, t)), Word.cmp(p, s, t), pad.cmp(p, m, s, t))

def case.is(i: U32, k: U32) -> {I.Int.is_eq(64n, Sd.Word.pad(32n, 32n, Me.Word.of(i)), Sd.Word.pad(32n, 32n, Me.Word.of(k))) == U32.is_eq(i, k) : Bool}:
  match i k:
    case U32{+a} U32{+b}:
      Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Word.cmp(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)), Word.cmp(32n, a, b), pad.cmp(32n, 32n, a, b))
