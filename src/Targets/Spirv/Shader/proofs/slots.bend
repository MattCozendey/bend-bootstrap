import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ../../../../Shared/proofs/nums.bend as Nu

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

def apart.pick(b: Bool, +s: U32, +u: U32, +t: U32, -more: Bool, e: {U32.is_eq(u, t) == b : Bool}, h: {U32.is_eq(s, u) == False{} : Bool}, g: Yes(Bool.pick(Bool, b, True{}, more)),
  go: @y: Yes(more) -> {U32.is_eq(s, t) == False{} : Bool}) -> {U32.is_eq(s, t) == False{} : Bool}:
  match b:
    case True{}:
      %U.u32.eq(u, t, e) : {U32.is_eq(s, _) == False{} : Bool}
      h
    case False{}:
      go(g)

def two.l(+s: U32, +u: U32, h: Yes(Two(s, u))) -> {U32.is_eq(s, u) == False{} : Bool}:
  F.not.of(U32.is_eq(s, u), Al.and.l(Bool.not(U32.is_eq(s, u)), Bool.not(U32.is_eq(u, s)), h))

def two.r(+s: U32, +u: U32, h: Yes(Two(s, u))) -> {U32.is_eq(u, s) == False{} : Bool}:
  F.not.of(U32.is_eq(u, s), Al.and.r(Bool.not(U32.is_eq(s, u)), Bool.not(U32.is_eq(u, s)), h))

def apart.in(ss: List<&2, U32>, +s: U32, +t: U32, +h: Yes(Apart(s, ss)), g: Yes(In(t, ss))) -> {U32.is_eq(s, t) == False{} : Bool}:
  match ss:
    case Nil{}:
      T.clash({U32.is_eq(s, t) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, g))
    case Con{+u, +rest}:
      apart.pick(U32.is_eq(u, t), s, u, t, In(t, rest), {==}, two.l(s, u, Al.and.l(Two(s, u), Apart(s, rest), h)), g,
        y => apart.in(rest, s, t, Al.and.r(Two(s, u), Apart(s, rest), h), y))

def slot.keep(+vt: F.Vals(), +s: U32, +t: U32, +v: U32, +x: Sx.Val, h: E.Slot(vt, s, v), g: {U32.is_eq(s, t) == False{} : Bool}) -> E.Slot(Tr.Tree.set(Sx.Val, vt, t, x), s, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vt, t, x), s), Tr.Tree.get(Sx.Val, vt, s), T.other(Sx.Val, s, t, x, vt, g)) :
    {_ == Some{Sp.Lit(v)} : Maybe<&2, Sx.Val>}
  h

def slots.keep(ss: List<&2, U32>, vs: List<&2, U32>, +vt: F.Vals(), +t: U32, +x: Sx.Val, h: E.Slots(ss, vs, vt), +g: Yes(Apart(t, ss))) -> E.Slots(ss, vs, Tr.Tree.set(Sx.Val, vt, t, x)):
  match ss vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+s, +rest} Con{+v, more} Tuple{a, b}:
      (slot.keep(vt, s, t, v, x, a, two.r(t, s, Al.and.l(Two(t, s), Apart(t, rest), g))), slots.keep(rest, more, vt, t, x, b, Al.and.r(Two(t, s), Apart(t, rest), g)))
    case Nil{} Con{+v, +more} z:
      Empty.absurd(E.Slots(Nil{}, Con{v, more}, Tr.Tree.set(Sx.Val, vt, t, x)), z)
    case Con{+s, +rest} Nil{} z:
      Empty.absurd(E.Slots(Con{s, rest}, Nil{}, Tr.Tree.set(Sx.Val, vt, t, x)), z)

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

def in.head(+s: U32, -more: Bool) -> Yes(Bool.pick(Bool, U32.is_eq(s, s), True{}, more)):
  %Equal.sym(Bool, U32.is_eq(s, s), True{}, Al.u32.same(s)) : Yes(Bool.pick(Bool, _, True{}, more))
  {==}

def in.tail(b: Bool, h: Yes(b), c: Bool) -> Yes(Bool.pick(Bool, c, True{}, b)):
  match c:
    case True{}:
      {==}
    case False{}:
      h

def put.over(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +s: U32, +v: U32, +rest: List<&2, U32>, +ws: List<&2, U32>, +i: U32, +x: U32, a: E.Slot(vt, s, v), g: Yes(Apart(s, rest)), +t: U32,
  p: K.P2(F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), i), Sp.Var(t, Tt.Ty.word())), Sigma<&2, &2, U32, u => E.Slot(vt, t, u)>), q: E.Slots(rest, ws, Tr.Tree.set(Sx.Val, vt, t, Sp.Lit(x))),
  +k: Yes(In(t, rest))) -> Put(f, vals, vt, Con{s, rest}, Con{v, ws}, i, x):
  (t, (p, ((slot.keep(vt, s, t, v, Sp.Lit(x), a, apart.in(rest, s, t, g, k)), q), in.tail(In(t, rest), k, U32.is_eq(s, t)))))

def put.skip(+f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +s: U32, +v: U32, +rest: List<&2, U32>, +ws: List<&2, U32>, +i: U32, +x: U32, h: Put(f, vals, vt, rest, ws, i, x), a: E.Slot(vt, s, v),
  g: Yes(Apart(s, rest))) -> Put(f, vals, vt, Con{s, rest}, Con{v, ws}, i, x):
  match h:
    case (+t, (p, (q, k))):
      put.over(f, vals, vt, s, v, rest, ws, i, x, a, g, t, p, q, k)

def put.pick(b: Bool, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +s: U32, +v: U32, +rest: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +j: U32, +i: U32, +x: U32, -more: Bool,
  e: {U32.is_eq(j, i) == b : Bool}, a: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), j), Sp.Var(s, Tt.Ty.word())), +c: E.Slot(vt, s, v), d: E.Slots(rest, vs, vt), +g: Yes(Apart(s, rest)),
  o: Yes(Bool.pick(Bool, b, True{}, more)), go: @y: Yes(more) -> @z: E.Slots(rest, vs, vt) -> Put(f, vals, vt, rest, ws, i, x)) ->
  Put(f, vals, vt, Con{s, rest}, Bool.pick(List<&2, U32>, b, Con{x, vs}, Con{v, ws}), i, x):
  match b:
    case True{}:
      (s, (((%U.u32.eq(j, i, e) : F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), _), Sp.Var(s, Tt.Ty.word())); a), (v, c)),
        ((T.set(Sx.Val, s, Sp.Lit(x), vt), slots.keep(rest, vs, vt, s, Sp.Lit(x), d, g)), in.head(s, In(s, rest)))))
    case False{}:
      put.skip(f, vals, vt, s, v, rest, ws, i, x, go(o)(d), c, g)

def put.go(ss: List<&2, U32>, vs: List<&2, U32>, +j: U32, +f: F.Fix, +vals: F.Vals(), +vt: F.Vals(), +i: U32, +x: U32, h: F.Vars(ss, j, f, vals), g: E.Slots(ss, vs, vt),
  o: Yes(Var.ok(ss, j, i)), +d: Yes(Distinct(ss))) -> Put(f, vals, vt, ss, Me.With(U32, vs, i, j, x), i, x):
  match ss vs h g:
    case Nil{} Nil{} _ _:
      T.clash(Put(f, vals, vt, Nil{}, Nil{}, i, x), Equal.sym(Bool, False{}, True{}, o))
    case Con{+s, +rest} Con{+v, +more} Tuple{(a, _), b} Tuple{c, e}:
      put.pick(U32.is_eq(j, i), f, vals, vt, s, v, rest, more, Me.With(U32, more, i, U32.inc(j), x), j, i, x, Var.ok(rest, U32.inc(j), i), {==}, a, c, e,
        Al.and.l(Apart(s, rest), Distinct(rest), d), o, y => z => put.go(rest, more, U32.inc(j), f, vals, vt, i, x, b, z, y, Al.and.r(Apart(s, rest), Distinct(rest), d)))
    case Nil{} Con{+v, +more} _ z:
      Empty.absurd(Put(f, vals, vt, Nil{}, Me.With(U32, Con{v, more}, i, j, x), i, x), z)
    case Con{+s, +rest} Nil{} _ z:
      Empty.absurd(Put(f, vals, vt, Con{s, rest}, Nil{}, i, x), z)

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

def case.is(i: U32, k: U32) -> {I.Int.is_eq(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(i)), Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k))) == U32.is_eq(i, k) : Bool}:
  match i k:
    case U32{+a} U32{+b}:
      Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Word.cmp(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), a), Sd.Word.pad(Nu.n32(), Nu.n32(), b)), Word.cmp(Nu.n32(), a, b), pad.cmp(Nu.n32(), Nu.n32(), a, b))
