# The host: a step from the program before it
# ===========================================
#
# Such a step has the layout of the program o before it, or o had no function (room). So the
# old parts that it can find are those of o (olds.all). And the names of a part that stays
# are the same: both programs have full names, or the part is one of the runtime (names).

import Base
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_tree.bend as R
import ../../../Compiler/Wasm/Link/proofs/num_slots.bend as N
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ./host_looks.bend as L
import ./host_step.bend as St
import ./host_same.bend as Sm
import ./host_turn.bend as T
import ./host_any.bend as An
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/sums.bend as Su
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# No function
# -----------

# a tree of no page is empty
def zero.none(d: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(d, 0n, a, y, deep, t)) -> {t == Lk.Pages.none{} : Lk.Pages}:
  match d:
    case 0n:
      g
    case 1n++e:
      (h, k) = g
      (gl, gh) = k
      -t1: Lk.Pages = Lk.Pages.none{}
      Equal.trans(Lk.Pages, t, Te.pair.lo(t), t1, h,
        (%Equal.sym(Lk.Pages, Lk.Pages.lo(t), t1, zero.none(e, a, y, deep, Lk.Pages.lo(t), gl)) : {Lk.Pages.pair(_, Lk.Pages.hi(t)) == t1 : Lk.Pages};
         %Equal.sym(Lk.Pages, Lk.Pages.hi(t), t1, zero.none(e, Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), gh)) : {Lk.Pages.pair(t1, _) == t1 : Lk.Pages}; {==}))

# FACT: a program without functions has no page
def pages.none(+deep: Nat, +o: Lk.Linked, g: W.Good(deep, o), z: {Lk.Linked.count(o) == 0n : Nat}) -> {Lk.Linked.pages(o) == Lk.Pages.none{} : Lk.Pages}:
  zero.none(deep, 0n, P.Lay(W.End(o), W.W(o)), deep, Lk.Linked.pages(o), (%z : R.Good(deep, U32.to_nat(Lk.Form.count(Lk.Form.of(U32.from_nat(_)))), 0n, P.Lay(W.End(o), W.W(o)), deep, Lk.Linked.pages(o)); g))

# The old parts
# -------------

# o has no function, or the pages of l come after as many numbers and have as many ones
def Room(+o: Lk.Linked, +l: Lk.Linked) -> Data:
  Either<&2, &2, {Lk.Linked.count(o) == 0n : Nat}, {Lk.Linked.layout(o) == Lk.Linked.layout(l) : Lk.Layout}>

def Firsts(+o: Lk.Linked) -> L.Parts():
  [Lk.Linked.first(o)]

def Overs(+o: Lk.Linked) -> L.Parts():
  [Lk.Linked.over(o)]

# FACT: the step finds the parts of o
def olds.all(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, g: W.Good(deep, o), r: Room(o, l)) -> {St.Olds(deep, o, l, Firsts(o), Overs(o)) == W.All(deep, o) : L.Parts()}:
  match r:
    case Inl{z}:
      -t3 = P.Lay(W.End(o), W.W(o))
      -t2 = Lk.Pages.parts(deep, Lk.Pages.none{}, 0, t3, Overs(o))
      -t1 = Lk.Linked.first(o)
      +e = pages.none(deep, o, g, z)
      %Equal.sym(Lk.Pages, Lk.Linked.pages(o), Lk.Pages.none{}, e) : {Con{t1, Lk.Pages.parts(deep, _, 0, Lk.Linked.layout(l), Overs(o))} == Con{t1, Lk.Pages.parts(deep, _, 0, t3, Overs(o))} : L.Parts()}
      %Equal.sym(L.Parts(), Lk.Pages.parts(deep, Lk.Pages.none{}, 0, Lk.Linked.layout(l), Overs(o)), Overs(o), P.none.parts(deep, 0, Lk.Linked.layout(l), Overs(o))) : {Con{t1, _} == Con{t1, t2} : L.Parts()}
      %Equal.sym(L.Parts(), t2, Overs(o), P.none.parts(deep, 0, t3, Overs(o))) : {Con{t1, Overs(o)} == Con{t1, _} : L.Parts()}
      {==}
    case Inr{e}:
      %e : {Con{Lk.Linked.first(o), Lk.Pages.parts(deep, Lk.Linked.pages(o), 0, _, Overs(o))} == W.All(deep, o) : L.Parts()}
      {==}

def old(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked) -> An.Old(deep, o, l, Firsts(o), Overs(o)):
  ({\{Nil: Unit{}; \{Con: _ => _ => Inl{{==}}; \{}}} : @ss2: L.Slots() -> L.Had(Lk.Slots.some(ss2), Con{Lk.Part{0, 0, ss2}, Lk.Pages.parts(deep, Lk.Linked.pages(o), 0, Lk.Linked.layout(l), Overs(o))}, Lk.Part{0, 0, Te.slots.runtime(l)})}(Te.slots.runtime(o)), St.had.old(Lk.Linked.over(o), Lk.Linked.over(l), Nil{}))

# Names
# -----

def Keeps(+o: Lk.Linked, +l: Lk.Linked) -> Data:
  K.Yes(Bool.or(Nat.is_eq(Lk.Linked.count(o), 0n), Bool.and(Lk.Linked.is_full(o), Lk.Linked.is_full(l))))

def full(+l: Lk.Linked, e: K.Yes(Lk.Linked.is_full(l))) -> {Lk.Linked.naming(l) == Lk.Naming.full{} : Lk.Naming}:
  %Equal.sym(Bool, Lk.Linked.is_full(l), True{}, e) : {Lk.Naming.if(_, Lk.Linked.members(l)) == Lk.Naming.full{} : Lk.Naming}
  {==}

def owned.in(ps: L.Parts(), +p: Lk.Part, i: L.In(ps, p), o: P.Owned(ps)) -> N.Owned(Lk.Part.slots(p)):
  match ps i:
    case Nil{} +e:
      K.ff(N.Owned(Lk.Part.slots(p)), e)
    case Con{Lk.Part{_, _, _}, _} Inl{e}:
      (a, _) = o
      %e : N.Owned(Lk.Part.slots(_))
      a
    case Con{Lk.Part{_, _, _}, +rest} Inr{k}:
      (_, b) = o
      owned.in(rest, p, k, b)

# FACT
def room(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat, h: K.Yes(Mk.Starts(o, rt, es))) -> Room(o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))):
  -t2 = Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))
  +t1 = Lk.Linked.layout(Lk.Linked.edited(o, rt, es))
  By.bool.of(Nat.is_eq(Lk.Linked.count(o), 0n), b => @h2: K.Yes(Bool.or(b, Lk.Layout.is_eq(Lk.Linked.layout(o), t1))) -> Room(o, t2), eb => h2 => Inl{K.eq.nat(Lk.Linked.count(o), 0n, eb)}, eb => h2 => Inr{Equal.trans(Lk.Layout, Lk.Linked.layout(o), t1, Lk.Linked.layout(t2), Sp.layout.eq(Lk.Linked.layout(o), t1, h2), (%T.on.linked(o, rt, es, deep) : {t1 == Lk.Linked.layout(_) : Lk.Layout}; {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Lk.Linked -> {Lk.Linked.layout(Lk.Linked.edited(o2, rt, es)) == Lk.Linked.layout(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o2, rt, es), Lk.Linked.pages(o2), T.Cs(o, rt, es, deep), deep), T.Ps(o, rt, es, deep))) : Lk.Layout}}(o)))})(h)
