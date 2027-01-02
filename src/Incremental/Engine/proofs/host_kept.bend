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
      Equal.trans(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), Lk.Pages.none{}, h,
        (%Equal.sym(Lk.Pages, Lk.Pages.lo(t), Lk.Pages.none{}, zero.none(e, a, y, deep, Lk.Pages.lo(t), gl)) : {Lk.Pages.pair(_, Lk.Pages.hi(t)) == Lk.Pages.none{} : Lk.Pages};
         %Equal.sym(Lk.Pages, Lk.Pages.hi(t), Lk.Pages.none{}, zero.none(e, Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), gh)) : {Lk.Pages.pair(Lk.Pages.none{}, _) == Lk.Pages.none{} : Lk.Pages}; {==}))

# FACT: a program without functions has no page
def pages.none(+deep: Nat, +o: Lk.Linked, g: W.Good(deep, o), z: {Lk.Linked.count(o) == 0n : Nat}) -> {Lk.Linked.pages(o) == Lk.Pages.none{} : Lk.Pages}:
  zero.none(deep, 0n, P.Lay(W.End(o), W.W(o)), deep, Lk.Linked.pages(o), (%Equal.cong(Nat, Nat, n => U32.to_nat(Lk.Form.count(Lk.Form.of(U32.from_nat(n)))), Lk.Linked.count(o), 0n, z) : R.Good(deep, _, 0n, P.Lay(W.End(o), W.W(o)), deep, Lk.Linked.pages(o)); g))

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
      +e = pages.none(deep, o, g, z)
      %Equal.sym(Lk.Pages, Lk.Linked.pages(o), Lk.Pages.none{}, e) : {Con{Lk.Linked.first(o), Lk.Pages.parts(deep, _, 0, Lk.Linked.layout(l), Overs(o))} == Con{Lk.Linked.first(o), Lk.Pages.parts(deep, _, 0, P.Lay(W.End(o), W.W(o)), Overs(o))} : L.Parts()}
      %Equal.sym(L.Parts(), Lk.Pages.parts(deep, Lk.Pages.none{}, 0, Lk.Linked.layout(l), Overs(o)), Overs(o), P.none.parts(deep, 0, Lk.Linked.layout(l), Overs(o))) : {Con{Lk.Linked.first(o), _} == Con{Lk.Linked.first(o), Lk.Pages.parts(deep, Lk.Pages.none{}, 0, P.Lay(W.End(o), W.W(o)), Overs(o))} : L.Parts()}
      %Equal.sym(L.Parts(), Lk.Pages.parts(deep, Lk.Pages.none{}, 0, P.Lay(W.End(o), W.W(o)), Overs(o)), Overs(o), P.none.parts(deep, 0, P.Lay(W.End(o), W.W(o)), Overs(o))) : {Con{Lk.Linked.first(o), Overs(o)} == Con{Lk.Linked.first(o), _} : L.Parts()}
      {==}
    case Inr{e}:
      %e : {Con{Lk.Linked.first(o), Lk.Pages.parts(deep, Lk.Linked.pages(o), 0, _, Overs(o))} == W.All(deep, o) : L.Parts()}
      {==}

def old(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked) -> An.Old(deep, o, l, Firsts(o), Overs(o)):
  (St.had.first(o, l, Lk.Pages.parts(deep, Lk.Linked.pages(o), 0, Lk.Linked.layout(l), Overs(o))), St.had.old(Lk.Linked.over(o), Lk.Linked.over(l), Nil{}))

# Names
# -----

def Keeps(+o: Lk.Linked, +l: Lk.Linked) -> Data:
  {Bool.or(Nat.is_eq(Lk.Linked.count(o), 0n), Bool.and(Lk.Linked.is_full(o), Lk.Linked.is_full(l))) == True{} : Bool}

def full(+l: Lk.Linked, e: {Lk.Linked.is_full(l) == True{} : Bool}) -> {Lk.Linked.naming(l) == Lk.Naming.full{} : Lk.Naming}:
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

# FACT: the names of the part p of o, when it stays as the part q of l
def names(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +g: W.Good(deep, o), oo: P.Owned(W.All(deep, o)), ol: P.Owned(W.All(deep, l)), +p: Lk.Part, +q: Lk.Part, +i: L.In(W.All(deep, o), p), j: L.In(W.All(deep, l), q), k: Keeps(o, l)) -> Sm.Names(p, q, Lk.Linked.naming(o), Lk.Linked.naming(l)):
  (owned.in(W.All(deep, o), p, i, oo), (owned.in(W.All(deep, l), q, j, ol), By.bool.of(Nat.is_eq(Lk.Linked.count(o), 0n), b => @k2: {Bool.or(b, Bool.and(Lk.Linked.is_full(o), Lk.Linked.is_full(l))) == True{} : Bool} -> Either<&2, &2, K.P2({Lk.Linked.naming(o) == Lk.Naming.full{} : Lk.Naming}, {Lk.Linked.naming(l) == Lk.Naming.full{} : Lk.Naming}), Sm.Rts(Lk.Part.slots(p))>, eb => k2 => Inr{{\{Inl: f => (%f : Sm.Rts(Lk.Part.slots(_)); W.runtime.home(Lk.Linked.runtime(o))); \{Inr: j2 => (+e = pages.none(deep, o, g, K.eq.nat(Lk.Linked.count(o), 0n, eb)); {\{Inl: f2 => (%f2 : Sm.Rts(Lk.Part.slots(_)); %Equal.sym(L.Slots(), Lk.Part.slots(Lk.Linked.over(o)), Nil{}, Equal.cong(Lk.Pages, L.Slots(), t => Lk.Funcs.slots(Lk.Pages.over(t, Nil{}), Nil{}), Lk.Linked.pages(o), Lk.Pages.none{}, e)) : Sm.Rts(_); Unit{}); \{Inr: z2 => K.ff(Sm.Rts(Lk.Part.slots(p)), z2); \{}}} : @i2: L.In([Lk.Linked.over(o)], p) -> Sm.Rts(Lk.Part.slots(p))}((%P.none.parts(deep, N.U(0n), P.Lay(W.End(o), W.W(o)), [Lk.Linked.over(o)]) : L.In(_, p); (%e : L.In(Lk.Pages.parts(deep, _, N.U(0n), P.Lay(W.End(o), W.W(o)), [Lk.Linked.over(o)]), p); j2)))); \{}}} : @i3: L.In(W.All(deep, o), p) -> Sm.Rts(Lk.Part.slots(p))}(i)}, eb => k2 => (+h = k2; Inl{(full(o, K.and.l(Lk.Linked.is_full(o), Lk.Linked.is_full(l), h)), full(l, K.and.r(Lk.Linked.is_full(o), Lk.Linked.is_full(l), h)))}))(k)))

# FACT
def room(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat, h: {Mk.Starts(o, rt, es) == True{} : Bool}) -> Room(o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))):
  By.bool.of(Nat.is_eq(Lk.Linked.count(o), 0n), b => @h2: {Bool.or(b, Lk.Layout.is_eq(Lk.Linked.layout(o), Lk.Linked.layout(Lk.Linked.edited(o, rt, es)))) == True{} : Bool} -> Room(o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), eb => h2 => Inl{K.eq.nat(Lk.Linked.count(o), 0n, eb)}, eb => h2 => Inr{Equal.trans(Lk.Layout, Lk.Linked.layout(o), Lk.Linked.layout(Lk.Linked.edited(o, rt, es)), Lk.Linked.layout(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), Sp.layout.eq(Lk.Linked.layout(o), Lk.Linked.layout(Lk.Linked.edited(o, rt, es)), h2), (%T.on.linked(o, rt, es, deep) : {Lk.Linked.layout(Lk.Linked.edited(o, rt, es)) == Lk.Linked.layout(_) : Lk.Layout}; {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Lk.Linked -> {Lk.Linked.layout(Lk.Linked.edited(o2, rt, es)) == Lk.Linked.layout(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o2, rt, es), Lk.Linked.pages(o2), T.Cs(o, rt, es, deep), deep), T.Ps(o, rt, es, deep))) : Lk.Layout}}(o)))})(h)

def keeps.of(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat, h: {Lk.Step.keeps(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == True{} : Bool}) -> Keeps(o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))):
  +l = Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), T.Cs(o, rt, es, deep), deep), T.Ps(o, rt, es, deep))
  %T.on.linked(o, rt, es, deep) : Keeps(o, _)
  (%Equal.sym(Lk.Step, Lk.Step{o, l, es, T.Ps(o, rt, es, deep), T.Cs(o, rt, es, deep)}, Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), T.on.is(o, rt, es, deep)) : {Lk.Step.keeps(_) == True{} : Bool}; h)
