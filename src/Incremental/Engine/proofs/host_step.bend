# The host: what a step sends
# ===========================
#
# The patches of a step are the heads, the start, the looks at the parts, and the functions
# of some homes (patches.is). Each part of the new program has a look, or it is one of the
# old parts that the step can find (fair, from). A step from nothing finds none (none.olds).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_parts.bend as P
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_fns.bend as Fn
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/Wasm/Object/impl.bend as Ob

# The patches
# -----------

# the numbers of the runtime of the program o, which was there; None{} when it has none
def Old.starts(o: Lk.Linked) -> Maybe<&2, L.Slots()>:
  Lk.Slots.some(Lk.Runtime.slots(Lk.Linked.runtime(o)))

def Old.sum(+o: Lk.Linked) -> Lk.Sum:
  Lk.Linked.sum(Lk.Runtime.slots(Lk.Linked.runtime(o)), o)

# the looks of a step from o to l, with the changes cs
def Looks(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes) -> L.Looks():
  +q = Lk.Linked.over(l)
  Con{L.Look.at{Old.starts(o), Lk.Linked.first(l)}, L.tree(deep, Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), [L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}])}

# the functions that go out: those of the runtime and of the homes hs
def Fns(+o: Lk.Linked, +l: Lk.Linked, hs: Fn.Homes()) -> A.Patches():
  Lk.Homes.patches(Con{Nt.Home.rt{}, hs}, o, l, Nil{})

def Low(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, hs: Fn.Homes()) -> A.Patches():
  L.Walk(Looks(deep, o, l, cs), Lk.Linked.naming(l), Fns(o, l, hs))

def Starts(+o: Lk.Linked, +l: Lk.Linked, r: A.Patches()) -> A.Patches():
  +z = Lk.Total.sum(Lk.Linked.total(l))
  +n = Lk.Linked.size(l)
  Lk.Start.patch(Lk.Start.is_same(Old.sum(o), z, Lk.Linked.size(o), n), z, n, r)

def Heads(+l: Lk.Linked, r: A.Patches()) -> A.Patches():
  Lk.Heads.patches(Lk.Linked.total(l), Lk.Linked.size(l), U32.inc(U32.inc(Lk.Linked.width(l))), Lk.Linked.funcs(l), Lk.Linked.alloc(l), r)

def Sent(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, hs: Fn.Homes()) -> A.Patches():
  Heads(l, Starts(o, l, Low(deep, o, l, cs, hs)))

def low.is(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +n: Lk.Naming, +r: A.Patches()) ->
  {Lk.Part.patch(Old.starts(o), Lk.Linked.first(l), n, Lk.Pages.patches(deep, Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), n, Lk.Part.patch(Lk.Part.old(Lk.Linked.over(o), Lk.Linked.over(l)), Lk.Linked.over(l), n, r))) == L.Walk(Looks(deep, o, l, cs), n, r) : A.Patches()}:
  +q = Lk.Linked.over(l)
  Equal.cong(A.Patches(), A.Patches(), x => Lk.Part.patch(Old.starts(o), Lk.Linked.first(l), n, x), Lk.Pages.patches(deep, Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), n, L.Walk([L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}], n, r)),
    L.Walk(L.tree(deep, Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), [L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}]), n, r),
    L.tree.walk(deep, Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), n, [L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}], r))

# FACT
def patches.is(+o: Lk.Linked, +l: Lk.Linked, -es: List<&2, Be.Edit<Ob.Obj>>, -ps: List<&2, Lk.Put>, +cs: Lk.Changes, +hs: Fn.Homes()) -> {Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, hs) == Sent(Lk.Pages.depth(), o, l, cs, hs) : A.Patches()}:
  Equal.cong(A.Patches(), A.Patches(), x => Heads(l, Starts(o, l, x)),
    Lk.Part.patch(Old.starts(o), Lk.Linked.first(l), Lk.Linked.naming(l), Lk.Pages.patches(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(l), cs, 0, Lk.Linked.layout(l), Lk.Linked.naming(l), Lk.Part.patch(Lk.Part.old(Lk.Linked.over(o), Lk.Linked.over(l)), Lk.Linked.over(l), Lk.Linked.naming(l), Fns(o, l, hs)))),
    Low(Lk.Pages.depth(), o, l, cs, hs), low.is(Lk.Pages.depth(), o, l, cs, Lk.Linked.naming(l), Fns(o, l, hs)))

# Parts of the program before
# ---------------------------

def slots.some(ss: L.Slots(), -ts: L.Slots(), +os: L.Parts()) -> L.Had(Lk.Slots.some(ss), Con{Lk.Part{0, 0, ss}, os}, Lk.Part{0, 0, ts}):
  match ss:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      Inl{{==}}

def had.first(+o: Lk.Linked, +l: Lk.Linked, +os: L.Parts()) -> L.Had(Old.starts(o), Con{Lk.Linked.first(o), os}, Lk.Linked.first(l)):
  slots.some(Lk.Runtime.slots(Lk.Linked.runtime(o)), Lk.Runtime.slots(Lk.Linked.runtime(l)), os)

def old.if(b: Bool, +j: U32, +i: U32, +ss: L.Slots(), +k: U32, +x: U32, +ts: L.Slots(), +os: L.Parts(), e: {Bool.and(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x))) == b : Bool}) -> L.Had(Lk.Part.old.if(b, ss), Con{Lk.Part{j, i, ss}, os}, Lk.Part{k, x, ts}):
  match b:
    case True{}:
      +f = {K.and.r(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x)), e) : {Bool.and(U32.is_eq(j, k), U32.is_eq(i, x)) == True{} : Bool}}
      %Fn.u32.is(j, k, K.and.l(U32.is_eq(j, k), U32.is_eq(i, x), f)) : L.In(Con{Lk.Part{j, i, ss}, os}, Lk.Part{_, x, ss})
      %Fn.u32.is(i, x, K.and.r(U32.is_eq(j, k), U32.is_eq(i, x), f)) : L.In(Con{Lk.Part{j, i, ss}, os}, Lk.Part{j, _, ss})
      Inl{{==}}
    case False{}:
      Unit{}

def had.old(p: Lk.Part, q: Lk.Part, +os: L.Parts()) -> L.Had(Lk.Part.old(p, q), Con{p, os}, q):
  match p q:
    case Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      old.if(Bool.and(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x))), j, i, ss, k, x, ts, os, {==})

# before all other old parts come fo
def in.app(fo: L.Parts(), +os: L.Parts(), +q: Lk.Part, h: L.In(os, q)) -> L.In(List.append(&2, Lk.Part, fo, os), q):
  match fo:
    case Nil{}:
      h
    case Con{_, +rest}:
      Inr{in.app(rest, os, q, h)}

def had.app(m: L.Old(), +fo: L.Parts(), +os: L.Parts(), q: Lk.Part, h: L.Had(m, os, q)) -> L.Had(m, List.append(&2, Lk.Part, fo, os), q):
  match m q:
    case Some{+ss} Lk.Part{+j, +i, _}:
      in.app(fo, os, Lk.Part{j, i, ss}, h)
    case None{} _:
      Unit{}

def fair.app(ws: L.Looks(), +p: Lk.Part, +ts: L.Parts(), +fo: L.Parts(), +os: L.Parts(), h: L.Fair(ws, ts, os)) -> L.Fair(ws, Con{p, ts}, List.append(&2, Lk.Part, fo, os)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{L.Look.at{+m, +q}, +rest}:
      (g, k) = h
      (i, w) = g
      ((Inr{i}, had.app(m, fo, os, q, w)), fair.app(rest, p, ts, fo, os, k))

# the parts of o that a step to l can find. fo, vo: the first one and the last one, if they
# count
def Olds(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, fo: L.Parts(), vo: L.Parts()) -> L.Parts():
  List.append(&2, Lk.Part, fo, Lk.Pages.parts(deep, Lk.Linked.pages(o), 0, Lk.Linked.layout(l), vo))

# the pages of l are those of o after the changes cs
def Changed(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes) -> Data:
  {Lk.Linked.pages(l) == Lk.Pages.change(deep, Lk.Linked.pages(o), cs, U32.to_nat(Lk.Linked.width(l)), 0, Lk.Linked.layout(l), deep) : Lk.Pages}

def OldFirst(+o: Lk.Linked, +l: Lk.Linked, +os: L.Parts()) -> Data:
  L.Had(Old.starts(o), os, Lk.Linked.first(l))

def OldOver(+o: Lk.Linked, +l: Lk.Linked, +vo: L.Parts()) -> Data:
  L.Had(Lk.Part.old(Lk.Linked.over(o), Lk.Linked.over(l)), vo, Lk.Linked.over(l))

# FACT: each look is at a part of l, and knows what it was
def fair(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +fo: L.Parts(), +vo: L.Parts(), +e: Changed(deep, o, l, cs), hf: OldFirst(o, l, Olds(deep, o, l, fo, vo)), hv: OldOver(o, l, vo)) -> L.Fair(Looks(deep, o, l, cs), W.All(deep, l), Olds(deep, o, l, fo, vo)):
  +t = Lk.Linked.pages(o)
  +y = Lk.Linked.layout(l)
  +q = Lk.Linked.over(l)
  +ws = {[L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}] : L.Looks()}
  +n = U32.to_nat(Lk.Linked.width(l))
  ((Inl{{==}}, hf), fair.app(L.tree(deep, t, Lk.Linked.pages(l), cs, 0, y, ws), Lk.Linked.first(l), Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, y, [q]), fo, Lk.Pages.parts(deep, t, 0, y, vo),
    (%Equal.sym(Lk.Pages, Lk.Linked.pages(l), Lk.Pages.change(deep, t, cs, n, 0, y, deep), e) : L.Fair(L.tree(deep, t, _, cs, 0, y, ws), Lk.Pages.parts(deep, _, 0, y, [q]), Lk.Pages.parts(deep, t, 0, y, vo));
     L.tree.fair(deep, t, cs, n, 0, y, deep, [q], vo, ws, ((Inl{{==}}, hv), Unit{})))))

def over.from(+m: L.Old(), +p: Lk.Part, +vo: L.Parts(), +q: Lk.Part, i: L.In([p], q)) -> L.From([L.Look.at{m, p}], vo, q):
  match i:
    case Inl{e}:
      Inl{Inl{e}}
    case Inr{z}:
      K.ff(L.From([L.Look.at{m, p}], vo, q), z)

def later(+m: L.Old(), +p: Lk.Part, -ws: L.Looks(), +fo: L.Parts(), +os: L.Parts(), +q: Lk.Part, h: L.From(ws, os, q)) -> L.From(Con{L.Look.at{m, p}, ws}, List.append(&2, Lk.Part, fo, os), q):
  match h:
    case Inl{s}:
      Inl{Inr{s}}
    case Inr{i}:
      Inr{in.app(fo, os, q, i)}

# FACT: each part of l has a look, or it is an old one
def from(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +fo: L.Parts(), +vo: L.Parts(), +e: Changed(deep, o, l, cs), +q: Lk.Part, m: L.In(W.All(deep, l), q)) -> L.From(Looks(deep, o, l, cs), Olds(deep, o, l, fo, vo), q):
  match m:
    case Inl{f}:
      Inl{Inl{f}}
    case Inr{i}:
      +t = Lk.Linked.pages(o)
      +y = Lk.Linked.layout(l)
      +v = Lk.Linked.over(l)
      +ws = {[L.Look.at{Lk.Part.old(Lk.Linked.over(o), v), v}] : L.Looks()}
      +n = U32.to_nat(Lk.Linked.width(l))
      later(Old.starts(o), Lk.Linked.first(l), L.tree(deep, t, Lk.Linked.pages(l), cs, 0, y, ws), fo, Lk.Pages.parts(deep, t, 0, y, vo), q,
        (%Equal.sym(Lk.Pages, Lk.Linked.pages(l), Lk.Pages.change(deep, t, cs, n, 0, y, deep), e) : L.From(L.tree(deep, t, _, cs, 0, y, ws), Lk.Pages.parts(deep, t, 0, y, vo), q);
         L.tree.from(deep, t, cs, n, 0, y, deep, [v], vo, ws, q, k => over.from(Lk.Part.old(Lk.Linked.over(o), v), v, vo, q, k), (%e : L.In(Lk.Pages.parts(deep, _, 0, y, [v]), q); i))))

# From nothing
# ------------

def none.first(+l: Lk.Linked, +os: L.Parts()) -> OldFirst(Lk.Linked.empty(), l, os):
  Unit{}

def none.over(+l: Lk.Linked, +vo: L.Parts()) -> OldOver(Lk.Linked.empty(), l, vo):
  Unit{}

# no old part counts
def none.olds(+deep: Nat, +l: Lk.Linked) -> {Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}) == Nil{} : L.Parts()}:
  P.none.parts(deep, 0, Lk.Linked.layout(l), Nil{})
