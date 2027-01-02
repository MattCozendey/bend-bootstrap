# The host: what a step sends
# ===========================
#
# The patches of a step are the heads, the start, the looks at the parts, and the functions
# of some homes (patches.is). Each part of the new program has a look, or it is one of the
# old parts that the step can find (fair, from). A step from nothing finds none (none.olds).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_fns.bend as Fn
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# The patches
# -----------

# the numbers of the runtime of the program o, which was there; None{} when it has none
def Old.starts(o: Lk.Linked) -> Maybe<&2, L.Slots()>:
  Lk.Slots.some(Te.slots.runtime(o))

def Old.sum(+o: Lk.Linked) -> Lk.Sum:
  Lk.Linked.sum(Te.slots.runtime(o), o)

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

def had.old(p: Lk.Part, q: Lk.Part, +os: L.Parts()) -> L.Had(Lk.Part.old(p, q), Con{p, os}, q):
  match p q:
    case Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      By.bool.of(Bool.and(Bool.not(U32.is_zero(i)), Te.and.of2(j, k, i, x)), b => L.Had(Lk.Part.old.if(b, ss), Con{Lk.Part{j, i, ss}, os}, Lk.Part{k, x, ts}), e => (+f = {K.and.r(Bool.not(U32.is_zero(i)), Te.and.of2(j, k, i, x), e) : K.Yes(Te.and.of2(j, k, i, x))}; %Q.eq.of(j, k, K.and.l(U32.is_eq(j, k), U32.is_eq(i, x), f)) : L.In(Con{Lk.Part{j, i, ss}, os}, Lk.Part{_, x, ss}); %Q.eq.of(i, x, K.and.r(U32.is_eq(j, k), U32.is_eq(i, x), f)) : L.In(Con{Lk.Part{j, i, ss}, os}, Lk.Part{j, _, ss}); Inl{{==}}), e => Unit{})

# before all other old parts come fo
def in.app(fo: L.Parts(), +os: L.Parts(), +q: Lk.Part, h: L.In(os, q)) -> L.In(List.append(&2, Lk.Part, fo, os), q):
  match fo:
    case Nil{}:
      h
    case Con{_, +rest}:
      Inr{in.app(rest, os, q, h)}

def fair.app(ws: L.Looks(), +p: Lk.Part, +ts: L.Parts(), +fo: L.Parts(), +os: L.Parts(), h: L.Fair(ws, ts, os)) -> L.Fair(ws, Con{p, ts}, List.append(&2, Lk.Part, fo, os)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{L.Look.at{+m, +q}, +rest}:
      (g, k) = h
      (i, w) = g
      ((Inr{i}, {\{Some: ss => \{Lk.Part: j => i2 => _ => h2 => in.app(fo, os, Lk.Part{j, i2, ss}, h2); \{}}; \{None: _ => h2 => Unit{}; \{}}} : @m2: L.Old() -> @q2: Lk.Part -> @h2: L.Had(m2, os, q2) -> L.Had(m2, List.append(&2, Lk.Part, fo, os), q2)}(m, q, w)), fair.app(rest, p, ts, fo, os, k))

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

# FACT: each part of l has a look, or it is an old one
def from(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +fo: L.Parts(), +vo: L.Parts(), +e: Changed(deep, o, l, cs), +q: Lk.Part, m: L.In(W.All(deep, l), q)) -> L.From(Looks(deep, o, l, cs), Olds(deep, o, l, fo, vo), q):
  match m:
    case Inl{_}:
      Inl{m}
    case Inr{i}:
      +t = Lk.Linked.pages(o)
      +y = Lk.Linked.layout(l)
      +t1 = Lk.Pages.parts(deep, t, 0, y, vo)
      +v = Lk.Linked.over(l)
      +t2: L.Look = L.Look.at{Lk.Part.old(Lk.Linked.over(o), v), v}
      +ws = {[t2] : L.Looks()}
      -t3 = L.tree(deep, t, Lk.Linked.pages(l), cs, 0, y, ws)
      +n = U32.to_nat(Lk.Linked.width(l))
      {\{Inl: s => Inl{Inr{s}}; \{Inr: i3 => Inr{in.app(fo, t1, q, i3)}; \{}}} : @h2: L.From(t3, t1, q) -> L.From(Con{L.Look.at{Old.starts(o), Lk.Linked.first(l)}, t3}, List.append(&2, Lk.Part, fo, t1), q)}((%Equal.sym(Lk.Pages, Lk.Linked.pages(l), Lk.Pages.change(deep, t, cs, n, 0, y, deep), e) : L.From(L.tree(deep, t, _, cs, 0, y, ws), t1, q); L.tree.from(deep, t, cs, n, 0, y, deep, [v], vo, ws, q, k => {\{Inl: w2825 => Inl{Inl{w2825}}; \{Inr: z => K.ff(L.From([t2], vo, q), z); \{}}} : @i2: L.In([v], q) -> L.From([t2], vo, q)}(k), (%e : L.In(Lk.Pages.parts(deep, _, 0, y, [v]), q); i))))
