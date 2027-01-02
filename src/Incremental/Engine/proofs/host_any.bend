# The host: one step
# ==================
#
# After a step from o to l the host has each part, each free number and each function of l,
# when it had what the step can keep of o (part, free, fn). k says that it had it.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_join.bend as J
import ./host_step.bend as St
import ./host_sends.bend as Se
import ../../../Shared/proofs/word.bend as W1

# the old parts that the step can find
def Old(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +fo: L.Parts(), +vo: L.Parts()) -> Data:
  K.P2(St.OldFirst(o, l, St.Olds(deep, o, l, fo, vo)), St.OldOver(o, l, vo))

def fair(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), h: Old(deep, o, l, fo, vo)) -> L.Fair(St.Looks(deep, o, l, cs), W.All(deep, l), St.Olds(deep, o, l, fo, vo)):
  (a, b) = h
  +t = Lk.Linked.pages(o)
  +y = Lk.Linked.layout(l)
  +q = Lk.Linked.over(l)
  +ws = {[L.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}] : L.Looks()}
  +n = U32.to_nat(Lk.Linked.width(l))
  ((Inl{{==}}, a), St.fair.app(L.tree(deep, t, Lk.Linked.pages(l), cs, 0, y, ws), Lk.Linked.first(l), Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, y, [q]), fo, Lk.Pages.parts(deep, t, 0, y, vo), (%Equal.sym(Lk.Pages, Lk.Linked.pages(l), Lk.Pages.change(deep, t, cs, n, 0, y, deep), e) : L.Fair(L.tree(deep, t, _, cs, 0, y, ws), Lk.Pages.parts(deep, _, 0, y, [q]), Lk.Pages.parts(deep, t, 0, y, vo)); L.tree.fair(deep, t, cs, n, 0, y, deep, [q], vo, ws, ((Inl{{==}}, b), Unit{})))))

# FACT
def part(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +h: Old(deep, o, l, fo, vo), +q: Lk.Part, +i: L.In(W.All(deep, l), q), u: S.Uniq(W.All(deep, l), q),
  k: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)) -> S.Was(St.Olds(deep, o, l, fo, vo), q) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l))) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)):
  +os = St.Olds(deep, o, l, fo, vo)
  +f = fair(deep, o, l, cs, fo, vo, e, h)
  +y = {Se.low.only(deep, o, l, cs, hs, os, q, f, u) : A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l))}
  {\{Inl: s => Se.part.sent(deep, o, l, cs, hs, ps, q, y, s); \{Inr: w => k(y)(w); \{}}} : @h2: S.Res(St.Low(deep, o, l, cs, hs), os, q) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l))}(S.from.res(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), W.All(deep, l), os, q, f, St.from(deep, o, l, cs, fo, vo, e, q, i)))

# Free numbers
# ------------

def Filled(+ps: A.Pieces(), +x: U32) -> Data:
  {Sp.Host.at(ps, 70, x) == S.Filler() : A.Bs()}

# FACT
def free(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +h: Old(deep, o, l, fo, vo), +x: U32, z: M.FreeIn(W.All(deep, l), x), g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, x, S.Filler()),
  k: S.WasFree(St.Olds(deep, o, l, fo, vo), x) -> Filled(ps, x)) -> Filled(Se.After(deep, o, l, cs, hs, ps), x):
  match z:
    case Tuple{+q, Tuple{+i, +f}}:
      +os = St.Olds(deep, o, l, fo, vo)
      {\{Inl: s => Se.fn.sent(deep, o, l, cs, hs, ps, x, S.Filler(), Se.low.fills(deep, o, l, cs, hs, x, g), s); \{Inr: w => Se.fn.kept(deep, o, l, cs, hs, ps, x, S.Filler(), Se.low.fills(deep, o, l, cs, hs, x, g), k(w)); \{}}} : @h2: S.Fill(St.Low(deep, o, l, cs, hs), os, x) -> Filled(Se.After(deep, o, l, cs, hs, ps), x)}(S.from.fill(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), W.All(deep, l), os, q, x, f, St.from(deep, o, l, cs, fo, vo, e, q, i), fair(deep, o, l, cs, fo, vo, e, h)))

# Functions
# ---------

# the function u of h, which is b in l, was in o
def Stays(+l: Lk.Linked, +o: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Fn.Same(Fn.Code.bodies(Lk.Home.code(h, o)), u, Fn.Num(l, h, u), Fn.Num(o, h, u), b, Fn.Code.rows(Lk.Home.code(h, l)), Fn.Code.rows(Lk.Home.code(h, o)))

def There(+ps: A.Pieces(), +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Sp.Host.at(ps, 70, Fn.Num(l, h, u)) == Fn.Bytes(l, h, b) : A.Bs()}

# FACT: h goes out, or its function stays
def fn(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +old: Old(deep, o, l, fo, vo), +h: Nt.Home, +u: Nat, +b: Ob.Body, i: Fn.Is(l, h, u, b), z: S.NotFree(W.All(deep, l), Fn.Num(l, h, u)),
  g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, Fn.Num(l, h, u), Fn.Bytes(l, h, b)), k: Stays(l, o, h, u, b) -> There(ps, l, h, u, b), d: Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), Stays(l, o, h, u, b)>) -> There(Se.After(deep, o, l, cs, hs, ps), l, h, u, b):
  +t3 = St.Fns(o, l, hs)
  +t2 = Fn.Bytes(l, h, b)
  +t1 = Fn.Num(l, h, u)
  +y = {S.walk.gives(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), t3, W.All(deep, l), St.Olds(deep, o, l, fo, vo), t1, t2, fair(deep, o, l, cs, fo, vo, e, old), z, Fn.homes.gives(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, t1, t2, g, Unit{})) : A.Gives(St.Low(deep, o, l, cs, hs), t1, t2)}
  {\{Inl: e2 => Se.fn.sent(deep, o, l, cs, hs, ps, t1, t2, y, S.walk.makes(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), t3, t1, e2)); \{Inr: w => Se.fn.kept(deep, o, l, cs, hs, ps, t1, t2, y, k(w)); \{}}} : @s2: Fn.Goes(t3, o, l, h, u, b) -> There(Se.After(deep, o, l, cs, hs, ps), l, h, u, b)}({\{Inl: m => Fn.homes.sent(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, h, u, b, i, m); \{Inr: w2402 => Inr{w2402}; \{}}} : @d2: Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), Stays(l, o, h, u, b)> -> Fn.Goes(t3, o, l, h, u, b)}(d))

# FACT: h is one of hs, or the engine says that it is not
def mem(hs: Fn.Homes(), +h: Nt.Home) -> Either<&2, &2, Fn.Mem(hs, h), K.No(En.Homes.are_in(hs, h))>:
  match hs:
    case Nil{}:
      Inr{{==}}
    case Con{+i, +rest}:
      {\{True: eb2 => _ => Inl{Inl{O.eq.cmp(i, h, eb2)}}; \{False: eb2 => \{Inl: m => Inl{Inr{m}}; \{Inr: w2403 => Inr{w2403}; \{}}}; \{}}} : @b2: Bool -> @eb2: {En.Home.is_eq(i, h) == b2 : Bool} -> @ih2: Either<&2, &2, Fn.Mem(rest, h), K.No(En.Homes.are_in(rest, h))> -> Either<&2, &2, Fn.Mem(Con{i, rest}, h), K.No(Bool.or(b2, En.Homes.are_in(rest, h)))>}(En.Home.is_eq(i, h), {==}, mem(rest, h))
