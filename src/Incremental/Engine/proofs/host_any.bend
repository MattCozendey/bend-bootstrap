# The host: one step
# ==================
#
# After a step from o to l the host has each part, each free number and each function of l,
# when it had what the step can keep of o (part, free, fn). k says that it had it.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../spec.bend as Sp
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_join.bend as J
import ./host_step.bend as St
import ./host_sends.bend as Se

# the old parts that the step can find
def Old(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +fo: L.Parts(), +vo: L.Parts()) -> Data:
  K.P2(St.OldFirst(o, l, St.Olds(deep, o, l, fo, vo)), St.OldOver(o, l, vo))

def fair(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), h: Old(deep, o, l, fo, vo)) -> L.Fair(St.Looks(deep, o, l, cs), W.All(deep, l), St.Olds(deep, o, l, fo, vo)):
  (a, b) = h
  St.fair(deep, o, l, cs, fo, vo, e, a, b)

# Parts
# -----

def part.res(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +os: L.Parts(), +q: Lk.Part, +u: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)), k: S.Was(os, q) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)), h: S.Res(St.Low(deep, o, l, cs, hs), os, q)) ->
  J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)):
  match h:
    case Inl{s}:
      Se.part.sent(deep, o, l, cs, hs, ps, q, u, s)
    case Inr{w}:
      k(w)

# FACT
def part(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +h: Old(deep, o, l, fo, vo), +q: Lk.Part, +i: L.In(W.All(deep, l), q), u: S.Uniq(W.All(deep, l), q),
  k: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)) -> S.Was(St.Olds(deep, o, l, fo, vo), q) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l))) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)):
  +os = St.Olds(deep, o, l, fo, vo)
  +f = fair(deep, o, l, cs, fo, vo, e, h)
  +y = {Se.low.only(deep, o, l, cs, hs, os, q, f, u) : A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l))}
  part.res(deep, o, l, cs, hs, ps, os, q, y, k(y), S.from.res(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), W.All(deep, l), os, q, f, St.from(deep, o, l, cs, fo, vo, e, q, i)))

# Free numbers
# ------------

def Filled(+ps: A.Pieces(), +x: U32) -> Data:
  {Sp.Host.at(ps, 70, x) == S.Filler() : A.Bs()}

def free.res(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +os: L.Parts(), +x: U32, g: A.Gives(St.Low(deep, o, l, cs, hs), x, S.Filler()), k: S.WasFree(os, x) -> Filled(ps, x), h: S.Fill(St.Low(deep, o, l, cs, hs), os, x)) -> Filled(Se.After(deep, o, l, cs, hs, ps), x):
  match h:
    case Inl{s}:
      Se.fn.sent(deep, o, l, cs, hs, ps, x, S.Filler(), g, s)
    case Inr{w}:
      Se.fn.kept(deep, o, l, cs, hs, ps, x, S.Filler(), g, k(w))

# FACT
def free(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +h: Old(deep, o, l, fo, vo), +x: U32, z: M.FreeIn(W.All(deep, l), x), g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, x, S.Filler()),
  k: S.WasFree(St.Olds(deep, o, l, fo, vo), x) -> Filled(ps, x)) -> Filled(Se.After(deep, o, l, cs, hs, ps), x):
  match z:
    case Tuple{+q, Tuple{+i, +f}}:
      +os = St.Olds(deep, o, l, fo, vo)
      free.res(deep, o, l, cs, hs, ps, os, x, Se.low.fills(deep, o, l, cs, hs, x, g), k,
        S.from.fill(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), W.All(deep, l), os, q, x, f, St.from(deep, o, l, cs, fo, vo, e, q, i), fair(deep, o, l, cs, fo, vo, e, h)))

# Functions
# ---------

# the function u of h, which is b in l, was in o
def Stays(+l: Lk.Linked, +o: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Fn.Same(Fn.Code.bodies(Lk.Home.code(h, o)), u, Fn.Num(l, h, u), Fn.Num(o, h, u), b, Fn.Code.rows(Lk.Home.code(h, l)), Fn.Code.rows(Lk.Home.code(h, o)))

def There(+ps: A.Pieces(), +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Sp.Host.at(ps, 70, Fn.Num(l, h, u)) == Fn.Bytes(l, h, b) : A.Bs()}

def fn.goes(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, g: A.Gives(St.Low(deep, o, l, cs, hs), Fn.Num(l, h, u), Fn.Bytes(l, h, b)), k: Stays(l, o, h, u, b) -> There(ps, l, h, u, b), s: Fn.Goes(St.Fns(o, l, hs), o, l, h, u, b)) -> There(Se.After(deep, o, l, cs, hs, ps), l, h, u, b):
  match s:
    case Inl{e}:
      Se.fn.sent(deep, o, l, cs, hs, ps, Fn.Num(l, h, u), Fn.Bytes(l, h, b), g, S.walk.makes(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), Fn.Num(l, h, u), e))
    case Inr{w}:
      Se.fn.kept(deep, o, l, cs, hs, ps, Fn.Num(l, h, u), Fn.Bytes(l, h, b), g, k(w))

def fn.either(+o: Lk.Linked, +l: Lk.Linked, +hs: Fn.Homes(), +h: Nt.Home, +u: Nat, +b: Ob.Body, i: Fn.Is(l, h, u, b), d: Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), Stays(l, o, h, u, b)>) -> Fn.Goes(St.Fns(o, l, hs), o, l, h, u, b):
  match d:
    case Inl{m}:
      Fn.homes.sent(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, h, u, b, i, m)
    case Inr{w}:
      Inr{w}

# FACT: h goes out, or its function stays
def fn(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fo: L.Parts(), +vo: L.Parts(), +e: St.Changed(deep, o, l, cs), +old: Old(deep, o, l, fo, vo), +h: Nt.Home, +u: Nat, +b: Ob.Body, i: Fn.Is(l, h, u, b), z: S.NotFree(W.All(deep, l), Fn.Num(l, h, u)),
  g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, Fn.Num(l, h, u), Fn.Bytes(l, h, b)), k: Stays(l, o, h, u, b) -> There(ps, l, h, u, b), d: Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), Stays(l, o, h, u, b)>) -> There(Se.After(deep, o, l, cs, hs, ps), l, h, u, b):
  +y = {Se.low.gives(deep, o, l, cs, hs, St.Olds(deep, o, l, fo, vo), Fn.Num(l, h, u), Fn.Bytes(l, h, b), fair(deep, o, l, cs, fo, vo, e, old), z, g) : A.Gives(St.Low(deep, o, l, cs, hs), Fn.Num(l, h, u), Fn.Bytes(l, h, b))}
  fn.goes(deep, o, l, cs, hs, ps, h, u, b, y, k, fn.either(o, l, hs, h, u, b, i, d))

# Homes in a list
# ---------------

def mem.if(b: Bool, +i: Nt.Home, +rest: Fn.Homes(), +h: Nt.Home, eb: {En.Home.is_eq(i, h) == b : Bool}, ih: Either<&2, &2, Fn.Mem(rest, h), {En.Homes.are_in(rest, h) == False{} : Bool}>) -> Either<&2, &2, Fn.Mem(Con{i, rest}, h), {Bool.or(b, En.Homes.are_in(rest, h)) == False{} : Bool}>:
  match b ih:
    case True{} _:
      Inl{Inl{O.home.eq(i, h, E.is.eq(Lk.Home.cmp(i, h), eb))}}
    case False{} Inl{m}:
      Inl{Inr{m}}
    case False{} Inr{n}:
      Inr{n}

# FACT: h is one of hs, or the engine says that it is not
def mem(hs: Fn.Homes(), +h: Nt.Home) -> Either<&2, &2, Fn.Mem(hs, h), {En.Homes.are_in(hs, h) == False{} : Bool}>:
  match hs:
    case Nil{}:
      Inr{{==}}
    case Con{+i, +rest}:
      %Po.homes.or(i, rest, h) : Either<&2, &2, Fn.Mem(Con{i, rest}, h), {_ == False{} : Bool}>
      mem.if(En.Home.is_eq(i, h), i, rest, h, {==}, mem(rest, h))
