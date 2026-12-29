# The engine: one module for twins
# ================================
#
# Twins (one_facts) with one runtime, one count of functions and one tree of pages have one
# module, or both are too large for one (one).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ./one_facts.bend as Fa
import ./one_bytes.bend as On

def names.size(full: Bool, s: Lk.Sum, +rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Hm.Homes<Lk.Member>, +ls1: Lb.Labels, +ms2: Hm.Homes<Lk.Member>, +ls2: Lb.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Sum.names(full, s, Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Sum.names(full, s, Lk.Linked{rt, ms2, ls2, n, t}) : Nat}:
  match full s:
    case True{} Lk.Sum{_, _, _, _, _, _, _}:
      {==}
    case False{} _:
      On.sizes.is(Lk.Linked.tail(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q)

# FACT: the sizes of all sections
def total.is(+rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Hm.Homes<Lk.Member>, +ls1: Lb.Labels, +ms2: Hm.Homes<Lk.Member>, +ls2: Lb.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.total(Lk.Linked{rt, ms2, ls2, n, t}) : Lk.Total}:
  +ss = Lk.Runtime.slots(rt)
  +s = Lk.Linked.defs(Lk.Linked{rt, ms1, ls1, n, t})
  %names.size(Lk.Sum.is_full(s), s, rt, n, t, ms1, ls1, ms2, ls2, q) : {Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Total{Lk.Sum.add(Lk.Slots.sum(ss, 0), s), Nat.add(Lk.Slots.short.size(ss, 0, ms2), _)} : Lk.Total}
  %On.size.is(ss, 0, Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q) : {Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Total{Lk.Sum.add(Lk.Slots.sum(ss, 0), s), Nat.add(_, Lk.Sum.names(Lk.Sum.is_full(s), s, Lk.Linked{rt, ms1, ls1, n, t}))} : Lk.Total}
  {==}

# FACT: whether they fit into a module
def fits.is(+rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Hm.Homes<Lk.Member>, +ls1: Lb.Labels, +ms2: Hm.Homes<Lk.Member>, +ls2: Lb.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Linked.fits(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.fits(Lk.Linked{rt, ms2, ls2, n, t}) : Bool}:
  %total.is(rt, n, t, ms1, ls1, ms2, ls2, q) : {Lk.Linked.fits(Lk.Linked{rt, ms1, ls1, n, t}) == Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, n)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(Lk.Linked{rt, ms1, ls1, n, t})))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Lb.Labels.others(Lk.Linked.labels(Lk.Linked{rt, ms2, ls2, n, t}))))), Lk.Total.fits(_))))) : Bool}
  %Fa.twins.others(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q) : {Lk.Linked.fits(Lk.Linked{rt, ms1, ls1, n, t}) == Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, n)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(Lk.Linked{rt, ms1, ls1, n, t})))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, _))), Lk.Total.fits(Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t})))))) : Bool}
  {==}

# Module.of, opened here alone: its heads have a long normal form
def of.open(+size: Nat, +tz: Nat, +es: Nat, +m0: U32, +top: U32, +c0: U32, +c1: Nat, +w: Nat, +z: Nat, +a: Nat, +k: Nat, +ps: List<&2, Lk.Part>, +names: Lk.Naming, +ts: Hm.Homes<Ob.Rows>, +t0: Ob.Rows) ->
  {List.append(&2, Word(8n), Lk.Head.start(top, z, tz), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(z, a, es), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Lk.Head.names(k, w), Lk.Parts.names(ps, names, Nil{})))))))) ==
    Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, c0, c1}, w}, z, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), List.append(&2, Word(8n), Lk.Head.start(top, z, tz), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(z, a, es), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Lk.Head.names(k, w), Lk.Parts.names(ps, names, Nil{})))))))), Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, c0, c1}, w}, z, a, k, ps, names, ts, t0), {==})

def of.is(x: Lk.Total, +z: Nat, +a: Nat, +k: Nat, +ps: List<&2, Lk.Part>, +full: Bool, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}) ->
  {Lk.Module.of(x, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(l)), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) == Lk.Module.of(x, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)) : On.Bs()}:
  match x:
    case Lk.Total{Lk.Sum{+size, +tz, +es, +m0, +top, +c0, +c1}, +w}:
      +ns = Lk.Parts.names(ps, Lk.Naming.if(full, Lk.Linked.members(l)), Nil{})
      +hn = Lk.Head.names(k, w)
      +lhs = List.append(&2, Word(8n), Lk.Head.start(top, z, tz), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(z, a, es), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), List.append(&2, Word(8n), hn, ns)))))))
      %of.open(size, tz, es, m0, top, c0, c1, w, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(l)), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) : {_ == Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, c0, c1}, w}, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)) : On.Bs()}
      %of.open(size, tz, es, m0, top, c0, c1, w, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)) : {lhs == _ : On.Bs()}
      %On.naming.is(full, ps, l, m, q) : {lhs == List.append(&2, Word(8n), Lk.Head.start(top, z, tz), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(z, a, es), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m), List.append(&2, Word(8n), hn, _))))))) : On.Bs()}
      %On.codes.is(ps, l, m, q, er, List.append(&2, Word(8n), hn, ns)) : {lhs == List.append(&2, Word(8n), Lk.Head.start(top, z, tz), Lk.Parts.types(ps, List.append(&2, Word(8n), Lk.Head.table(z, a, es), Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), _))))) : On.Bs()}
      {==}

# FACT: their bytes
def bytes.is(+rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Hm.Homes<Lk.Member>, +ls1: Lb.Labels, +ms2: Hm.Homes<Lk.Member>, +ls2: Lb.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Linked.bytes(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.bytes(Lk.Linked{rt, ms2, ls2, n, t}) : On.Bs()}:
  +ps = Lk.Linked.parts(Lk.Linked{rt, ms1, ls1, n, t})
  +full = Lk.Linked.is_full(Lk.Linked{rt, ms1, ls1, n, t})
  %total.is(rt, n, t, ms1, ls1, ms2, ls2, q) : {Lk.Linked.bytes(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Module.of(_, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.alloc(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.funcs(Lk.Linked{rt, ms1, ls1, n, t}), ps, Lk.Naming.if(full, ms2), Lk.Homes.rows(ms2, Lk.Linked{rt, ms2, ls2, n, t}), Lk.Linked.rows(rt, Lk.Linked{rt, ms2, ls2, n, t})) : On.Bs()}
  of.is(Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.alloc(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.funcs(Lk.Linked{rt, ms1, ls1, n, t}), ps, full, Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q, {==})

def module.if(b: Bool, -l: Lk.Linked, -m: Lk.Linked, e: {Lk.Linked.bytes(l) == Lk.Linked.bytes(m) : On.Bs()}) -> {Lk.Linked.module.if(b, l) == Lk.Linked.module.if(b, m) : Maybe<&2, On.Bs()>}:
  match b:
    case True{}:
      Equal.cong(On.Bs(), Maybe<&2, On.Bs()>, x => Some{x}, Lk.Linked.bytes(l), Lk.Linked.bytes(m), e)
    case False{}:
      {==}

def same.is(+rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Hm.Homes<Lk.Member>, +ls1: Lb.Labels, +ms2: Hm.Homes<Lk.Member>, +ls2: Lb.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module(Lk.Linked{rt, ms2, ls2, n, t}) : Maybe<&2, On.Bs()>}:
  %fits.is(rt, n, t, ms1, ls1, ms2, ls2, q) : {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module.if(_, Lk.Linked{rt, ms2, ls2, n, t}) : Maybe<&2, On.Bs()>}
  module.if(Lk.Linked.fits(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, bytes.is(rt, n, t, ms1, ls1, ms2, ls2, q))

# FACT: twins with the same runtime, count and pages have one module
def one(l: Lk.Linked, m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +en: {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}, +et: {Lk.Linked.pages(l) == Lk.Linked.pages(m) : Lk.Pages}) -> {Lk.Linked.module(l) == Lk.Linked.module(m) : Maybe<&2, On.Bs()>}:
  match l m:
    case Lk.Linked{+rt, +ms1, +ls1, +n, +t} Lk.Linked{+rt2, +ms2, +ls2, +n2, +t2}:
      +p = {(%Equal.sym(Ob.Obj, rt, rt2, er) : Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{_, ms2, ls2, n, t}); (%Equal.sym(Nat, n, n2, en) : Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt2, ms2, ls2, _, t}); (%Equal.sym(Lk.Pages, t, t2, et) : Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt2, ms2, ls2, n2, _}); q))) : Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})}
      %er : {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module(Lk.Linked{_, ms2, ls2, n2, t2}) : Maybe<&2, On.Bs()>}
      %en : {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module(Lk.Linked{rt, ms2, ls2, _, t2}) : Maybe<&2, On.Bs()>}
      %et : {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module(Lk.Linked{rt, ms2, ls2, n, _}) : Maybe<&2, On.Bs()>}
      same.is(rt, n, t, ms1, ls1, ms2, ls2, p)
