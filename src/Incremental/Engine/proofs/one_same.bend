# The engine: one module for twins
# ================================
#
# Twins (one_facts) with one runtime, one count of functions and one tree of pages have one
# module, or both are too large for one (one).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ./one_facts.bend as Fa
import ./one_bytes.bend as On
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# FACT: the sizes of all sections
def total.is(+rt: Ob.Obj, +n: Nat, +t: Lk.Pages, +ms1: Lk.Homes<Lk.Member>, +ls1: Lk.Labels, +ms2: Lk.Homes<Lk.Member>, +ls2: Lk.Labels, +q: Fa.Twins(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t})) -> {Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.total(Lk.Linked{rt, ms2, ls2, n, t}) : Lk.Total}:
  -t1 = Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t})
  +ss = Lk.Runtime.slots(rt)
  +s = Lk.Linked.defs(Lk.Linked{rt, ms1, ls1, n, t})
  %{\{True: \{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{False: _ => On.sizes.is(Lk.Linked.tail(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q); \{}}} : @full2: Bool -> @s2: Lk.Sum -> {Lk.Sum.names(full2, s2, Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Sum.names(full2, s2, Lk.Linked{rt, ms2, ls2, n, t}) : Nat}}(Lk.Sum.is_full(s), s) : {t1 == Lk.Total{Lk.Sum.add(Lk.Slots.sum(ss, 0), s), Nat.add(Lk.Slots.short.size(ss, 0, ms2), _)} : Lk.Total}
  %On.size.is(ss, 0, Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, q) : {t1 == Lk.Total{Lk.Sum.add(Lk.Slots.sum(ss, 0), s), Nat.add(_, Lk.Sum.names(Lk.Sum.is_full(s), s, Lk.Linked{rt, ms1, ls1, n, t}))} : Lk.Total}
  {==}

# Module.of, opened here alone: its heads have a long normal form
def of.open(+size: Nat, +tz: Nat, +es: Nat, +m0: U32, +top: U32, +c0: U32, +c1: Nat, +w: Nat, +z: Nat, +a: Nat, +k: Nat, +ps: List<&2, Lk.Part>, +names: Lk.Naming, +ts: Lk.Homes<Ob.Rows>, +t0: Ob.Rows) ->
  {Te.append.types(top, z, tz, ps, a, es, size, ts, t0, k, w, names) ==
    Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, c0, c1}, w}, z, a, k, ps, names, ts, t0) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Te.append.types(top, z, tz, ps, a, es, size, ts, t0, k, w, names), Lk.Module.of(Lk.Total{Lk.Sum{size, tz, es, m0, top, c0, c1}, w}, z, a, k, ps, names, ts, t0), {==})

def of.is(x: Lk.Total, +z: Nat, +a: Nat, +k: Nat, +ps: List<&2, Lk.Part>, +full: Bool, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}) ->
  {Lk.Module.of(x, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(l)), Te.rows.members(l), Te.rows.runtime(l)) == Lk.Module.of(x, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Te.rows.members(m), Te.rows.runtime(m)) : On.Bs()}:
  match x:
    case Lk.Total{Lk.Sum{+size, +tz, +es, +m0, +top, +c0, +c1}, +w}:
      +t2 = Lk.Head.table(z, a, es)
      +t1 = Lk.Head.start(top, z, tz)
      +ns = Lk.Parts.names(ps, Lk.Naming.if(full, Lk.Linked.members(l)), Nil{})
      +hn = Lk.Head.names(k, w)
      +lhs = List.append(&2, Word(8n), t1, Lk.Parts.types(ps, List.append(&2, Word(8n), t2, Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, Te.rows.members(l), Te.rows.runtime(l), List.append(&2, Word(8n), hn, ns)))))))
      %of.open(size, tz, es, m0, top, c0, c1, w, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(l)), Te.rows.members(l), Te.rows.runtime(l)) : {_ == Lk.Module.of(x, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Te.rows.members(m), Te.rows.runtime(m)) : On.Bs()}
      %of.open(size, tz, es, m0, top, c0, c1, w, z, a, k, ps, Lk.Naming.if(full, Lk.Linked.members(m)), Te.rows.members(m), Te.rows.runtime(m)) : {lhs == _ : On.Bs()}
      %On.naming.is(full, ps, l, m, q) : {lhs == List.append(&2, Word(8n), t1, Lk.Parts.types(ps, List.append(&2, Word(8n), t2, Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), Lk.Parts.code(ps, Te.rows.members(m), Te.rows.runtime(m), List.append(&2, Word(8n), hn, _))))))) : On.Bs()}
      %On.codes.is(ps, l, m, q, er, List.append(&2, Word(8n), hn, ns)) : {lhs == List.append(&2, Word(8n), t1, Lk.Parts.types(ps, List.append(&2, Word(8n), t2, Lk.Parts.entries(ps, List.append(&2, Word(8n), Lk.Head.code(z, size), _))))) : On.Bs()}
      {==}

# FACT: twins with the same runtime, count and pages have one module
def one(l: Lk.Linked, m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +en: {Lk.Linked.count(l) == Lk.Linked.count(m) : Nat}, +et: {Lk.Linked.pages(l) == Lk.Linked.pages(m) : Lk.Pages}) -> {Lk.Linked.module(l) == Lk.Linked.module(m) : Maybe<&2, On.Bs()>}:
  match l m:
    case Lk.Linked{+rt, +ms1, +ls1, +n, +t} Lk.Linked{+rt2, +ms2, +ls2, +n2, +t2}:
      -t6 = Lk.Linked.bytes(Lk.Linked{rt, ms1, ls1, n, t})
      +t5 = Lk.Linked.total(Lk.Linked{rt, ms1, ls1, n, t})
      -t4 = Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t})))
      -t3 = Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(Lk.Linked{rt, ms1, ls1, n, t}))))
      +t1 = Lk.Linked.fits(Lk.Linked{rt, ms1, ls1, n, t})
      +p = {(%Equal.sym(Ob.Obj, rt, rt2, er) : Fa.Twins(l, Lk.Linked{_, ms2, ls2, n, t}); (%Equal.sym(Nat, n, n2, en) : Fa.Twins(l, Lk.Linked{rt2, ms2, ls2, _, t}); (%Equal.sym(Lk.Pages, t, t2, et) : Fa.Twins(l, Lk.Linked{rt2, ms2, ls2, n2, _}); q))) : Fa.Twins(l, Lk.Linked{rt, ms2, ls2, n, t})}
      +t7 = total.is(rt, n, t, ms1, ls1, ms2, ls2, p)
      %er : {Lk.Linked.module(l) == Lk.Linked.module(Lk.Linked{_, ms2, ls2, n2, t2}) : Maybe<&2, On.Bs()>}
      %en : {Lk.Linked.module(l) == Lk.Linked.module(Lk.Linked{rt, ms2, ls2, _, t2}) : Maybe<&2, On.Bs()>}
      %et : {Lk.Linked.module(l) == Lk.Linked.module(Lk.Linked{rt, ms2, ls2, n, _}) : Maybe<&2, On.Bs()>}
      %{(%t7 : {t1 == Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, n)), Bool.and(t4, Bool.and(t3, Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Linked.labels(Lk.Linked{rt, ms2, ls2, n, t}))))), Lk.Total.fits(_))))) : Bool}; %Fa.twins.others(Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, p) : {t1 == Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, n)), Bool.and(t4, Bool.and(t3, Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, _))), Lk.Total.fits(t5))))) : Bool}; {==}) : {t1 == Lk.Linked.fits(Lk.Linked{rt, ms2, ls2, n, t}) : Bool}} : {Lk.Linked.module(Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module.if(_, Lk.Linked{rt, ms2, ls2, n, t}) : Maybe<&2, On.Bs()>}
      By.bool(t1, b => {Lk.Linked.module.if(b, Lk.Linked{rt, ms1, ls1, n, t}) == Lk.Linked.module.if(b, Lk.Linked{rt, ms2, ls2, n, t}) : Maybe<&2, On.Bs()>}, Equal.cong(On.Bs(), Maybe<&2, On.Bs()>, x => Some{x}, t6, Lk.Linked.bytes(Lk.Linked{rt, ms2, ls2, n, t}), (+ps = Lk.Linked.parts(Lk.Linked{rt, ms1, ls1, n, t}); +full = Lk.Linked.is_full(Lk.Linked{rt, ms1, ls1, n, t}); %t7 : {t6 == Lk.Module.of(_, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.alloc(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.funcs(Lk.Linked{rt, ms1, ls1, n, t}), ps, Lk.Naming.if(full, ms2), Lk.Homes.rows(ms2, Lk.Linked{rt, ms2, ls2, n, t}), Lk.Linked.rows(rt, Lk.Linked{rt, ms2, ls2, n, t})) : On.Bs()}; of.is(t5, Lk.Linked.size(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.alloc(Lk.Linked{rt, ms1, ls1, n, t}), Lk.Linked.funcs(Lk.Linked{rt, ms1, ls1, n, t}), ps, full, Lk.Linked{rt, ms1, ls1, n, t}, Lk.Linked{rt, ms2, ls2, n, t}, p, {==}))), {==})
