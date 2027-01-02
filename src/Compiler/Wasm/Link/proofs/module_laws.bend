# Link: the module of a program
# =============================
#
# The two laws of the module (../numbers.bend): it is the functions of the program in the
# order of their numbers, and it is small when the program fits.

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as Li
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_reg.bend as G
import ./num_state.bend as St
import ./num_hash.bend as Hs
import ./num_cells.bend as C
import ./num_first.bend as Fi
import ./num_new.bend as Nw
import ./num_known.bend as Kn
import ./num_rows.bend as Rw
import ./num_bytes.bend as B
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_module.bend as M
import ./num_whole.bend as W
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/sums.bend as Su
import ../../Build/proofs/status_most.bend as Sstatus
import ./num_mem.bend as Num
import ./num_members.bend as Num2
import ./num_made.bend as Num3
import ./num_step.bend as Num4
import ../../../../Incremental/Engine/proofs/terms.bend as Te
import ./terms.bend as Te2

# The program of rt and ps is a variable l here, with the equality that says what it is:
# else the checker goes through its tree of pages when it compares two types

# The numbers for the names in the code
# -------------------------------------

# the code of the functions ss has the right numbers
def Right(ss: L.Ss(), rt: Ob.Obj, ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  C.Slots.All(ss, f => L.Rows(rt, ps, l, Te.rows.members(l), Te.rows.runtime(l), f))

def slots.right(ss: L.Ss(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, +new: K.Yes(Te2.are_new.Part(ps, rt)), +fits: K.Yes(Te2.fits.linked(rt, ps)), o: L.Owned(ss)) -> Right(ss, rt, ps, l):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = o
      (Unit{}, slots.right(rest, rt, ps, l, e, new, fits, b))
    case Con{Lk.Slot.fn{+f}, +rest}:
      (a, b) = o
      +t3 = Nb.Parts.edits(ps)
      +t2 = Nb.Parts.linked(rt, ps)
      ((%e : L.Rows(rt, ps, _, Lk.Homes.rows(Lk.Linked.members(_), _), Lk.Linked.rows(Lk.Linked.runtime(_), _), f); Rw.rows.of(rt, ps, t2, f, a, Kn.runtime.is(rt, ps), s => k => (-t1 = Nb.Parts.find(ps, Nt.Home.def{s, k}); (%{{==} : {Num.Its(Lk.Linked.members(t2), Nt.Home.def{s, k}) == Lk.Member.obj(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(t2))) : G.Obj()}} : {_ == t1 : G.Obj()}; %Equal.sym(Lk.Linked, t2, Num2.From(rt, ps, Lk.Pages.depth()), Num2.linked.from(rt, ps)) : {Num.Its(Lk.Linked.members(_), Nt.Home.def{s, k}) == t1 : G.Obj()}; Equal.trans(G.Obj(), Num.Its(Lk.Linked.members(Num2.From(rt, ps, Lk.Pages.depth())), Nt.Home.def{s, k}), G.Get(G.Reg.edits(t3, Nil{}), Nt.Home.def{s, k}), t1, Num2.step.obj(Lk.Linked.empty(), Lk.Pages.depth(), rt, t3, Nil{}, Nt.Home.def{s, k}, Hs.deep(), {==}, Unit{}, Nw.fair(ps, Nw.Rt(rt), {==}, new), Num3.empty.starts(rt, t3), Num4.empty.paged(Lk.Pages.depth()), {==}, Num2.fresh.of(rt, ps, fits), Num2.empty.obj(Nt.Home.def{s, k})), (%Equal.sym(G.Reg(), G.Reg.edits(t3, Nil{}), St.Homes.of(ps), Nw.homes.is(ps)) : {G.Get(_, Nt.Home.def{s, k}) == t1 : G.Obj()}; Nw.get(ps, rt, Nt.Home.def{s, k}, new))))))), slots.right(rest, rt, ps, l, e, new, fits, b))

def parts.right(qs: P.Ps(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, +new: K.Yes(Te2.are_new.Part(ps, rt)), +fits: K.Yes(Te2.fits.linked(rt, ps)), o: P.Owned(qs)) -> P.Each(qs, ss => Right(ss, rt, ps, l)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = o
      (slots.right(ss, rt, ps, l, e, new, fits, a), parts.right(rest, rt, ps, l, e, new, fits, b))

def bytes(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +e: {Nb.Parts.linked(rt, qs) == l : Lk.Linked}, +new: K.Yes(Te2.are_new.Part(qs, rt)), +fits: K.Yes(Te2.fits.linked(rt, qs)),
  +run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()}, +c: P.Chain(W.All(deep, l), 0n), oo: K.P2(P.Owned(W.All(deep, l)), K.P2(P.Owned(W.All(deep, l)), P.Owned(W.All(deep, l)))),
  +hs: {P.Core.sum(l) == P.Sizes(W.Ns(deep, l), P.Total(W.All(deep, l)), 0n) : Lk.Sum}, +hn: {Lk.Linked.size(l) == P.Total(W.All(deep, l)) : Nat}, +hk: {Lk.Linked.funcs(l) == P.Fill(W.All(deep, l)) : Nat},
  +hz: {M.Names(Lk.Linked.total(l)) == Sd.Name.len(Nb.Slots.named(W.Ns(deep, l), l)) : Nat}) -> {Lk.Linked.bytes(l) == Nb.Slots.module(Nb.Linked.slots(l), rt, qs, l) : List<&2, Word(8n)>}:
  (o1, o4) = oo
  (o2, _) = o4
  +t3 = Lk.Linked.total(l)
  +t2 = Lk.Linked.naming(l)
  -t1 = Lk.Module.of(t3, Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), Lk.Linked.parts(l), t2, Te.rows.members(l), Te.rows.runtime(l))
  +ps = W.All(deep, l)
  +ns = W.Ns(deep, l)
  +ts = Te.rows.members(l)
  +t0 = Te.rows.runtime(l)
  +x = Nb.Slots.named(ns, l)
  -t4 = Md.Names.section(By.Uleb.nat(P.Fill(ps), x))
  +a = Lk.Linked.alloc(l)
  +m = Lk.Module.of(t3, Lk.Linked.size(l), a, Lk.Linked.funcs(l), ps, t2, ts, t0)
  +b = Nat.sub(Lk.Obj.count(rt), 4n)
  %{{==} : {t1 == Lk.Linked.bytes(l) : B.Bs()}} : {_ == Nb.Slots.module(Nb.Linked.slots(l), rt, qs, l) : List<&2, Word(8n)>}
  %{{==} : {Nb.Parts.slots(Lk.Linked.parts(l)) == Nb.Linked.slots(l) : L.Ns()}} : {t1 == Nb.Slots.module(_, rt, qs, l) : List<&2, Word(8n)>}
  %Equal.sym(P.Ps(), Lk.Linked.parts(l), ps, pa) : {Lk.Module.of(t3, Lk.Linked.size(l), a, Lk.Linked.funcs(l), _, t2, ts, t0) == Nb.Slots.module(Nb.Parts.slots(_), rt, qs, l) : List<&2, Word(8n)>}
  %{{==} : {W.Ns(deep, l) == Nb.Parts.slots(W.All(deep, l)) : L.Ns()}} : {m == Nb.Slots.module(_, rt, qs, l) : List<&2, Word(8n)>}
  %K.heads.eq(Word(8n), Te2.bytes.top(ns, rt, qs, l), Nb.Slots.module(ns, rt, qs, l), {==}) : {m == _ : List<&2, Word(8n)>}
  %Equal.sym(Nat, List.length(&2, Nb.Slot, ns), P.Total(ps), P.len(ps)) : {m == Md.Module.bytes(Te2.to_nat.of2(ns), _, Nb.Slots.types(ns), b, 1n+b, Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(ns), x)))) : List<&2, Word(8n)>}
  %Equal.sym(Nat, Nb.Slots.count(ns), P.Fill(ps), P.count(ps)) : {m == Md.Module.bytes(Te2.to_nat.of2(ns), P.Total(ps), Nb.Slots.types(ns), b, 1n+b, Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(_, x)))) : List<&2, Word(8n)>}
  %run : {m == Md.Module.bytes(Te2.to_nat.of2(ns), P.Total(ps), Nb.Slots.types(ns), Nat.sub(Lk.Obj.count(_), 4n), 1n+Nat.sub(Lk.Obj.count(_), 4n), Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, t4)) : List<&2, Word(8n)>}
  %{{==} : {M.Slots(W.All(deep, l)) == W.Ns(deep, l) : L.Ns()}} : {m == Md.Module.bytes(U32.to_nat(Nb.Slots.top(_, 0)), P.Total(ps), Nb.Slots.types(_), a, 1n+a, Nb.Slots.size(_), Nb.Slots.code(_, rt, qs, l, t4)) : List<&2, Word(8n)>}
  M.of(t3, Lk.Linked.size(l), Lk.Linked.funcs(l), ps, a, t2, rt, qs, l, ts, t0, x, c, parts.right(ps, rt, qs, l, e, new, fits, o1), W.names.if(Lk.Linked.is_full(l), deep, l, c, o2), hs, hn, hk, hz)

def linked.parts(+l: Lk.Linked) -> {Lk.Linked.parts(l) == W.All(Lk.Pages.depth(), l) : P.Ps()}:
  {==}

def linked.tail(+l: Lk.Linked) -> {Lk.Linked.tail(l) == W.Tail(Lk.Pages.depth(), l) : P.Ps()}:
  {==}

# what the linker says of the program
def facts(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +new: K.Yes(Te2.are_new.Part(ps, rt)), +fits: K.Yes(Te2.fits.linked(rt, ps))) -> W.Facts(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  +t1 = Nb.Parts.linked(rt, ps)
  W.facts(Lk.Pages.depth(), St.Homes.of(ps), t1, G.edits.is(Nb.Parts.edits(ps), Nil{}, Unit{}), Hs.deep(), W.few(t1, fits), linked.tail(t1), Nw.paged(rt, ps, new, fits))

def module.of(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, new: K.Yes(Te2.are_new.Part(ps, rt)), fits: K.Yes(Te2.fits.linked(rt, ps)),
  run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()}, h: W.Facts(deep, g, l)) -> {Lk.Linked.bytes(l) == Nb.Slots.module(Nb.Linked.slots(l), rt, ps, l) : List<&2, Word(8n)>}:
  (c, h1) = h
  (o, h2) = h1
  (hs, h3) = h2
  (hn, h4) = h3
  (hk, hz) = h4
  bytes(deep, l, rt, ps, e, new, fits, run, pa, c, W.owned.more(W.All(deep, l), o), hs, hn, hk, hz)

def Nb.the_module_is_its_functions(rt, ps, new, fits):
  +n = new
  +f = fits
  module.of(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps), rt, ps, {==}, n, f, Kn.runtime.is(rt, ps), linked.parts(Nb.Parts.linked(rt, ps)), facts(rt, ps, n, f))

def total.rest(t: Lk.Total, h: K.Yes(Lk.Total.fits(t))) -> K.Yes(Bool.and(Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t))))), Nt.Nat.fits(Nat.add(32n, M.Names(t))))):
  match t:
    case Lk.Total{Lk.Sum{+size, _, _, _, +top, _, _}, +z}:
      K.and.r(U32.is_lt(top, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(32n, z))), h)

def small.of(+deep: Nat, +g: G.Reg(), +l: Lk.Linked, +fits: K.Yes(Lk.Linked.fits(l)), pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()}, h: W.Facts(deep, g, l)) ->
  K.Yes(N.fits(27n, List.length(&2, Nb.Slot, Nb.Linked.slots(l)))) &
    K.Yes(N.fits(32n, Nat.add(5n, Nb.Slots.size(Nb.Linked.slots(l))))) &
    K.Yes(N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(Nb.Linked.slots(l)), Nb.Slots.named(Nb.Linked.slots(l), l)))))) &
    K.Yes(U32.is_lt(Nb.Slots.top(Nb.Linked.slots(l), 0), 32768)):
  (_, h1) = h
  (_, h2) = h1
  (+hs, h3) = h2
  (hn, h4) = h3
  (_, hz) = h4
  +ps = W.All(deep, l)
  +ns = W.Ns(deep, l)
  +t1 = Su.U(Nb.Slots.count(ns))
  +t = Lk.Linked.total(l)
  +t3 = Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t)))))
  +ht = K.and.r(Nt.Nat.fits(Lk.Nat.twice(9n, Fi.Others(l))), Lk.Total.fits(Lk.Linked.total(l)), Fi.fits.rest(l, fits))
  +x = Nb.Slots.named(ns, l)
  %Equal.sym(P.Ps(), Lk.Linked.parts(l), ps, pa) : K.Yes(N.fits(27n, List.length(&2, Nb.Slot, Nb.Parts.slots(_)))) & K.Yes(N.fits(32n, Nat.add(5n, Nb.Slots.size(Nb.Parts.slots(_))))) & K.Yes(N.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(Nb.Parts.slots(_)), Nb.Slots.named(Nb.Parts.slots(_), l)))))) & K.Yes(U32.is_lt(Nb.Slots.top(Nb.Parts.slots(_), 0), 32768))
  ((%Equal.sym(Nat, List.length(&2, Nb.Slot, ns), P.Total(ps), P.len(ps)) : K.Yes(N.fits(27n, _)); %hn : K.Yes(N.fits(27n, _)); Fi.fits.size(l, fits)), (Li.fits(Nat.add(5n, Nb.Slots.size(ns)), (%hs : K.Yes(Nt.Nat.fits(Nat.add(5n, M.Size(_)))); K.and.l(t3, Nt.Nat.fits(Nat.add(32n, M.Names(t))), total.rest(t, ht)))), ((%Equal.sym(Nat, Sd.Name.len(By.Uleb.nat(Nb.Slots.count(ns), x)), Nat.add(Lk.Uleb.room(t1), Sd.Name.len(x)), B.uleb.size(t1, x)) : K.Yes(N.fits(32n, Nat.add(11n, _))); (+r = Lk.Uleb.room(t1); N.fits.le(32n, Nat.add(11n, Nat.add(r, Sd.Name.len(x))), Nat.add(32n, Sd.Name.len(x)), (%Equal.sym(Nat, Nat.add(r, Sd.Name.len(x)), Nat.add(Sd.Name.len(x), r), K.add.comm(r, Sd.Name.len(x))) : K.Yes(Nat.is_le(Nat.add(11n, _), Nat.add(32n, Sd.Name.len(x)))); %Equal.sym(Nat, Nat.add(21n, Sd.Name.len(x)), Nat.add(Sd.Name.len(x), 21n), K.add.comm(21n, Sd.Name.len(x))) : K.Yes(Nat.is_le(Nat.add(11n, Nat.add(Sd.Name.len(x), r)), Nat.add(11n, _))); K.le.mono(Sd.Name.len(x), r, 21n, K.le.trans(r, 5n, 21n, Sstatus.room.le(5n, t1), {==}))), Li.fits(Nat.add(32n, Sd.Name.len(x)), (%hz : K.Yes(Nt.Nat.fits(Nat.add(32n, _))); K.and.r(t3, Nt.Nat.fits(Nat.add(32n, M.Names(t))), total.rest(t, ht))))))), (%hs : K.Yes(U32.is_lt(M.Top(_), 32768)); {\{Lk.Total: \{Lk.Sum: size => _ => _ => _ => top => _ => _ => z => h22 => K.and.l(U32.is_lt(top, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(32n, z))), h22); \{}}; \{}} : @t2: Lk.Total -> @h22: K.Yes(Lk.Total.fits(t2)) -> K.Yes(U32.is_lt(M.Top(P.Core(Lk.Total.sum(t2))), 32768))}(t, ht)))))

def Nb.a_module_that_fits_is_small(rt, ps, new, fits):
  +f = fits
  small.of(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps), f, linked.parts(Nb.Parts.linked(rt, ps)), facts(rt, ps, new, f))
