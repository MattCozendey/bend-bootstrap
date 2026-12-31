# Link: the module of a program
# =============================
#
# The two laws of the module (../numbers.bend): it is the functions of the program in the
# order of their numbers, and it is small when the program fits.

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/registry.bend as G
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
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

# The program of rt and ps is a variable l here, with the equality that says what it is:
# else the checker goes through its tree of pages when it compares two types

# The numbers for the names in the code
# -------------------------------------

# the code of the functions ss has the right numbers
def Right(ss: L.Ss(), rt: Ob.Obj, ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  C.Slots.All(ss, f => L.Rows(rt, ps, l, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), f))

def slots.right(ss: L.Ss(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, o: L.Owned(ss)) -> Right(ss, rt, ps, l):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Lk.Slot.free{}, +rest}:
      (_, b) = o
      (Unit{}, slots.right(rest, rt, ps, l, e, new, fits, b))
    case Con{Lk.Slot.fn{+f}, +rest}:
      (a, b) = o
      ((%e : L.Rows(rt, ps, _, Lk.Homes.rows(Lk.Linked.members(_), _), Lk.Linked.rows(Lk.Linked.runtime(_), _), f); Rw.rows(rt, ps, f, new, fits, a)), slots.right(rest, rt, ps, l, e, new, fits, b))

def parts.right(qs: P.Ps(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, o: P.Owned(qs)) -> P.Each(qs, ss => Right(ss, rt, ps, l)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      (a, b) = o
      (slots.right(ss, rt, ps, l, e, new, fits, a), parts.right(rest, rt, ps, l, e, new, fits, b))

# The module
# ----------

# The names of the module's parts, one at a time: the Lean kernel compares two modules as they are
# written, or goes through all that they compute
def bytes.is(+l: Lk.Linked) -> {Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), Lk.Linked.parts(l), Lk.Linked.naming(l), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) == Lk.Linked.bytes(l) : B.Bs()}:
  {==}

def slots.is(+l: Lk.Linked) -> {Nb.Parts.slots(Lk.Linked.parts(l)) == Nb.Linked.slots(l) : L.Ns()}:
  {==}

def ns.is(+deep: Nat, +l: Lk.Linked) -> {W.Ns(deep, l) == Nb.Parts.slots(W.All(deep, l)) : L.Ns()}:
  {==}

def mod.ns(+deep: Nat, +l: Lk.Linked) -> {M.Slots(W.All(deep, l)) == W.Ns(deep, l) : L.Ns()}:
  {==}

def module.is(+ns: L.Ns(), +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked) ->
  {Md.Module.bytes(U32.to_nat(Nb.Slots.top(ns, 0)), List.length(&2, Nb.Slot, ns), Nb.Slots.types(ns), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(ns), Nb.Slots.named(ns, l))))) == Nb.Slots.module(ns, rt, qs, l) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Module.bytes(U32.to_nat(Nb.Slots.top(ns, 0)), List.length(&2, Nb.Slot, ns), Nb.Slots.types(ns), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(ns), Nb.Slots.named(ns, l))))), Nb.Slots.module(ns, rt, qs, l), {==})

def alloc.is(+l: Lk.Linked, +rt: Ob.Obj, run: {Lk.Linked.runtime(l) == rt : Ob.Obj}) -> {Lk.Linked.alloc(l) == Nat.sub(Lk.Obj.count(rt), 4n) : Nat}:
  Equal.cong(Ob.Obj, Nat, u => Nat.sub(Lk.Obj.count(u), 4n), Lk.Linked.runtime(l), rt, run)

def byte.list(-a: B.Bs(), -b: B.Bs(), h: {a == b : B.Bs()}) -> {a == b : List<&2, Word(8n)>}:
  h

def bytes(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +e: {Nb.Parts.linked(rt, qs) == l : Lk.Linked}, +new: {Nb.Parts.are_new(qs, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, qs)) == True{} : Bool},
  +run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()}, +c: P.Chain(W.All(deep, l), 0n), oo: K.P2(P.Owned(W.All(deep, l)), K.P2(P.Owned(W.All(deep, l)), P.Owned(W.All(deep, l)))),
  +hs: {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Sizes(W.Ns(deep, l), P.Total(W.All(deep, l)), 0n) : Lk.Sum}, +hn: {Lk.Linked.size(l) == P.Total(W.All(deep, l)) : Nat}, +hk: {Lk.Linked.funcs(l) == P.Fill(W.All(deep, l)) : Nat},
  +hz: {M.Names(Lk.Linked.total(l)) == B.Size(Nb.Slots.named(W.Ns(deep, l), l)) : Nat}) -> {Lk.Linked.bytes(l) == Nb.Slots.module(Nb.Linked.slots(l), rt, qs, l) : List<&2, Word(8n)>}:
  (o1, o4) = oo
  (o2, _) = o4
  +ps = W.All(deep, l)
  +ns = W.Ns(deep, l)
  +ts = Lk.Homes.rows(Lk.Linked.members(l), l)
  +t0 = Lk.Linked.rows(Lk.Linked.runtime(l), l)
  +x = Nb.Slots.named(ns, l)
  +a = Lk.Linked.alloc(l)
  +m = Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), a, Lk.Linked.funcs(l), ps, Lk.Linked.naming(l), ts, t0)
  +b = Nat.sub(Lk.Obj.count(rt), 4n)
  %bytes.is(l) : {_ == Nb.Slots.module(Nb.Linked.slots(l), rt, qs, l) : List<&2, Word(8n)>}
  %slots.is(l) : {Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l), Lk.Linked.parts(l), Lk.Linked.naming(l), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) == Nb.Slots.module(_, rt, qs, l) : List<&2, Word(8n)>}
  %Equal.sym(P.Ps(), Lk.Linked.parts(l), ps, pa) : {Lk.Module.of(Lk.Linked.total(l), Lk.Linked.size(l), a, Lk.Linked.funcs(l), _, Lk.Linked.naming(l), ts, t0) == Nb.Slots.module(Nb.Parts.slots(_), rt, qs, l) : List<&2, Word(8n)>}
  %ns.is(deep, l) : {m == Nb.Slots.module(_, rt, qs, l) : List<&2, Word(8n)>}
  %module.is(ns, rt, qs, l) : {m == _ : List<&2, Word(8n)>}
  %Equal.sym(Nat, List.length(&2, Nb.Slot, ns), P.Total(ps), P.len(ps)) : {m == Md.Module.bytes(U32.to_nat(Nb.Slots.top(ns, 0)), _, Nb.Slots.types(ns), b, 1n+b, Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(Nb.Slots.count(ns), x)))) : List<&2, Word(8n)>}
  %Equal.sym(Nat, Nb.Slots.count(ns), P.Fill(ps), P.count(ps)) : {m == Md.Module.bytes(U32.to_nat(Nb.Slots.top(ns, 0)), P.Total(ps), Nb.Slots.types(ns), b, 1n+b, Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(_, x)))) : List<&2, Word(8n)>}
  %alloc.is(l, rt, run) : {m == Md.Module.bytes(U32.to_nat(Nb.Slots.top(ns, 0)), P.Total(ps), Nb.Slots.types(ns), _, 1n+_, Nb.Slots.size(ns), Nb.Slots.code(ns, rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : List<&2, Word(8n)>}
  %mod.ns(deep, l) : {m == Md.Module.bytes(U32.to_nat(Nb.Slots.top(_, 0)), P.Total(ps), Nb.Slots.types(_), a, 1n+a, Nb.Slots.size(_), Nb.Slots.code(_, rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))) : List<&2, Word(8n)>}
  byte.list(m, Md.Module.bytes(U32.to_nat(Nb.Slots.top(M.Slots(ps), 0)), P.Total(ps), Nb.Slots.types(M.Slots(ps)), a, 1n+a, Nb.Slots.size(M.Slots(ps)), Nb.Slots.code(M.Slots(ps), rt, qs, l, Md.Names.section(By.Uleb.nat(P.Fill(ps), x)))),
    M.of(Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.funcs(l), ps, a, Lk.Linked.naming(l), rt, qs, l, ts, t0, x, c, parts.right(ps, rt, qs, l, e, new, fits, o1), W.names.if(Lk.Linked.is_full(l), deep, l, c, o2), hs, hn, hk, hz))

def linked.parts(+l: Lk.Linked) -> {Lk.Linked.parts(l) == W.All(Lk.Pages.depth(), l) : P.Ps()}:
  {==}

def linked.tail(+l: Lk.Linked) -> {Lk.Linked.tail(l) == W.Tail(Lk.Pages.depth(), l) : P.Ps()}:
  {==}

# what the linker says of the program
def facts(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> W.Facts(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  W.facts(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps), G.edits.is(Ob.Obj, Nb.Parts.edits(ps), Nil{}, Unit{}), Hs.deep(), W.few(Nb.Parts.linked(rt, ps), fits), linked.tail(Nb.Parts.linked(rt, ps)), Nw.paged(rt, ps, new, fits))

def module.of(+deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, e: {Nb.Parts.linked(rt, ps) == l : Lk.Linked}, new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool},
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

# Its sections are small
# ----------------------

def total.top(t: Lk.Total, h: {Lk.Total.fits(t) == True{} : Bool}) -> {U32.is_lt(M.Top(P.Core(Lk.Total.sum(t))), 32768) == True{} : Bool}:
  match t:
    case Lk.Total{Lk.Sum{+size, _, _, _, +top, _, _}, +z}:
      K.and.l(U32.is_lt(top, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(Nu.n32(), z))), h)

def total.rest(t: Lk.Total, h: {Lk.Total.fits(t) == True{} : Bool}) -> {Bool.and(Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t))))), Nt.Nat.fits(Nat.add(Nu.n32(), M.Names(t)))) == True{} : Bool}:
  match t:
    case Lk.Total{Lk.Sum{+size, _, _, _, +top, _, _}, +z}:
      K.and.r(U32.is_lt(top, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(Nu.n32(), z))), h)

def room.if(b: Bool, +n: Nat, +m: Nat, h: {Nat.is_le(m, n) == True{} : Bool}) -> {Nat.is_le(Lk.Room.if(b, u => m), 1n+n) == True{} : Bool}:
  match b:
    case True{}:
      K.le.of_zero(n)
    case False{}:
      h

def room.go(n: Nat, +x: U32) -> {Nat.is_le(Lk.Uleb.room.go(n, x), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      room.if(U32.is_lt(x, 128), p, Lk.Uleb.room.go(p, U32.shrn(x, 7n)), room.go(p, U32.shrn(x, 7n)))

# the head of the section, with the size of its list
def head.small(+k: U32, +z: Nat, h: {Nt.Nat.fits(Nat.add(Nu.n32(), z)) == True{} : Bool}) -> {N.fits(Nu.n32(), Nat.add(11n, Nat.add(Lk.Uleb.room(k), z))) == True{} : Bool}:
  +r = Lk.Uleb.room(k)
  N.fits.le(Nu.n32(), Nat.add(11n, Nat.add(r, z)), Nat.add(Nu.n32(), z),
    (%Equal.sym(Nat, Nat.add(r, z), Nat.add(z, r), K.add.comm(r, z)) : {Nat.is_le(Nat.add(11n, _), Nat.add(Nu.n32(), z)) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(Nu.n21(), z), Nat.add(z, Nu.n21()), K.add.comm(Nu.n21(), z)) : {Nat.is_le(Nat.add(11n, Nat.add(z, r)), Nat.add(11n, _)) == True{} : Bool};
     K.le.mono(z, r, Nu.n21(), K.le.trans(r, 5n, Nu.n21(), room.go(5n, k), {==}))),
    Li.fits(Nat.add(Nu.n32(), z), h))

def small(+deep: Nat, +l: Lk.Linked, +fits: {Lk.Linked.fits(l) == True{} : Bool}, +pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()},
  +hs: {P.Core(Lk.Total.sum(Lk.Linked.total(l))) == P.Sizes(W.Ns(deep, l), P.Total(W.All(deep, l)), 0n) : Lk.Sum}, +hn: {Lk.Linked.size(l) == P.Total(W.All(deep, l)) : Nat}, +hz: {M.Names(Lk.Linked.total(l)) == B.Size(Nb.Slots.named(W.Ns(deep, l), l)) : Nat}) ->
  {N.fits(Nu.n27(), List.length(&2, Nb.Slot, Nb.Linked.slots(l))) == True{} : Bool} &
    {N.fits(Nu.n32(), Nat.add(5n, Nb.Slots.size(Nb.Linked.slots(l)))) == True{} : Bool} &
    {N.fits(Nu.n32(), Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(Nb.Linked.slots(l)), Nb.Slots.named(Nb.Linked.slots(l), l))))) == True{} : Bool} &
    {U32.is_lt(Nb.Slots.top(Nb.Linked.slots(l), 0), 32768) == True{} : Bool}:
  +ps = W.All(deep, l)
  +ns = W.Ns(deep, l)
  +t = Lk.Linked.total(l)
  +ht = Fi.fits.sum(l, fits)
  +x = Nb.Slots.named(ns, l)
  %Equal.sym(P.Ps(), Lk.Linked.parts(l), ps, pa) :
    {N.fits(Nu.n27(), List.length(&2, Nb.Slot, Nb.Parts.slots(_))) == True{} : Bool} &
      {N.fits(Nu.n32(), Nat.add(5n, Nb.Slots.size(Nb.Parts.slots(_)))) == True{} : Bool} &
      {N.fits(Nu.n32(), Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(Nb.Parts.slots(_)), Nb.Slots.named(Nb.Parts.slots(_), l))))) == True{} : Bool} &
      {U32.is_lt(Nb.Slots.top(Nb.Parts.slots(_), 0), 32768) == True{} : Bool}
  ((%Equal.sym(Nat, List.length(&2, Nb.Slot, ns), P.Total(ps), P.len(ps)) : {N.fits(Nu.n27(), _) == True{} : Bool}; %hn : {N.fits(Nu.n27(), _) == True{} : Bool}; Fi.fits.size(l, fits)),
    (Li.fits(Nat.add(5n, Nb.Slots.size(ns)), (%Equal.cong(Lk.Sum, Nat, s => M.Size(s), P.Core(Lk.Total.sum(t)), P.Sizes(ns, P.Total(ps), 0n), hs) : {Nt.Nat.fits(Nat.add(5n, _)) == True{} : Bool};
        K.and.l(Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t))))), Nt.Nat.fits(Nat.add(Nu.n32(), M.Names(t))), total.rest(t, ht)))),
      ((%Equal.sym(Nat, B.Size(By.Uleb.nat(Nb.Slots.count(ns), x)), Nat.add(Lk.Uleb.room(L.U(Nb.Slots.count(ns))), B.Size(x)), B.uleb.size(L.U(Nb.Slots.count(ns)), x)) : {N.fits(Nu.n32(), Nat.add(11n, _)) == True{} : Bool};
        head.small(L.U(Nb.Slots.count(ns)), B.Size(x), (%hz : {Nt.Nat.fits(Nat.add(Nu.n32(), _)) == True{} : Bool}; K.and.r(Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t))))), Nt.Nat.fits(Nat.add(Nu.n32(), M.Names(t))), total.rest(t, ht))))),
       (%Equal.cong(Lk.Sum, U32, s => M.Top(s), P.Core(Lk.Total.sum(t)), P.Sizes(ns, P.Total(ps), 0n), hs) : {U32.is_lt(_, 32768) == True{} : Bool}; total.top(t, ht)))))

def small.of(+deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked, fits: {Lk.Linked.fits(l) == True{} : Bool}, pa: {Lk.Linked.parts(l) == W.All(deep, l) : P.Ps()}, h: W.Facts(deep, g, l)) ->
  {N.fits(Nu.n27(), List.length(&2, Nb.Slot, Nb.Linked.slots(l))) == True{} : Bool} &
    {N.fits(Nu.n32(), Nat.add(5n, Nb.Slots.size(Nb.Linked.slots(l)))) == True{} : Bool} &
    {N.fits(Nu.n32(), Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nb.Slots.count(Nb.Linked.slots(l)), Nb.Slots.named(Nb.Linked.slots(l), l))))) == True{} : Bool} &
    {U32.is_lt(Nb.Slots.top(Nb.Linked.slots(l), 0), 32768) == True{} : Bool}:
  (_, h1) = h
  (_, h2) = h1
  (hs, h3) = h2
  (hn, h4) = h3
  (_, hz) = h4
  small(deep, l, fits, pa, hs, hn, hz)

def Nb.a_module_that_fits_is_small(rt, ps, new, fits):
  +f = fits
  small.of(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps), f, linked.parts(Nb.Parts.linked(rt, ps)), facts(rt, ps, new, f))
