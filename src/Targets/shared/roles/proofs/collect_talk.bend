# roles: a collection keeps what the slots stand for
# ==================================================
#
# The lemmas of collect_pure.bend with the table of talk_held.bend: before it and after it the slots stand for the same ss.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd
import ./collect_role.bend as Cl
import ./collect_start.bend as Cs
import ./collect_table.bend as Ct
import ./collect_pure.bend as Cp

def Ws() -> Data:
  List<&2, Nt.Wd>

# The trees of the slots
# ----------------------

# a free slot has the word nil
def Seen.tree(s: Maybe<&2, Th.Seen>) -> Sp.Tree:
  match s:
    case None{}:
      Sp.Tree.leaf{Nt.Wd.nil{}}
    case Some{Th.Seen{_, v}}:
      Re.Tree.of(v)

def Trees(ss: Th.Seens()) -> Sp.Tree:
  match ss:
    case Nil{}:
      Sp.Tree.nil{}
    case Con{s, rest}:
      Sp.Tree.con{Seen.tree(s), Trees(rest)}

def seen.pure(s: Maybe<&2, Th.Seen>) -> Ak.Pure(Seen.tree(s)):
  match s:
    case None{}:
      {==}
    case Some{Th.Seen{_, +v}}:
      Rp.value(v, False{})

def pure(ss: Th.Seens()) -> Ak.Pure(Trees(ss)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      (seen.pure(s), pure(rest))

def count(ss: Th.Seens(), xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Th.Seens.held(ss, xs, m, new, old)) -> {Sp.Tree.count(Trees(ss)) == T.Len(xs) : Nat}:
  match ss xs h:
    case Nil{} Nil{} _:
      {==}
    case Con{_, +rest} Con{_, +more} Tuple{_, h}:
      Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(Trees(rest)), T.Len(more), count(rest, more, m, new, old, h))
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

# Before
# ------

def free.holds(+m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +w: Nt.Wd, e: {w == Nt.Wd.nil{} : Nt.Wd}) -> Ah.Holds(Sp.Tree.leaf{Nt.Wd.nil{}}, m, new, old, w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, e) : Ah.Holds(Sp.Tree.leaf{Nt.Wd.nil{}}, m, new, old, _)
  Inl{({==}, {==})}

# the values of the slots hold the trees
def held.list(ss: Th.Seens(), xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +s: Nat, +v: Nat, t: T.Has(xs, m, s, v), g: Th.Gaps(xs, m, v), h: Th.Seens.held(ss, xs, m, new, old)) -> Ah.Holds.list(Trees(ss), m, new, old, v):
  match ss xs t g h:
    case Nil{} Nil{} _ _ _:
      Unit{}
    case Con{None{}, +rest} Con{None{}, +more} Tuple{_, t} Tuple{e, g} Tuple{_, h}:
      (free.holds(m, new, old, Nt.Mem.get(m, v), e), held.list(rest, more, m, new, old, 1n+s, 1n+v, t, g, h))
    case Con{Some{Th.Seen{_, +u}}, +rest} Con{Some{T.Full{_, +w}}, +more} Tuple{Tuple{_, e}, t} g Tuple{Tuple{_, Tuple{_, p}}, h}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, v), w, e) : Ah.Holds(Re.Tree.of(u), m, new, old, _); p), held.list(rest, more, m, new, old, 1n+s, 1n+v, t, g, h))
    case Nil{} Con{_, _} _ _ e:
      match e:
    case Con{_, _} Nil{} _ _ e:
      match e:
    case Con{None{}, _} Con{Some{_}, _} _ _ Tuple{e, _}:
      match e:
    case Con{Some{_}, _} Con{None{}, _} _ _ Tuple{e, _}:
      match e:

# After
# -----

def free.back(+m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +w: Nt.Wd, h: Sp.Holds(Sp.Tree.leaf{Nt.Wd.nil{}}, m, new, old, w)) -> {w == Nt.Wd.nil{} : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, Nt.Wd.nil{}, w, e)

def back.free(+n: Ws(), +cs: Ch.Spots(), +v: Nat, +rest: Th.Seens(), +more: T.Slots(), e: {Nt.Mem.get(n, v) == Nt.Wd.nil{} : Nt.Wd}, h: Sp.And(Th.Gaps(Ch.Moved(more, n, 1n+v), n, 1n+v), Th.Seens.held(rest, Ch.Moved(more, n, 1n+v), n, Nil{}, cs))) ->
  Sp.And(Th.Gaps(Con{None{}, Ch.Moved(more, n, 1n+v)}, n, v), Th.Seens.held(Con{None{}, rest}, Con{None{}, Ch.Moved(more, n, 1n+v)}, n, Nil{}, cs)):
  (g, k) = h
  ((e, g), (Unit{}, k))

def back.full(+n: Ws(), +cs: Ch.Spots(), +v: Nat, +rest: Th.Seens(), +more: T.Slots(), +t: Nat, +u: Fl.Val, +k: Nat, e: {k == t : Nat}, good: {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, p: Ah.Holds(Re.Tree.of(u), n, Nil{}, cs, Nt.Mem.get(n, v)),
  h: Sp.And(Th.Gaps(Ch.Moved(more, n, 1n+v), n, 1n+v), Th.Seens.held(rest, Ch.Moved(more, n, 1n+v), n, Nil{}, cs))) ->
  Sp.And(Th.Gaps(Con{Some{T.Full{k, Nt.Mem.get(n, v)}}, Ch.Moved(more, n, 1n+v)}, n, v), Th.Seens.held(Con{Some{Th.Seen{t, u}}, rest}, Con{Some{T.Full{k, Nt.Mem.get(n, v)}}, Ch.Moved(more, n, 1n+v)}, n, Nil{}, cs)):
  (g, r) = h
  (g, ((e, (good, p)), r))

# the slots with the values that the memory n has from v on
def held.back(ss: Th.Seens(), xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +n: Ws(), +cs: Ch.Spots(), +v: Nat, h: Th.Seens.held(ss, xs, m, new, old), l: Ah.Holds.list(Trees(ss), n, Nil{}, cs, v)) ->
  Sp.And(Th.Gaps(Ch.Moved(xs, n, v), n, v), Th.Seens.held(ss, Ch.Moved(xs, n, v), n, Nil{}, cs)):
  match ss xs h l:
    case Nil{} Nil{} _ _:
      (Unit{}, Unit{})
    case Con{None{}, +rest} Con{None{}, +more} Tuple{_, h} Tuple{p, l}:
      back.free(n, cs, v, rest, more, free.back(n, Nil{}, cs, Nt.Mem.get(n, v), Ah.leaf(Nt.Wd.nil{}, n, Nil{}, cs, Nt.Mem.get(n, v), p)), held.back(rest, more, m, new, old, n, cs, 1n+v, h, l))
    case Con{Some{Th.Seen{+t, +u}}, +rest} Con{Some{T.Full{+k, _}}, +more} Tuple{Tuple{e, Tuple{good, _}}, h} Tuple{p, l}:
      back.full(n, cs, v, rest, more, t, u, k, e, good, p, held.back(rest, more, m, new, old, n, cs, 1n+v, h, l))
    case Nil{} Con{_, _} e _:
      match e:
    case Con{_, _} Nil{} e _:
      match e:
    case Con{None{}, _} Con{Some{_}, _} Tuple{e, _} _:
      match e:
    case Con{Some{_}, _} Con{None{}, _} Tuple{e, _} _:
      match e:

def Good(+s: Ss.Slots) -> Data:
  Sp.And(Sp.Le(2n, Ss.Slots.states(s)), Sp.Le(32n, Ss.Slots.values(s)))

# the table of a role
def Table(+s: Ss.Slots, +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots()) -> Data:
  Th.Table(ss, xs, m, new, old, Ss.Slots.states(s), Ss.Slots.most(s))

# LEMMA: the values hold the trees of ss, one for each slot
def table.list(s: Ss.Slots, +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Table(s, ss, xs, m, new, old)) -> Ah.Holds.list(Trees(ss), m, new, old, Ss.Slots.values(s)):
  match s h:
    case Ss.Slots{+a, +c} Tuple{Tuple{_, Tuple{_, t}}, Tuple{g, h}}:
      held.list(ss, xs, m, new, old, a, Nat.add(a, c), t, g, h)

def table.count(+s: Ss.Slots, +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Table(s, ss, xs, m, new, old)) -> {Sp.Tree.count(Trees(ss)) == T.Len(xs) : Nat}:
  (_, (_, h)) = h
  count(ss, xs, m, new, old, h)

def table.join(-ss: Th.Seens(), -xs: T.Slots(), -m: Ws(), -new: Ch.Spots(), -old: Ch.Spots(), -a: Nat, -c: Nat, t: T.Table(xs, m, a, c), h: Sp.And(Th.Gaps(xs, m, Nat.add(a, c)), Th.Seens.held(ss, xs, m, new, old))) -> Th.Table(ss, xs, m, new, old, a, c):
  (t, h)

# LEMMA: they do so after a collection, so the table stands for ss again
def table.back(s: Ss.Slots, good: Good(s), +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Table(s, ss, xs, m, new, old), +n: Ws(), +cs: Ch.Spots(), low: Ck.Lows(s, m, n), l: Ah.Holds.list(Trees(ss), n, Nil{}, cs, Ss.Slots.values(s))) ->
  Table(s, ss, Ch.Moved(xs, n, Ss.Slots.values(s)), n, Nil{}, cs):
  match s good h low l:
    case Ss.Slots{+a, +c} Tuple{two, l32} Tuple{t, Tuple{_, h}} low l:
      +v = Nat.add(a, c)
      table.join(ss, Ch.Moved(xs, n, v), n, Nil{}, cs, a, c, Ct.table.back(xs, c, m, n, a, two, t, l32, low), held.back(ss, xs, m, new, old, n, cs, v, h, l))

# The two functions
# -----------------

# the slots have a place before the cells, and n roots and they are not too many for the collector
def Room(+y: Rt.Layout, +s: Ss.Slots, +n: Nat) -> Data:
  Sp.And(Good(s), Sp.And(Sp.Le(Nat.add(Ss.Slots.most(s), Ss.Slots.values(s)), Rt.Layout.start(y)), Gc.Few(Ck.Lq(), Cm.Size(n, Ss.Slots.most(s)))))

def table.used(s: Ss.Slots, +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Table(s, ss, xs, m, new, old)) -> Sp.And(T.Used(m, T.Len(xs)), Sp.Le(T.Len(xs), Ss.Slots.most(s))):
  match s h:
    case Ss.Slots{_, _} Tuple{Tuple{u, Tuple{l, _}}, _}:
      (u, l)

def slots.of(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +n: Nat, +k: Nat, +u: Nat, +e: {u == k : Nat}, h: Sp.And(T.Used(m, k), Sp.Le(k, Ss.Slots.most(s))), room: Room(y, s, n)) -> Sp.And(Ck.Slots(y, s, m, u), Gc.Few(Ck.Lq(), Cm.Size(n, u))):
  (us, +lc) = h
  ((_, l32), (+pl, +few)) = room
  +v = Ss.Slots.values(s)
  +c = Ss.Slots.most(s)
  %Equal.sym(Nat, u, k, e) : Sp.And(Ck.Slots(y, s, m, _), Gc.Few(Ck.Lq(), Cm.Size(n, _)))
  ((us, (l32, L.lin([k, c, v, Rt.Layout.start(y)], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lc, (pl, Unit{})), {==}))),
    L.lin([n, k, c, U32.to_nat(Gc.Many())], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (lc, (few, Unit{})), {==}))

def slots.ok(+y: Rt.Layout, +s: Ss.Slots, +ss: Th.Seens(), +xs: T.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +n: Nat, +h: Table(s, ss, xs, m, new, old), +room: Room(y, s, n)) -> Sp.And(Ck.Slots(y, s, m, Sp.Tree.count(Trees(ss))), Gc.Few(Ck.Lq(), Cm.Size(n, Sp.Tree.count(Trees(ss))))):
  slots.of(y, s, m, n, T.Len(xs), Sp.Tree.count(Trees(ss)), table.count(s, ss, xs, m, new, old, h), table.used(s, ss, xs, m, new, old, h), room)

def room.good(-y: Rt.Layout, -s: Ss.Slots, -n: Nat, h: Room(y, s, n)) -> Good(s):
  (g, _) = h
  g

# the role goes on with the memory m, the registers r and w in Reg.next; the words xs are at b, and the slots stand for ss
def New(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat) -> Data:
  Hp.Ex(Ch.Spots(), cs => Hp.Ex(T.Slots(), sl => Sp.And(Sp.Regs.fit(y, Hp.Regs.keep(r, w), Nil{}, cs), Sp.And({Sp.Regs.end(Hp.Regs.keep(r, w)) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
    Sp.And(Ck.Rooms(y, Hp.Regs.keep(r, w), a), Sp.And(Ck.Sure(y, Hp.Regs.keep(r, w), b), Sp.And(Ah.Flats(m, Hp.Eng.max(g0)), Sp.And(Ah.Holds.list(xs, m, Nil{}, cs, b), Sp.And(Ah.Holds(z, m, Nil{}, cs, w), Sp.And(Table(s, ss, sl, m, Nil{}, cs), Sp.And(Ck.Lows(s, m0, m), Ck.Past(y, r, Sp.Tree.count(xs), b))))))))))))))

def new.of(+y: Rt.Layout, +s: Ss.Slots, +good: Good(s), +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +new: Ch.Spots(), +old: Ch.Spots(), +t: Table(s, ss, sl, m0, new, old), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat, h: Cp.New(y, s, m0, g0, xs, z, Trees(ss), a, m, r, g, w, b)) ->
  New(y, s, m0, g0, xs, z, ss, a, m, r, g, w, b):
  (+cs, (fit, (pg, (ok, (gr, (room, (sp, (fl, ((hx, (hz, hv)), (+low, past)))))))))) = h
  (cs, (Ch.Moved(sl, m, Ss.Slots.values(s)), (fit, (pg, (ok, (gr, (room, (sp, (fl, (hx, (hz, (table.back(s, good, ss, sl, m0, new, old, t, m, cs, low, hv), (low, past)))))))))))))

def Goes(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +q: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +a: Nat, +ls: Ws(), +c: Nt.Ins) -> Type:
  @+top: Nat -> @+b: Nat -> @+m3: Ws() -> @+r: Sp.Regs -> @+h: Hp.Eng -> @+w: Nt.Wd -> @+end: Nat -> Cr.Ends(h, end) -> Sp.Le(Nat.add(Sp.Tree.count(xs), b), end) -> New(y, s, m, g, xs, z, ss, a, m3, r, h, w, b) ->
    Cd.Ends(P, c, q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Nt.Wd.adr{b}), Nt.Wd.num{0n}), Cr.St(m3, Hp.Regs.keep(r, w), h), fs)

# LEMMA: Rt.collect of a role after its first part. The slots stand for ss before it and when the code c goes on
def collect.run(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +px: Ak.Pure(xs), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hx: Ah.Holds.all(xs, m, new, old, ws), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Table(s, ss, sl, m, new, old), +room: Room(y, s, Sp.Tree.count(xs)), +small: Sp.Le(Nat.add(e, a), U32.to_nat(Ft.Ask.wide())),
  full: Cd.Full(P, y, g, Nt.Status.memory()), goes: Goes(P, y, s, 4n+k, fs, m, g, xs, z, ss, Nat.add(e, a), Cl.Ls(ws, a, f), c)) -> Cd.Ends(P, Cd.Code(Sp.Tree.count(xs), s, e, c), 4n+k, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs):
  +vs = Trees(ss)
  +n = Sp.Tree.count(xs)
  +both = {slots.ok(y, s, ss, sl, m, new, old, n, t, room) : Sp.And(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(n, Sp.Tree.count(vs))))}
  Cp.collect.run(P, y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, a, f, e, c, heap, (px, (pz, pure(ss))), flats, (hx, (hz, table.list(s, ss, sl, m, new, old, t))), L.fst(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(n, Sp.Tree.count(vs))), both),
    L.snd(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(n, Sp.Tree.count(vs))), both), small, full,
    +top => +b => +m3 => +r3 => +h => +w => +end => ends => le => new2 => goes(top, b, m3, r3, h, w, end, ends, le, new.of(y, s, room.good(y, s, n, room), m, g, xs, z, ss, sl, new, old, t, Nat.add(e, a), m3, r3, h, w, b, new2)))

# a row after a collection
def Row(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Ch.Spots(), cs => Hp.Ex(T.Slots(), sl => Sp.And(Sp.Regs.fit(y, r, Nil{}, cs), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g), Sp.And(Ck.Spans(r), Sp.And(Ah.Flats(m, Hp.Eng.max(g0)),
    Sp.And(Ah.Holds(z, m, Nil{}, cs, Sp.Regs.next(r)), Sp.And(Table(s, ss, sl, m, Nil{}, cs), Sp.And(Ck.Lows(s, m0, m), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), hp), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(cs, hp, Nt.Byte.words(b)), Cl.Behind(y, r, b, hp))))))))))))))

def RowEnds(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Cd.Stopped(y, g0, t))),
    Hp.Ex(Nat, hp => Hp.Ex(Ws(), m => Hp.Ex(Sp.Regs, r => Hp.Ex(Hp.Eng, g => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m, r, g)} : Nt.Res}, Row(y, s, m0, g0, z, ss, b, hp, m, r, g)))))))

def row.of(+y: Rt.Layout, +s: Ss.Slots, +good: Good(s), +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +new: Ch.Spots(), +old: Ch.Spots(), +t: Table(s, ss, sl, m0, new, old), +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, h: Cp.Row(y, s, m0, g0, z, Trees(ss), b, hp, m, r, g)) -> Row(y, s, m0, g0, z, ss, b, hp, m, r, g):
  (+cs, (fit, (pg, (ok, (gr, (sp, (fl, (hz, (hv, (+low, more)))))))))) = h
  (cs, (Ch.Moved(sl, m, Ss.Slots.values(s)), (fit, (pg, (ok, (gr, (sp, (fl, (hz, (table.back(s, good, ss, sl, m0, new, old, t, m, cs, low, hv), (low, more)))))))))))

def ends.of(+y: Rt.Layout, +s: Ss.Slots, +good: Good(s), +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +r0: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), +t: Table(s, ss, sl, m0, new, old), +b: Nat, +res: Nt.Res, h: Sp.Alt(Cs.Free(y, m0, r0, g0, new, old, b, res), Cp.RowEnds(y, s, m0, g0, z, Trees(ss), b, res))) ->
  Sp.Alt(Cs.Free(y, m0, r0, g0, new, old, b, res), RowEnds(y, s, m0, g0, z, ss, b, res)):
  match h:
    case Inl{free}:
      Inl{free}
    case Inr{Inl{stop}}:
      Inr{Inl{stop}}
    case Inr{Inr{Tuple{+hp, Tuple{+m, Tuple{+r, Tuple{+g, Tuple{run, row}}}}}}}:
      Inr{Inr{(hp, (m, (r, (g, (run, row.of(y, s, good, m0, g0, z, ss, sl, new, old, t, b, hp, m, r, g, row))))))}}

# LEMMA: Rt.alloc of a role. The row is at Reg.hp and nothing moves; or a collection makes room for it, and the slots stand
# for ss again; or there is no more memory
def alloc.run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Cs.Found(fs, b0, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Table(s, ss, sl, m, new, old), +room: Room(y, s, 0n)) ->
  Sp.Alt(Cs.Free(y, m, r, g, new, old, b, Cs.Alloc(6n+k, b, m, r, g, fs)), RowEnds(y, s, m, g, z, ss, b, Cs.Alloc(6n+k, b, m, r, g, fs))):
  +vs = Trees(ss)
  +both = {slots.ok(y, s, ss, sl, m, new, old, 0n, t, room) : Sp.And(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))))}
  ends.of(y, s, room.good(y, s, 0n, room), m, g, z, ss, sl, r, new, old, t, b, Cs.Alloc(6n+k, b, m, r, g, fs),
    Cp.alloc.run(y, s, k, fs, core, b0, found, other, m, r, g, new, old, z, vs, b, le, heap, spans, (Unit{}, (pz, pure(ss))), flats, (Unit{}, (hz, table.list(s, ss, sl, m, new, old, t))), L.fst(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))), both),
      L.snd(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))), both)))
