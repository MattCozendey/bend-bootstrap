# roles: the calls that are done, in memory
# =========================================
#
# state.bend has the cells of the calls that are done as a tree (Sa.Dones.tree). Fun.pack reads them as a list of frames (Ps.Done). FACT done: the
# one gives the other, with the same tickets and values.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Un
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_pt.bend as Spt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./block_spec.bend as S
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./offer_levels.bend as Lv
import ./offer_frame.bend as Of
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./pack_spec.bend as Ps
import ./work_blocks.bend as Wb

# A frame with its words
# ----------------------

# the word w points to a cell whose words hold the trees of t, before what is past all cells
def Where(+y: Rt.Layout, +t: Gc.Tree, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, u => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, Gc.And(Gc.Le(Nat.add(Gc.Tree.count(t), a), Hp.Regs.free(y, r)),
    Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u})))))

def open.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: Gc.Tree, +w: Nt.Wd,
  +c: Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, w), +ys: Gc.Tree, +n: {Gc.Tree.count(ys) == Gc.Tree.count(t) : Nat}, h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o} : Nt.Wd}, Kp.Cell.in(Nt.Cell.frame{}, ys, m, new, old, a))))) -> Where(y, t, m, r, new, old, w):
  (+a, (+u, (+e, in))) = h
  (a, (u, (e, ((%n : Gc.Le(Nat.add(_, a), Hp.Regs.free(y, r)); Of.below.free(y, fine, r, new, old, Wr.live.fit(y, l, max, r, g, new, old, live), after, ys, m, a, in)),
    (%e : Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, _); c)))))

def open.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: Gc.Tree, +w: Nt.Wd,
  c: Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, w)) -> Where(y, t, m, r, new, old, w):
  match c:
    case Inl{+p}:
      open.of(y, fine, after, l, max, m, r, g, new, old, live, t, w, Inl{p}, t, {==}, Kp.cell.inv(Nt.Cell.frame{}, False{}, t, m, new, old, w, p))
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{+rep, +p}}}}}:
      open.of(y, fine, after, l, max, m, r, g, new, old, live, t, w, Inr{(ds, (dir, (ys, (rep, p))))}, ys, Ah.less.count(t, ys, Ah.rep.less(ds, t, ys, rep)), Kp.cell.inv(Nt.Cell.frame{}, False{}, ys, m, new, old, w, p))

# LEMMA: a word that holds such a cell
def open(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: Gc.Tree, +w: Nt.Wd,
  h: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, t}, m, new, old, w)) -> Where(y, t, m, r, new, old, w):
  open.cell(y, fine, after, l, max, m, r, g, new, old, live, t, w, Ah.solid(Nt.Cell.frame{}, False{}, t, m, new, old, w, {==}, h))

# The calls
# ---------

# the value that Fun.pack sees
def Val(v: Maybe<&2, Fl.Val>) -> Fl.Val:
  match v:
    case Some{+u}:
      u
    case None{}:
      Sa.Fun.val(Nt.Fn.rt{Sl.Rt.done()})

def val.tree(v: Maybe<&2, Fl.Val>) -> {Sa.Done.tree(v) == Re.Tree.of(Val(v)) : Gc.Tree}:
  match v:
    case Some{+u}:
      {==}
    case None{}:
      {==}

# a value of the list is good
def Goods(vs: List<&2, Maybe<&2, Fl.Val>>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Gc.And({Re.Val.is_good(Val(v), Re.Place.value{}) == True{} : Bool}, Goods(rest))

# cs are the calls ds with the values vs
def Same(cs: Ps.Calls(), ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>) -> Data:
  match cs ds vs:
    case Nil{} Nil{} Nil{}:
      Unit
    case Con{Ps.Call{+t, +x, _}, rest} Con{Th.Call{+k, _}, more} Con{+v, us}:
      Gc.And({t == k : U32}, Gc.And({x == Val(v) : Fl.Val}, Same(rest, more, us)))
    case _ _ _:
      Empty

# the trees in one of the cells. z: the cell below
def Frame.tree(+z: Gc.Tree, +t: U32, +x: Gc.Tree, +n: U32) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{5n, Cu.Hook.fn()}}, Gc.Tree.con{z, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(x, Gc.Tree.leaf{S.Wd.u32(n)})}}}

def u32.same(t: U32) -> {S.Wd.u32(t) == Fs.Wd.u32(t) : Nt.Wd}:
  match t:
    case U32{+w}:
      {==}

def u32.value(t: U32) -> Ss.T(Sh.Is.value(Gc.Tree.leaf{S.Wd.u32(t)})):
  match t:
    case U32{+w}:
      {==}

# the word i has the number t
def num.at(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +z: Gc.Tree, +a: Nat, +u: Bool,
  +c: Ah.Cell(Nt.Cell.frame{}, False{}, z, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}), +i: Nat, +t: U32, +at: {Hp.Tree.at(z, i) == Some{Gc.Tree.leaf{S.Wd.u32(t)}} : Maybe<&2, Gc.Tree>}) -> {Nt.Mem.get(m, Nat.add(i, a)) == Fs.Wd.u32(t) : Nt.Wd}:
  +w = Nt.Mem.get(m, Nat.add(i, a))
  Equal.trans(Nt.Wd, w, S.Wd.u32(t), Fs.Wd.u32(t), Of.head.is(m, new, old, S.Wd.u32(t), w, Ah.leaf(S.Wd.u32(t), m, new, old, w, Of.word.of(y, fine, l, max, m, r, g, new, old, live, z, a, u, c, i, Gc.Tree.leaf{S.Wd.u32(t)}, at, u32.value(t)))), u32.same(t))

def worth.of(+n: U32, +w: Nt.Wd, +le: Gc.Le(U32.to_nat(n), Wk.Value.words()), +e: {w == Fs.Wd.u32(n) : Nt.Wd}) -> Ps.Worth(w, U32.to_nat(n)):
  ((%Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Un.back(n)) : {w == Fs.Wd.u32(_) : Nt.Wd}; e), le)

def Out(+y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +w: Nt.Wd) -> Data:
  Hp.Ex(Ps.Calls(), cs => Gc.And(Same(cs, ds, vs), Ps.Done(cs, m, new, old, Hp.Regs.free(y, r), w)))

# a list of the calls is a cell or nil
def dones.value(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +z: Gc.Tree, h: Sa.Dones.tree(ds, vs, z)) -> Ss.T(Sh.Is.value(z)):
  match ds vs h:
    case Nil{} Nil{} +e:
      %Equal.sym(Gc.Tree, z, Gc.Tree.leaf{Nt.Wd.nil{}}, e) : Ss.T(Sh.Is.value(_))
      {==}
    case Con{Th.Call{+t, _}, _} Con{+v, _} Tuple{+x, Tuple{+n, Tuple{+e, _}}}:
      %Equal.sym(Gc.Tree, z, Sa.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{x, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(Sa.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}), e) : Ss.T(Sh.Is.value(_))
      {==}
    case Nil{} Con{_, _} h:
      Empty.absurd(Ss.T(Sh.Is.value(z)), h)
    case Con{Th.Call{_, _}, _} Nil{} h:
      Empty.absurd(Ss.T(Sh.Is.value(z)), h)

def done.join(+y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +t: U32, +o: Pa.Offer, +rest: List<&2, Th.Call>, +v: Maybe<&2, Fl.Val>, +more: List<&2, Maybe<&2, Fl.Val>>, +w: Nt.Wd, +k: Nat, +a: Nat, +u: Bool, e: {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd},
  lt: Gc.Le(5n+a, Hp.Regs.free(y, r)), et: {Nt.Mem.get(m, 2n+a) == Fs.Wd.u32(t) : Nt.Wd}, good: {Re.Val.is_good(Val(v), Re.Place.value{}) == True{} : Bool}, hold: Ah.Holds(Re.Tree.of(Val(v)), m, new, old, Nt.Mem.get(m, 3n+a)), worth: Ps.Worth(Nt.Mem.get(m, 4n+a), k),
  h: Out(y, m, r, new, old, rest, more, Nt.Mem.get(m, 1n+a))) -> Out(y, m, r, new, old, Con{Th.Call{t, o}, rest}, Con{v, more}, w):
  (+cs, (same, d)) = h
  (Con{Ps.Call{t, Val(v), k}, cs}, (({==}, ({==}, same)), (a, (u, (e, (lt, ((et, ((good, hold), worth)), d)))))))

def done.con(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: U32, +o: Pa.Offer, +rest: List<&2, Th.Call>, +v: Maybe<&2, Fl.Val>, +more: List<&2, Maybe<&2, Fl.Val>>,
  +x: Gc.Tree, +n: U32, +le: Gc.Le(U32.to_nat(n), Wk.Value.words()), +good: {Re.Val.is_good(Val(v), Re.Place.value{}) == True{} : Bool}, +value: Ss.T(Sh.Is.value(x)), +w: Nt.Wd, wh: Where(y, Frame.tree(x, t, Sa.Done.tree(v), n), m, r, new, old, w),
  next: @+a: Nat -> Ah.Holds(x, m, new, old, Nt.Mem.get(m, 1n+a)) -> Out(y, m, r, new, old, rest, more, Nt.Mem.get(m, 1n+a))) -> Out(y, m, r, new, old, Con{Th.Call{t, o}, rest}, Con{v, more}, w):
  (+a, (+u, (+e, (+lt, +c)))) = wh
  +z = Frame.tree(x, t, Sa.Done.tree(v), n)
  done.join(y, m, r, new, old, t, o, rest, v, more, w, U32.to_nat(n), a, u, e, lt, num.at(y, fine, l, max, m, r, g, new, old, live, z, a, u, c, 2n, t, {==}), good,
    (%val.tree(v) : Ah.Holds(_, m, new, old, Nt.Mem.get(m, 3n+a)); Of.word.of(y, fine, l, max, m, r, g, new, old, live, z, a, u, c, 3n, Sa.Done.tree(v), {==}, (%Equal.sym(Gc.Tree, Sa.Done.tree(v), Re.Tree.of(Val(v)), val.tree(v)) : Ss.T(Sh.Is.value(_)); Spt.tree.value(Val(v))))),
    worth.of(n, Nt.Mem.get(m, 4n+a), le, num.at(y, fine, l, max, m, r, g, new, old, live, z, a, u, c, 4n, n, {==})), next(a)(Of.word.of(y, fine, l, max, m, r, g, new, old, live, z, a, u, c, 1n, x, {==}, value)))

# FACT: the list of the calls that are done
def done(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old),
  +z: Gc.Tree, goods: Goods(vs), h: Sa.Dones.tree(ds, vs, z), +w: Nt.Wd, +hold: Ah.Holds(z, m, new, old, w)) -> Out(y, m, r, new, old, ds, vs, w):
  match ds vs goods h:
    case Nil{} Nil{} _ +e:
      (Nil{}, (Unit{}, Of.head.is(m, new, old, Nt.Wd.nil{}, w, Ah.leaf(Nt.Wd.nil{}, m, new, old, w, (%e : Ah.Holds(_, m, new, old, w); hold)))))
    case Con{Th.Call{+t, +o}, +rest} Con{+v, +more} Tuple{+good, goods} Tuple{+x, Tuple{+n, Tuple{+e, Tuple{+le, +h}}}}:
      done.con(y, fine, l, max, m, r, g, new, old, live, t, o, rest, v, more, x, n, le, good, dones.value(rest, more, x, h), w,
        open(y, fine, after, l, max, m, r, g, new, old, live, Frame.tree(x, t, Sa.Done.tree(v), n), w, (%e : Ah.Holds(_, m, new, old, w); hold)),
        +a => +k => done(rest, more, y, fine, after, l, max, m, r, g, new, old, live, x, goods, h, Nt.Mem.get(m, 1n+a), k))
    case Nil{} Con{_, _} _ h:
      Empty.absurd(Out(y, m, r, new, old, ds, vs, w), h)
    case Con{Th.Call{_, _}, _} Nil{} _ h:
      Empty.absurd(Out(y, m, r, new, old, ds, vs, w), h)

# What the state of a helper says of the values
# ---------------------------------------------

def hook.good(+v: Fl.Val, h: Ss.T(Ss.Call.is_good(Ss.Give.call(v, [Sa.Hook.frame()])))) -> {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}:
  +a = Ss.Way.suits(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.nil{}})
  +g = Re.Val.is_good(v, Re.Place.value{})
  K.and.l(g, True{}, K.and.r(a, Bool.and(g, True{}), K.and.l(Bool.and(a, Bool.and(g, True{})), True{}, h)))

def jobs.good(-cs: List<&2, Cu.Cut>, -bs: List<&2, Fl.Block>, -us: Ro.Table(Pa.Offer), -t: U32, +v: Fl.Val, h: Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, us, t, n, Ss.Give.call(v, [Sa.Hook.frame()])))) -> {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}:
  (_, (_, (_, (_, (g, _))))) = h
  hook.good(v, g)

# FACT: each value is good, and a term
def goods(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, -cs: List<&2, Cu.Cut>, -bs: List<&2, Fl.Block>, -us: Ro.Table(Pa.Offer), h: Sa.Dones.fine(ds, vs, cs, bs, us)) -> Goods(vs):
  match ds vs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{_, +rest} Con{None{}, +more} h:
      ({==}, goods(rest, more, cs, bs, us, h))
    case Con{Th.Call{+t, _}, +rest} Con{Some{+v}, +more} Tuple{Tuple{_, j}, h}:
      (jobs.good(cs, bs, us, t, v, j), goods(rest, more, cs, bs, us, h))
    case Nil{} Con{+v, +more} h:
      Empty.absurd(Goods(Con{v, more}), h)
    case Con{Th.Call{_, _}, _} Nil{} _:
      Unit{}

# FACT: the calls are those of work_blocks.bend
def blocks.same(cs: Ps.Calls(), ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, -xs: List<&2, Cu.Cut>, -bs: List<&2, Fl.Block>, -us: Ro.Table(Pa.Offer), h: Same(cs, ds, vs), f: Sa.Dones.fine(ds, vs, xs, bs, us)) -> Wb.Same(cs, ds, vs):
  match cs ds vs h f:
    case Nil{} Nil{} Nil{} _ _:
      Unit{}
    case Con{Ps.Call{+t, +x, _}, +rest} Con{Th.Call{+k, _}, +more} Con{Some{+v}, +us2} Tuple{a, Tuple{b, h}} Tuple{Tuple{tm, _}, f}:
      (a, ((b, tm), blocks.same(rest, more, us2, xs, bs, us, h, f)))
    case Con{Ps.Call{+t, +x, _}, +rest} Con{Th.Call{+k, _}, +more} Con{None{}, +us2} Tuple{a, Tuple{b, h}} f:
      (a, (b, blocks.same(rest, more, us2, xs, bs, us, h, f)))
    case Nil{} Nil{} Con{+v, +us2} h _:
      Empty.absurd(Wb.Same(Nil{}, Nil{}, Con{v, us2}), h)
    case Nil{} Con{+d, +more} +us2 h _:
      Empty.absurd(Wb.Same(Nil{}, Con{d, more}, us2), h)
    case Con{+c, +rest} Nil{} +us2 h _:
      Empty.absurd(Wb.Same(Con{c, rest}, Nil{}, us2), h)
    case Con{Ps.Call{+t, +x, +w}, +rest} Con{Th.Call{+k, +o}, +more} Nil{} h _:
      Empty.absurd(Wb.Same(Con{Ps.Call{t, x, w}, rest}, Con{Th.Call{k, o}, more}, Nil{}), h)

# FACT: and as many
def same.count(cs: Ps.Calls(), ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, h: Same(cs, ds, vs)) -> {List.length(&2, Ps.Call, cs) == List.length(&2, Th.Call, ds) : Nat}:
  match cs ds vs h:
    case Nil{} Nil{} Nil{} _:
      {==}
    case Con{Ps.Call{_, _, _}, +rest} Con{Th.Call{_, _}, +more} Con{_, +us} Tuple{_, Tuple{_, h}}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Ps.Call, rest), List.length(&2, Th.Call, more), same.count(rest, more, us, h))
    case Nil{} Nil{} Con{_, _} h:
      Empty.absurd({0n == 0n : Nat}, h)
    case Nil{} Con{_, +more} _ h:
      Empty.absurd({0n == 1n+List.length(&2, Th.Call, more) : Nat}, h)
    case Con{_, +rest} Nil{} _ h:
      Empty.absurd({1n+List.length(&2, Ps.Call, rest) == 0n : Nat}, h)
    case Con{Ps.Call{_, _, _}, +rest} Con{Th.Call{_, _}, +more} Nil{} h:
      Empty.absurd({1n+List.length(&2, Ps.Call, rest) == 1n+List.length(&2, Th.Call, more) : Nat}, h)

# the message has at most one entry for each call
def entries.few(cs: Ps.Calls(), os: Ps.Outs(), +k: Nat) -> Gc.Le(List.length(&2, Ro.Entry, Wb.Ents(cs, os, k)), List.length(&2, Ps.Call, cs)):
  match cs os:
    case Nil{} _:
      {==}
    case Con{_, +rest} Con{Some{Ps.Block{_, _}}, +more}:
      entries.few(rest, more, 1n+k)
    case Con{_, +rest} Con{None{}, +more}:
      +a = {List.length(&2, Ro.Entry, Wb.Ents(rest, more, k)) : Nat}
      K.le.trans(a, List.length(&2, Ps.Call, rest), 1n+List.length(&2, Ps.Call, rest), entries.few(rest, more, k), L.le.up(1n, List.length(&2, Ps.Call, rest)))
    case Con{_, +rest} Nil{}:
      K.le.of_zero(1n+List.length(&2, Ps.Call, rest))
