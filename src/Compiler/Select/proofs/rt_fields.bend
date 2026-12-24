# selection: Rt.fields
# ====================
#
# The new cell of Rt.norm: it keeps 16 words for the cell, and Rt.fields writes the fields
# there that the pairs of a value hold. Where the rest of the fields is itself a
# constructor, Rt.split makes pairs of it, past the 16 words; when the fields are taken
# out of these pairs, Rt.norm drops them.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_links.bend as Rl
import ./rt_split.bend as Rs

# Lists of fields
# ---------------

def snoc.good(vs: Fl.Val, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +one: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.snoc(vs, u), Re.Place.fields{})):
  match vs:
    case Fl.Val.nil{}:
      one
    case Fl.Val.con{+a, +b}:
      K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.snoc(b, u), Re.Place.fields{}), K.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Rk.field.term(a, b, good), Rk.field.good(a, b, good)), snoc.good(b, u, Rk.field.rest(a, b, good), one))
    case Fl.Val.lab{+k0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.lab{k0}, u), Re.Place.fields{})), good)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.rfl{}, u), Re.Place.fields{})), good)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.opq{}, u), Re.Place.fields{})), good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.tup{q0, a0, b0}, u), Re.Place.fields{})), good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.ctor{k0, vs0}, u), Re.Place.fields{})), good)
    case Fl.Val.nat{+n0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.nat{n0}, u), Re.Place.fields{})), good)
    case Fl.Val.u32{+u0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.u32{u0}, u), Re.Place.fields{})), good)
    case Fl.Val.word{+n0, +w0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.word{n0, w0}, u), Re.Place.fields{})), good)
    case Fl.Val.odd{+k0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.odd{k0}, u), Re.Place.fields{})), good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.fun{f0, vs0}, u), Re.Place.fields{})), good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.exp{f0, vs0}, u), Re.Place.fields{})), good)

def snoc.length(vs: Fl.Val, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.length(Fl.Val.snoc(vs, u)) == 1n+Fl.Val.length(vs) : Nat}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Fl.Val.snoc(b, u)), 1n+Fl.Val.length(b), snoc.length(b, u, Rk.field.rest(a, b, good)))
    case Fl.Val.lab{+k0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.lab{k0}, u)) == 1n+Fl.Val.length(Fl.Val.lab{k0}) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.rfl{}, u)) == 1n+Fl.Val.length(Fl.Val.rfl{}) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.opq{}, u)) == 1n+Fl.Val.length(Fl.Val.opq{}) : Nat}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.tup{q0, a0, b0}, u)) == 1n+Fl.Val.length(Fl.Val.tup{q0, a0, b0}) : Nat}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.ctor{k0, vs0}, u)) == 1n+Fl.Val.length(Fl.Val.ctor{k0, vs0}) : Nat}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.nat{n0}, u)) == 1n+Fl.Val.length(Fl.Val.nat{n0}) : Nat}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.u32{u0}, u)) == 1n+Fl.Val.length(Fl.Val.u32{u0}) : Nat}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.word{n0, w0}, u)) == 1n+Fl.Val.length(Fl.Val.word{n0, w0}) : Nat}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.odd{k0}, u)) == 1n+Fl.Val.length(Fl.Val.odd{k0}) : Nat}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.fun{f0, vs0}, u)) == 1n+Fl.Val.length(Fl.Val.fun{f0, vs0}) : Nat}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Fl.Val.length(Fl.Val.snoc(Fl.Val.exp{f0, vs0}, u)) == 1n+Fl.Val.length(Fl.Val.exp{f0, vs0}) : Nat}, good)

def and.true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a list is Data when all its values are
def snoc.data(vs: Fl.Val, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}) == Bool.and(Fl.Val.is_data.go(vs, True{}), Fl.Val.is_data(u)) : Bool}:
  match vs:
    case Fl.Val.nil{}:
      and.true(Fl.Val.is_data(u))
    case Fl.Val.con{+a, +b}:
      +d = Fl.Val.is_data(a)
      Equal.trans(Bool, Bool.and(d, Fl.Val.is_data.go(Fl.Val.snoc(b, u), True{})), Bool.and(d, Bool.and(Fl.Val.is_data.go(b, True{}), Fl.Val.is_data(u))), Bool.and(Bool.and(d, Fl.Val.is_data.go(b, True{})), Fl.Val.is_data(u)),
        Equal.cong(Bool, Bool, o => Bool.and(d, o), Fl.Val.is_data.go(Fl.Val.snoc(b, u), True{}), Bool.and(Fl.Val.is_data.go(b, True{}), Fl.Val.is_data(u)), snoc.data(b, u, Rk.field.rest(a, b, good))), and.assoc(d, Fl.Val.is_data.go(b, True{}), Fl.Val.is_data(u)))
    case Fl.Val.lab{+k0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.lab{k0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.lab{k0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.rfl{}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.rfl{}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.opq{}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.opq{}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.tup{q0, a0, b0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.tup{q0, a0, b0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.ctor{k0, vs0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.ctor{k0, vs0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.nat{n0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.nat{n0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.u32{u0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.u32{u0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.word{n0, w0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.word{n0, w0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.odd{k0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.odd{k0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.fun{f0, vs0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.fun{f0, vs0}, True{}), Fl.Val.is_data(u)) : Bool}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Fl.Val.is_data.go(Fl.Val.snoc(Fl.Val.exp{f0, vs0}, u), True{}) == Bool.and(Fl.Val.is_data.go(Fl.Val.exp{f0, vs0}, True{}), Fl.Val.is_data(u)) : Bool}, good)

def append.snoc(vs: Fl.Val, +u: Fl.Val, +more: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.append(vs, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(vs, u), more) : Fl.Val}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Equal.cong(Fl.Val, Fl.Val, l => Fl.Val.con{a, l}, Fl.Val.append(b, Fl.Val.con{u, more}), Fl.Val.append(Fl.Val.snoc(b, u), more), append.snoc(b, u, more, Rk.field.rest(a, b, good)))
    case Fl.Val.lab{+k0}:
      K.ff({Fl.Val.append(Fl.Val.lab{k0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.lab{k0}, u), more) : Fl.Val}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.append(Fl.Val.rfl{}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.rfl{}, u), more) : Fl.Val}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.append(Fl.Val.opq{}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.opq{}, u), more) : Fl.Val}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Fl.Val.append(Fl.Val.tup{q0, a0, b0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.tup{q0, a0, b0}, u), more) : Fl.Val}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.ctor{k0, vs0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.ctor{k0, vs0}, u), more) : Fl.Val}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Fl.Val.append(Fl.Val.nat{n0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.nat{n0}, u), more) : Fl.Val}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Fl.Val.append(Fl.Val.u32{u0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.u32{u0}, u), more) : Fl.Val}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Fl.Val.append(Fl.Val.word{n0, w0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.word{n0, w0}, u), more) : Fl.Val}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Fl.Val.append(Fl.Val.odd{k0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.odd{k0}, u), more) : Fl.Val}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.fun{f0, vs0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.fun{f0, vs0}, u), more) : Fl.Val}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.exp{f0, vs0}, Fl.Val.con{u, more}) == Fl.Val.append(Fl.Val.snoc(Fl.Val.exp{f0, vs0}, u), more) : Fl.Val}, good)

def append.nil(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Fl.Val.append(vs, Fl.Val.nil{}) == vs : Fl.Val}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Equal.cong(Fl.Val, Fl.Val, l => Fl.Val.con{a, l}, Fl.Val.append(b, Fl.Val.nil{}), b, append.nil(b, Rk.field.rest(a, b, good)))
    case Fl.Val.lab{+k0}:
      K.ff({Fl.Val.append(Fl.Val.lab{k0}, Fl.Val.nil{}) == Fl.Val.lab{k0} : Fl.Val}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.append(Fl.Val.rfl{}, Fl.Val.nil{}) == Fl.Val.rfl{} : Fl.Val}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.append(Fl.Val.opq{}, Fl.Val.nil{}) == Fl.Val.opq{} : Fl.Val}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Fl.Val.append(Fl.Val.tup{q0, a0, b0}, Fl.Val.nil{}) == Fl.Val.tup{q0, a0, b0} : Fl.Val}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.ctor{k0, vs0}, Fl.Val.nil{}) == Fl.Val.ctor{k0, vs0} : Fl.Val}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Fl.Val.append(Fl.Val.nat{n0}, Fl.Val.nil{}) == Fl.Val.nat{n0} : Fl.Val}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Fl.Val.append(Fl.Val.u32{u0}, Fl.Val.nil{}) == Fl.Val.u32{u0} : Fl.Val}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Fl.Val.append(Fl.Val.word{n0, w0}, Fl.Val.nil{}) == Fl.Val.word{n0, w0} : Fl.Val}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Fl.Val.append(Fl.Val.odd{k0}, Fl.Val.nil{}) == Fl.Val.odd{k0} : Fl.Val}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.fun{f0, vs0}, Fl.Val.nil{}) == Fl.Val.fun{f0, vs0} : Fl.Val}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Fl.Val.append(Fl.Val.exp{f0, vs0}, Fl.Val.nil{}) == Fl.Val.exp{f0, vs0} : Fl.Val}, good)

# one word more holds one field more
def list.snoc(vs: Fl.Val, +u: Fl.Val, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, a),
  hv: Ah.Holds(Re.Tree.of(u), m, new, old, Nt.Mem.get(m, Nat.add(Fl.Val.length(vs), a)))) -> Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(vs, u), True{}), m, new, old, a):
  match vs hl:
    case Fl.Val.nil{} _:
      (hv, Unit{})
    case Fl.Val.con{+c, +b} Tuple{one, more}:
      (one, list.snoc(b, u, m, new, old, 1n+a, Rk.field.rest(c, b, good), more, (%Equal.sym(Nat, Nat.add(Fl.Val.length(b), 1n+a), 1n+Nat.add(Fl.Val.length(b), a), K.add.succ(Fl.Val.length(b), a)) : Ah.Holds(Re.Tree.of(u), m, new, old, Nt.Mem.get(m, _)); hv)))
    case Fl.Val.lab{+k0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.lab{k0}, u), True{}), m, new, old, a), good)
    case Fl.Val.rfl{} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.rfl{}, u), True{}), m, new, old, a), good)
    case Fl.Val.opq{} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.opq{}, u), True{}), m, new, old, a), good)
    case Fl.Val.tup{+q0, +a0, +b0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.tup{q0, a0, b0}, u), True{}), m, new, old, a), good)
    case Fl.Val.ctor{+k0, +vs0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.ctor{k0, vs0}, u), True{}), m, new, old, a), good)
    case Fl.Val.nat{+n0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.nat{n0}, u), True{}), m, new, old, a), good)
    case Fl.Val.u32{+u0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.u32{u0}, u), True{}), m, new, old, a), good)
    case Fl.Val.word{+n0, +w0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.word{n0, w0}, u), True{}), m, new, old, a), good)
    case Fl.Val.odd{+k0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.odd{k0}, u), True{}), m, new, old, a), good)
    case Fl.Val.fun{+f0, +vs0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.fun{f0, vs0}, u), True{}), m, new, old, a), good)
    case Fl.Val.exp{+f0, +vs0} _:
      K.ff(Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(Fl.Val.exp{f0, vs0}, u), True{}), m, new, old, a), good)

def tree.count(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(b, True{})), Fl.Val.length(b), tree.count(b, Rk.field.rest(a, b, good)))
    case Fl.Val.lab{+k0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.lab{k0}, True{})) == Fl.Val.length(Fl.Val.lab{k0}) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.opq{}, True{})) == Fl.Val.length(Fl.Val.opq{}) : Nat}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.tup{q0, a0, b0}, True{})) == Fl.Val.length(Fl.Val.tup{q0, a0, b0}) : Nat}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.ctor{k0, vs0}, True{})) == Fl.Val.length(Fl.Val.ctor{k0, vs0}) : Nat}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.nat{n0}, True{})) == Fl.Val.length(Fl.Val.nat{n0}) : Nat}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.u32{u0}, True{})) == Fl.Val.length(Fl.Val.u32{u0}) : Nat}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.word{n0, w0}, True{})) == Fl.Val.length(Fl.Val.word{n0, w0}) : Nat}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.odd{k0}, True{})) == Fl.Val.length(Fl.Val.odd{k0}) : Nat}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.fun{f0, vs0}, True{})) == Fl.Val.length(Fl.Val.fun{f0, vs0}) : Nat}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.exp{f0, vs0}, True{})) == Fl.Val.length(Fl.Val.exp{f0, vs0}) : Nat}, good)

# The words for the new cell
# --------------------------

# the heap h, whose memory is m now and whose next free address is e
def At(h: Ss.Here, m: List<&2, Nt.Wd>, e: Nat) -> Ss.Here:
  match h:
    case Ss.Here{_, +r, g, new, old}:
      Ss.Here{m, Hp.Regs.at(r, e), g, new, old}

def Here.hp(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.hp(r)

# what the cells of h hold in the memory m, they hold in the memory n
def Same(h: Ss.Here, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match h:
    case Ss.Here{_, _, _, +new, +old}:
      Ah.Keeps(m, new, old, n, new, old)

# the words from hp on hold the fields vs; the cells of h are as they were
def Filled(+x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Ss.Here{+m0, +r, +g, +new, +old}:
      Gc.And(Ss.Here.live(x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Ah.Keeps(m0, new, old, m, new, old), Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))))

# the word v goes to the next place, and holds the field u there
def Fill(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +a = Nat.add(Fl.Val.length(vs), Here.hp(h))
  +n = Nt.Mem.put([v], m, a)
  Gc.And({Nt.State.store(Ss.Here.state(At(h, m, e)), a, v) == Some{Ss.Here.state(At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(x, h, n, e, Fl.Val.snoc(vs, u)), Same(h, m, n)))

# the sums. l: how many fields; k: the address where no function takes words
def place.le(+l: Nat, +hp: Nat, +lim: Nat, +s: Nat, +few: Gc.Le(1n+l, 15n), +room: Gc.Le(Nat.add(16n, hp), lim)) -> Gc.Le(1n+Nat.add(l, hp), Nat.add(s, lim)):
  L.lin([l, hp, lim, s], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{3n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}], (few, (room, Unit{})), {==})

def room.of(r: Gc.Regs, h: Gc.Regs.room(r, 16n)) -> Gc.Le(Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.lim(r)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

def fill.at(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +room: Gc.Regs.room(r, 16n),
  +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd, +hv: Ah.Holds(Re.Tree.of(u), m, new, old, v),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, e), g, new, old), +flats: Ah.Flats(m, max), +keeps: Ah.Keeps(m0, new, old, m, new, old), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))) -> Fill(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m, e, vs, u, v):
  +l = Fl.Val.length(vs)
  +hp = Gc.Regs.hp(r)
  +a = Nat.add(l, hp)
  +r1 = Hp.Regs.at(r, e)
  +n = Nt.Mem.put([v], m, a)
  +xs = Re.Val.tree(vs, True{})
  +most = {place.le(l, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), few, room.of(r, room)) : Gc.Le(1n+a, Hp.Regs.most(y, r))}
  +top = L.snd(Gc.Le(4n, Gc.Regs.end(r1)), Gc.Le(Hp.Regs.most(y, r1), Gc.Regs.end(r1)), Ce.end.of(y, layout, r1, new, old, Wr.live.fit(y, q, max, r1, g, new, old, live)))
  +low = K.le.trans(1n+a, Hp.Regs.most(y, r), Gc.Regs.end(r1), most, (%Rl.at.most(y, r, e) : Gc.Le(_, Gc.Regs.end(r1)); top))
  +ap = Hp.apart.hp(y, layout, r, new, old, fit, a, 1n, L.le.up(l, hp), Inl{most})
  +ap2 = L.snd(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap)
  +own = Ah.put(m, new, old, [v], a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap), L.fst(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2), L.snd(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2))
  +same = M.put.low([v], Gc.Tree.count(xs), m, a, hp, (%Equal.sym(Nat, Gc.Tree.count(xs), l, tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), a); K.le.refl(a)))
  (Hp.store(y, q, max, m, r1, g, new, old, live, a, v, M.lt.of(a, Gc.Regs.end(r1), low), Rk.not.flat(a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap))),
    ((Sh.live.in(y, q, max, st, ps, n, r1, g, new, old, live, Ah.flats.put([v], m, a, max, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap), flats)), (Ah.keeps.trans(m0, new, old, m, new, old, n, new, old, keeps, own),
      list.snoc(vs, u, n, new, old, hp, good, Ah.keep.list(xs, m, new, old, n, new, old, own, hp, same, hl),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), v, M.get.same(m, a, v)) : Ah.Holds(Re.Tree.of(u), n, new, old, _); Ah.keep(Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own))

# LAW: the next field goes to its place
def fill(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), v), fl: Filled(x, h, m, e, vs)) -> Fill(x, h, m, e, vs, u, v):
  match x fine h fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+live, Tuple{+keeps, hl}}:
      fill.at(y, layout, q, max, st, ps, m0, r, g, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)), room, m, e, vs, good, few, u, v, hv,
        Sh.live.out(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), keeps, hl)

# The code of Rt.fields
# ---------------------

def Unit.name() -> List<&2, Word(8n)>:
  Pg.Program.name.unit()

def Fields.jump() -> Nt.Ins:
  Rt.Go(Rt.Rt.fields(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)])

def Fields.take() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{Rt.Plus(Rt.L(1n), Rt.L(2n)), 0n, Rt.L(6n), Fields.jump()}}

def Fields.back() -> Nt.Ins:
  Rt.Go(Rt.Rt.fields(), [Rt.L(6n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])

def Fields.split() -> Nt.Ins:
  Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Rt.Ins.odd())

def Fields.q2() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split()), Fields.split())

def Fields.live() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Fields.take(), Fields.q2())

def Fields.more() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(15n), Rt.Ins.odd(), Fields.live())

def Fields.last() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)})}

def Fields.end() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(0n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Fields.last())

def Fields.code() -> Nt.Ins:
  Rt.If1(Nt.Test.lab{Unit.name()}, Rt.L(0n), Fields.end(), Fields.more())

def fields.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.fields()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.fields()}, 6n, Fields.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# the bit b as the number that Rt.fields has
def Flag(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

# the words of a call: the rest t, the place a of the cell, i fields so far, the label k; d: the
# fields so far are Data
def Args(+t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> List<&2, Nt.Wd>:
  [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}]

def Fields(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.fields(), Args(t, a, i, k, d), c)

# the run of the code e on these words
def Runs(+x: Ss.Fix, +n: Nat, +e: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, e, ls, Ss.Here.state(c), Ss.Fix.fs(x))

def fields.start(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.code(), Args(t, a, i, k, d), c) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.fields()}, 6n, Fields.code(), Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), fields.found(x), {==})

# a test of the rest t, and one whether two locals are the same number
def rest.if(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Ins, +f: Nt.Ins, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h: {Nt.Test.run(o, t, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Runs(x, n, Rt.If1(o, Rt.L(0n), e, f), Args(t, a, i, k, d), c) == Runs(x, n, Sr.Pick(b, e, f), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), e, f, Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, o, Rt.L(0n), Args(t, a, i, k, d), t, b, Rk.exp.loc(c, 0n, Args(t, a, i, k, d), t, {==}), h))

def num.if(+x: Ss.Fix, +n: Nat, +b: Bool, +j: Nat, +u: Nat, +v: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, g: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{u}} : Maybe<&2, Nt.Wd>}, h: {Nat.is_eq(u, v) == b : Bool}) ->
  {Runs(x, n, Rt.Eq(Rt.L(j), Rt.N(v), e, f), ls, c) == Runs(x, n, Sr.Pick(b, e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, b, Nt.Test.eq{}, Rt.L(j), Rt.N(v), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(j), Rt.N(v), ls, Nt.Wd.num{u}, Nt.Wd.num{v}, Some{b}, Rk.exp.loc(c, j, ls, Nt.Wd.num{u}, g), Rk.exp.imm(c, Nt.Wd.num{v}, ls), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Nat.is_eq(u, v), b, h)))

# The end
# -------

# the word of the constructor k of n fields at a; d: it is Data
def Pack.word(n: Nat, k: List<&2, Word(8n)>, d: Bool, a: Nat) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.ctor{k}
    case 1n+p:
      Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, a}

def data.end(+x: Ss.Fix, +n: Nat, d: Bool, +t: Nt.Cell, +a: Nat, +c: Ss.Here, +l0: Nt.Wd, +l1: Nt.Wd, +l2: Nt.Wd, +l3: Nt.Wd, +l5: Nt.Wd, +fits: {Nt.Nat.fits8(a) == True{} : Bool}) ->
  {Runs(x, n, Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}), [l0, l1, l2, l3, Nt.Wd.num{Flag(d)}, l5, Nt.Wd.ptr{t, False{}, a}], c) == Nt.Res.ret{Nt.Wd.ptr{t, d, a}, Ss.Here.state(c)} : Nt.Res}:
  match d:
    case True{}:
      +ls = {[l0, l1, l2, l3, Nt.Wd.num{1n}, l5, Nt.Wd.ptr{t, False{}, a}] : List<&2, Nt.Wd>}
      Equal.trans(Nt.Res, Runs(x, n, Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}), ls, c), Runs(x, n, Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, ls, c), Nt.Res.ret{Nt.Wd.ptr{t, True{}, a}, Ss.Here.state(c)},
        num.if(x, n, True{}, 4n, 1n, 1n, Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}, ls, c, {==}, {==}),
        Sr.run.ret(n, Rt.Op1(Nt.Op.data{}, Rt.L(6n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ptr{t, True{}, a},
          Rk.exp.op(c, Nt.Op.data{}, Rt.L(6n), Sl.Exp.any(), ls, Nt.Wd.ptr{t, False{}, a}, Nt.Wd.none{}, Some{Nt.Wd.ptr{t, True{}, a}}, Rk.exp.loc(c, 6n, ls, Nt.Wd.ptr{t, False{}, a}, {==}), Rk.exp.imm(c, Nt.Wd.none{}, ls), O.fit.yes(Nt.Wd.ptr{t, True{}, a}, Nt.Nat.fits8(a), fits))))
    case False{}:
      +ls = {[l0, l1, l2, l3, Nt.Wd.num{0n}, l5, Nt.Wd.ptr{t, False{}, a}] : List<&2, Nt.Wd>}
      Equal.trans(Nt.Res, Runs(x, n, Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}), ls, c), Runs(x, n, Nt.Ins.ret{Rt.L(6n)}, ls, c), Nt.Res.ret{Nt.Wd.ptr{t, False{}, a}, Ss.Here.state(c)},
        num.if(x, n, False{}, 4n, 0n, 1n, Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}, ls, c, {==}, {==}),
        Sr.run.ret(n, Rt.L(6n), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ptr{t, False{}, a}, Rk.exp.loc(c, 6n, ls, Nt.Wd.ptr{t, False{}, a}, {==})))

def odd.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.ret(n, Rt.Op1(Nt.Op.odd{}, Rt.L(3n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.odd{k}, Rk.exp.op(c, Nt.Op.odd{}, Rt.L(3n), Sl.Exp.any(), ls, Nt.Wd.lab{k}, Nt.Wd.none{}, Some{Nt.Wd.odd{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.imm(c, Nt.Wd.none{}, ls), {==}))

def build.fits(+k: List<&2, Word(8n)>, +p: Nat, +few: Gc.Le(1n+p, 15n)) -> {Nt.Op.run(Nt.Op.build{}, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nat.is_lt(p, 15n), True{}, K.le.lt(p, 15n, few)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(_, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n}), w => Nt.Wd.fit(w)) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n}} : Maybe<&2, Nt.Wd>}
  {==}

# the new word: no field, or a cell at a
def last.run(i: Nat, +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Runs(x, n, Fields.end(), Args(t, a, i, k, d), c) == Nt.Res.ret{Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  match i:
    case 0n:
      +ls = Args(t, a, 0n, k, d)
      Equal.trans(Nt.Res, Runs(x, n, Fields.end(), ls, c), Runs(x, n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, ls, c), Nt.Res.ret{Nt.Wd.ctor{k}, Ss.Here.state(c)},
        num.if(x, n, True{}, 2n, 0n, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Fields.last(), ls, c, {==}, {==}),
        Sr.run.ret(n, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{k}, Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.N(0n), ls, Nt.Wd.lab{k}, Nt.Wd.num{0n}, Some{Nt.Wd.ctor{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Args(t, a, 1n+p, k, d)
      +q = {Nt.Cell.ctor{k, 1n+p} : Nt.Cell}
      +new = {Nt.Wd.ptr{q, False{}, a} : Nt.Wd}
      +e = Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)})
      +made = Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.L(2n), ls, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}, Some{Nt.Wd.ptr{q, False{}, 0n}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), build.fits(k, p, few))
      Equal.trans(Nt.Res, Runs(x, n, Fields.end(), ls, c), Runs(x, n, Fields.last(), ls, c), Nt.Res.ret{Nt.Wd.ptr{q, d, a}, Ss.Here.state(c)}, num.if(x, n, False{}, 2n, 1n+p, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Fields.last(), ls, c, {==}, {==}),
        Equal.trans(Nt.Res, Runs(x, n, Fields.last(), ls, c), Runs(x, n, e, Nt.Wds.snoc(ls, new), c), Nt.Res.ret{Nt.Wd.ptr{q, d, a}, Ss.Here.state(c)},
          Sr.run.let(n, Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, e, ls, Ss.Here.state(c), Ss.Fix.fs(x), new,
            Rk.exp.op(c, Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n), ls, Nt.Wd.ptr{q, False{}, 0n}, Nt.Wd.adr{a}, Some{new}, made, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), O.move(q, False{}, 0n, a, fits))),
          data.end(x, n, d, q, a, c, t, Nt.Wd.adr{a}, Nt.Wd.num{1n+p}, Nt.Wd.lab{k}, Nt.Wd.num{0n}, fits)))

def fields.last(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Pack.word(i, k, d, a), Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.end(), Args(t, a, i, k, d), c), Nt.Res.ret{Pack.word(i, k, d, a), Ss.Here.state(c)}, rest.if(x, n, True{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), last.run(i, x, n, t, a, k, d, c, few, fits)))

# the ways through the tests
def fields.full(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == True{} : Bool}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, num.if(x, n, True{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2), odd.run(x, n, t, a, i, k, d, c))))

def fields.one(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2), rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3))))

def fields.two(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Runs(x, n, Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split()), Args(t, a, i, k, d), c), Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split()), Fields.split(), t, a, i, k, d, c, h4), num.if(x, n, True{}, 5n, 0n, 0n, Fields.take(), Fields.split(), Args(t, a, i, k, d), c, {==}, {==}))))))

def fields.none(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Runs(x, n, Fields.split(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split()), Fields.split(), t, a, i, k, d, c, h4), Equal.trans(Nt.Res, Runs(x, n, Fields.split(), Args(t, a, i, k, d), c), Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.is_ctor{}, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Rt.Ins.odd(), t, a, i, k, d, c, h5), odd.run(x, n, t, a, i, k, d, c)))))))

def fields.ctor(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c), fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Runs(x, n, Fields.code(), Args(t, a, i, k, d), c), Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Runs(x, n, Fields.more(), Args(t, a, i, k, d), c), Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c), num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, Runs(x, n, Fields.live(), Args(t, a, i, k, d), c), Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, Runs(x, n, Fields.q2(), Args(t, a, i, k, d), c), Runs(x, n, Fields.split(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split()), Fields.split(), t, a, i, k, d, c, h4), rest.if(x, n, True{}, Nt.Test.is_ctor{}, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Rt.Ins.odd(), t, a, i, k, d, c, h5))))))

# A field
# -------

# the word v of the field goes to its place
def take.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +c2: Ss.Here, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, a, i, k, d)) == Some{v} : Maybe<&2, Nt.Wd>}, +fits: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool},
  hs: {Nt.State.store(Ss.Here.state(c), Nat.add(i, a), v) == Some{Ss.Here.state(c2)} : Maybe<&2, Nt.State>}) -> {Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) == Runs(x, n, Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v], c2) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  +ls7 = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +to = Rt.Plus(Rt.L(1n), Rt.L(2n))
  +sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(1n), Rt.L(2n), ls7, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, Rk.exp.loc(c, 1n, ls7, Nt.Wd.adr{a}, {==}), Rk.exp.loc(c, 2n, ls7, Nt.Wd.num{i}, {==}), O.plus(a, i, fits))
  Equal.trans(Nt.Res, Runs(x, n, Fields.take(), Args(t, a, i, k, d), c), Runs(x, n, Nt.Ins.store{to, 0n, Rt.L(6n), Fields.jump()}, ls7, c), Runs(x, n, Fields.jump(), ls7, c2),
    Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{to, 0n, Rt.L(6n), Fields.jump()}, ls, Ss.Here.state(c), Ss.Fix.fs(x), v, e),
    Rk.run.store(n, to, 0n, Rt.L(6n), Fields.jump(), ls7, Ss.Here.state(c), Ss.Fix.fs(x), Nat.add(i, a), v, Ss.Here.state(c2),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c), to, ls7), Some{Nt.Wd.adr{Nat.add(i, a)}}, sum) : {Nt.Wd.plus(_, 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.State.exp(Ss.Here.state(c), to, ls7), 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}),
      Rk.exp.loc(c, 6n, ls7, v, {==}), hs))

# whether the fields so far are Data
def flag.exp(b: Bool, d: Bool, +c: Ss.Here, +l0: Nt.Wd, +l1: Nt.Wd, +l2: Nt.Wd, +l3: Nt.Wd, +l5: Nt.Wd, +l6: Nt.Wd) ->
  {Nt.State.exp(Ss.Here.state(c), Bool.pick(Nt.Exp, b, Rt.L(4n), Rt.N(0n)), [l0, l1, l2, l3, Nt.Wd.num{Flag(d)}, l5, l6]) == Some{Nt.Wd.num{Flag(Bool.and(d, b))}} : Maybe<&2, Nt.Wd>}:
  match b d:
    case True{} True{}:
      Rk.exp.loc(c, 4n, [l0, l1, l2, l3, Nt.Wd.num{1n}, l5, l6], Nt.Wd.num{1n}, {==})
    case True{} False{}:
      Rk.exp.loc(c, 4n, [l0, l1, l2, l3, Nt.Wd.num{0n}, l5, l6], Nt.Wd.num{0n}, {==})
    case False{} True{}:
      Rk.exp.imm(c, Nt.Wd.num{0n}, [l0, l1, l2, l3, Nt.Wd.num{1n}, l5, l6])
    case False{} False{}:
      Rk.exp.imm(c, Nt.Wd.num{0n}, [l0, l1, l2, l3, Nt.Wd.num{0n}, l5, l6])

# the next call: t2 is the rest after the field, and b says whether the field is Data
def jump.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +b: Bool, +few: Gc.Le(1n+i, 15n), e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Runs(x, 1n+n, Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v], c) == Fields(x, n, t2, a, 1n+i, k, Bool.and(d, b), c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +f = {Nt.Wd.num{Flag(Bool.and(d, b))} : Nt.Wd}
  +dat = Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, ls), Nt.State.exp(Ss.Here.state(c), Bool.pick(Nt.Exp, b, Rt.L(4n), Rt.N(0n)), ls), Some{f},
    Rk.exp.pick(c, b, Nt.Test.data{}, Rt.L(6n), Rt.L(4n), Rt.N(0n), ls, Rk.test.one(c, Nt.Test.data{}, Rt.L(6n), ls, v, b, Rk.exp.loc(c, 6n, ls, v, {==}), ht)), flag.exp(b, d, c, t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{0n}, v))
  +sum = Rk.exp.op(c, Nt.Op.add{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{i}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+i}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exp.imm(c, Nt.Wd.num{1n}, ls), O.add(i, 1n, Ft.fits.le(1n+i, 15, few)))
  +e6 = Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{0n}, {==}), Rk.exps.nil(c, ls))
  +e5 = Rk.exps.con(c, Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, [Rt.L(5n)], ls, f, [Nt.Wd.num{0n}], dat, e6)
  +e4 = Rk.exps.con(c, Rt.L(3n), [Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.lab{k}, [f, Nt.Wd.num{0n}], Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = Rk.exps.con(c, Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, [Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.num{1n+i}, [Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], sum, e4)
  +e2 = Rk.exps.con(c, Rt.L(1n), [Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), e3)
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, 1n+i, k, Bool.and(d, b)),
    Rk.exps.con(c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, t2, [Nt.Wd.adr{a}, Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], e, e2))

# What the loop gives
# -------------------

# the fields vs, then those of m
def Total(+vs: Fl.Val, m: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match m:
    case Some{more}:
      Some{Fl.Val.append(vs, more)}
    case None{}:
      None{}

# the word that Rt.fields gives for the fields c; none: they are those of no constructor
def Pack.of(c: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, a: Nat) -> Nt.Wd:
  match c:
    case Some{+vs}:
      Pack.word(Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), a)
    case None{}:
      Nt.Wd.odd{k}

def Pack.says(+x: Ss.Fix, +h: Ss.Here, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(x, h, m, e, vs), Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(x, h, m, e, Fl.Val.nil{})

# r, a run of n steps, makes the constructor k of the fields c in the place that h has for it;
# or n is less than b
def Packed(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Pack.of(c, k, Here.hp(h)), Ss.Here.state(At(h, m, e))} : Nt.Res}, Pack.says(x, h, c, m, e)))))

def packed.step(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+m, (+e1, (g1, s)))}:
      Inr{(m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Pack.of(c, k, Here.hp(h)), Ss.Here.state(At(h, m, e1))}, e, g1), s)))}

def packed.eq(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Packed(x, h, k, c, b, n, _)
  g

def packed.more(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(x, h, k, c, a, n, r)) -> Packed(x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

# a heap whose place holds some fields holds none of them there too
def filled.none(-x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Filled(x, h, m, e, Fl.Val.nil{}):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

# the place is an address that a pointer can have
def place.fits(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n)) -> {Nt.Nat.fits8(Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Gc.Regs.end(r)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))
      Ft.eight(Gc.Regs.hp(r), end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(1n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, place.le(0n, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), {==}, room.of(r, room)), top))

# One round
# ---------

def num.fits(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> {Nt.Nat.fits(Nat.add(l, Here.hp(h))) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Gc.Regs.end(r)
      +a = Nat.add(l, Gc.Regs.hp(r))
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))
      Ft.below(a, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, Hp.Regs.most(y, r), end, place.le(l, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), few, room.of(r, room)), top)))

# the word of a field says whether the field is Data
def data.word(+u: Fl.Val, +v: Nt.Wd, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {v == Sv.Tree.word(Re.Tree.of(u), j) : Nt.Wd})) -> {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>}:
  (+j, ev) = e
  %Equal.sym(Nt.Wd, v, Sv.Tree.word(Re.Tree.of(u), j), ev) : {Nt.Test.run(Nt.Test.data{}, _, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>}
  Sv.test.data(u, j, tu, gu)

def round.none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Runs(x, 0n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Here.hp(h)), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e))} : Maybe<&2, Nt.State>}) -> {Fields(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Runs(x, 0n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Nt.Res.more{}, way,
    take.run(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), v, At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e), ld, num.fits(x, fine, h, live0, room, Fl.Val.length(vs), few), st))

def round.run(+p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Runs(x, 1n+p, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Here.hp(h)), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}) -> {Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)) : Nt.Res}:
  +l = Fl.Val.length(vs)
  +d = Fl.Val.is_data.go(vs, True{})
  +c2 = At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, snoc.length(vs, u, good)) : {Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Here.hp(h), _, k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), c2) : Nt.Res}
  %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Bool.and(d, Fl.Val.is_data(u)), snoc.data(vs, u, good)) : {Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Here.hp(h), 1n+l, k, _, c2) : Nt.Res}
  Equal.trans(Nt.Res, Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Runs(x, 1n+p, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Fields(x, p, t2, Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2), way,
    Equal.trans(Nt.Res, Runs(x, 1n+p, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Runs(x, 1n+p, Fields.jump(), [t, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], c2), Fields(x, p, t2, Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2),
      take.run(x, 1n+p, t, Here.hp(h), l, k, d, At(h, m, e), v, c2, ld, num.fits(x, fine, h, live0, room, l, few), st),
      jump.run(x, p, t, Here.hp(h), l, k, d, c2, v, t2, Fl.Val.is_data(u), few, ld2, ht)))

# the loop goes on with the rest t2, and gives c in b steps; or there is no step left
def round.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Here.hp(h)), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Runs(x, n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  match n way:
    case 0n w0:
      Inl{(round.none(x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w0, ld, st), {==})}
    case 1n+(+p) w1:
      packed.step(x, h, k, c, b, p, Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e)), round.run(p, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w1, ld, st, t2, ht, ld2), ih(p))

# Pairs from Rt.split
# -------------------

def LinksAt(h: Ss.Here, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat) -> Data:
  match h:
    case Ss.Here{_, _, _, +new, +old}:
      Rl.Links(v, t, m, new, old, lo, hi)

# the end of the memory
def End(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, _, +g, _, _}:
      Nat.mul(Hp.Eng.pages(g), Nt.Page.words())

def load.yes(+m: List<&2, Nt.Wd>, +pages: Nat, +b: Nat, +v: Nt.Wd, lt: Gc.Le(1n+b, Nat.mul(pages, Nt.Page.words())), g: {Nt.Mem.get(m, b) == v : Nt.Wd}) -> {Nt.Mem.load.if(Nt.Mem.has(b, pages), m, b) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(b, pages), True{}, M.lt.of(b, Nat.mul(pages, Nt.Page.words()), lt)) : {Nt.Mem.load.if(_, m, b) == Some{v} : Maybe<&2, Nt.Wd>}
  Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, w => Some{w}, Nt.Mem.get(m, b), v, g)

def Wds.first(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match ws:
    case Con{w, _}:
      w
    case Nil{}:
      Nt.Wd.none{}

def Wds.rest(ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ws:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def Wds.second(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match ws:
    case Con{_, Con{w, _}}:
      w
    case _:
      Nt.Wd.none{}

# the two words of the pair at j
def pair.first(h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, End(h))) ->
  {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, ls}) == Some{wa} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, +r, +g, _, _}:
      load.yes(m, Hp.Eng.pages(g), j, wa, K.le.trans(1n+j, 2n+j, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), up), Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Wds.first(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

def pair.second(h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, End(h))) ->
  {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 1n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, ls}) == Some{wb} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, +r, +g, _, _}:
      load.yes(m, Hp.Eng.pages(g), 1n+j, wb, up, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Wds.second(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

# the first pair of the chain t, and the rest wb after it
def Open(+h: Ss.Here, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j} : Nt.Wd},
    Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), LinksAt(h, v2, wb, m, lo, hi)))))))))

def links.open(h: Ss.Here, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat, ln: LinksAt(h, Fl.Val.tup{Bk.Quan.Q1{}, u, v2}, t, m, lo, hi)) -> Open(h, u, v2, t, m, e, lo, hi):
  match h ln:
    case Ss.Here{_, _, _, _, _} Tuple{d, Tuple{j, Tuple{wa, Tuple{wb, Tuple{et, Tuple{w, Tuple{range, Tuple{ha, more}}}}}}}}:
      (d, (j, (wa, (wb, (et, (w, (range, (ha, more))))))))

# the rest of the chain after a write below its cells
def links.next(h: Ss.Here, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +low: Gc.Le(Nat.add(M.len(ws), a), lo), +same: Same(h, m, Nt.Mem.put(ws, m, a)), ln: LinksAt(h, v, t, m, lo, hi)) -> LinksAt(h, v, t, Nt.Mem.put(ws, m, a), lo, hi):
  match h:
    case Ss.Here{_, _, _, +new, +old}:
      Rl.links.put(v, t, m, new, old, lo, hi, hi, ws, a, Inr{low}, K.le.refl(hi), same, ln)

def below.le(+l: Nat, +hp: Nat, +lo: Nat, +few: Gc.Le(1n+l, 15n), +low: Gc.Le(Nat.add(16n, hp), lo)) -> Gc.Le(1n+Nat.add(l, hp), lo):
  L.lin([l, hp, lo], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}], (few, (low, Unit{})), {==})

def made.fill(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(16n, Here.hp(h)), lo), +up: Gc.Le(hi, End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>,
  +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +range: Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), +ha: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), +more: LinksAt(h, Fl.Val.chain(rest), wb, m, lo, hi), +fi: Fill(x, h, m, e, vs, u, wa),
  ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (st, (fl2, same)) = fi
  +t = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j} : Nt.Wd}
  +a = Nat.add(Fl.Val.length(vs), Here.hp(h))
  +free = below.le(Fl.Val.length(vs), Here.hp(h), lo, few, low)
  +top = K.le.trans(2n+j, hi, End(h), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up)
  +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w)
  +more2 = links.next(h, Fl.Val.chain(rest), wb, m, lo, hi, [wa], a, free, same, more)
  round.go(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, wa, pair.first(h, m, e, d, j, wa, wb, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], w, top), st, wb, data.word(u, wa, tu, gu, Sv.tree.word(Re.Tree.of(u), At(h, m, e), wa, Sp.tree.value(u), ha)),
    pair.second(h, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), e, d, j, wa, wb, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, wa], w2, top), b, c, fields.one(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few), {==}), +p => ih(p, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), wb, more2, fl2))

def made.step(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(16n, Here.hp(h)), lo), +up: Gc.Le(hi, End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>, +t: Nt.Wd,
  +o: Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi), ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (d, (j, (wa, (wb, (et, (w, (range, (ha, more)))))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, et) : Packed(x, h, k, c, 1n+b, n, Fields(x, n, _, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  made.fill(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, rest, tu, gu, lo, hi, low, up, b, c, d, j, wa, wb, w, range, ha, more, fill(x, fine, h, live0, room, m, e, vs, good, few, u, wa, ha, fl), ih)

def few.of(+l: Nat, +p: Nat, +sum: {Nat.add(l, 1n+p) == 15n : Nat}) -> Gc.Le(1n+l, 15n):
  L.lin([l, p], L.P{L.C{1n}, L.V{0n}}, L.C{15n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{15n}}], (L.le.eq(Nat.add(l, 1n+p), 15n, sum), Unit{}), {==})

def all.of(+l: Nat, +p: Nat, +sum: {Nat.add(l, p) == 15n : Nat}) -> Gc.Le(l, 15n):
  L.lin([l, p], L.V{0n}, L.C{15n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{15n}}], (L.le.eq(Nat.add(l, p), 15n, sum), Unit{}), {==})

def full.of(+l: Nat, +sum: {Nat.add(l, 0n) == 15n : Nat}) -> {Nat.is_eq(l, 15n) == True{} : Bool}:
  %Equal.sym(Nat, l, 15n, Equal.trans(Nat, l, Nat.add(l, 0n), 15n, Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)), sum)) : {Nat.is_eq(_, 15n) == True{} : Bool}
  {==}

# with the field u at its place there is one place less
def sum.next(+vs: Fl.Val, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +p: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p) == 15n : Nat}) -> {Nat.add(Fl.Val.length(Fl.Val.snoc(vs, u)), p) == 15n : Nat}:
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+Fl.Val.length(vs), snoc.length(vs, u, good)) : {Nat.add(_, p) == 15n : Nat}
  Equal.trans(Nat, 1n+Nat.add(Fl.Val.length(vs), p), Nat.add(Fl.Val.length(vs), 1n+p), 15n, Equal.sym(Nat, Nat.add(Fl.Val.length(vs), 1n+p), 1n+Nat.add(Fl.Val.length(vs), p), K.add.succ(Fl.Val.length(vs), p)), sum)

def total.next(ok: Bool, +vs: Fl.Val, +u: Fl.Val, +rest: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, rest)) == Total(vs, Fl.Fields.ctor(ok, Fl.Val.con{u, rest})) : Maybe<&2, Fl.Val>}:
  match ok:
    case True{}:
      Equal.cong(Fl.Val, Maybe<&2, Fl.Val>, l => Some{l}, Fl.Val.append(Fl.Val.snoc(vs, u), rest), Fl.Val.append(vs, Fl.Val.con{u, rest}), Equal.sym(Fl.Val, Fl.Val.append(vs, Fl.Val.con{u, rest}), Fl.Val.append(Fl.Val.snoc(vs, u), rest), append.snoc(vs, u, rest, good)))
    case False{}:
      {==}

def total.last(+vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Total(vs, Some{Fl.Val.nil{}}) == Some{vs} : Maybe<&2, Fl.Val>}:
  Equal.cong(Fl.Val, Maybe<&2, Fl.Val>, l => Some{l}, Fl.Val.append(vs, Fl.Val.nil{}), vs, append.nil(vs, good))

# the fields end, and the word of the constructor is made
def end.run(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(x, h, k, Total(vs, Some{Fl.Val.nil{}}), b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Total(vs, Some{Fl.Val.nil{}}), Some{vs}, total.last(vs, good)) : Packed(x, h, k, _, b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  Inr{(m, (e, (fields.last(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), some, place.fits(x, fine, h, live0, room), h1), (fl, (good, some)))))}

# r gives the label, with no fields: they are those of no constructor
def odd.packed(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, e))} : Nt.Res}) -> Packed(x, h, k, None{}, b, n, r):
  Inr{(m, (e, (eq, filled.none(x, h, m, e, vs, fl))))}

def made.full(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +lo: Nat, +hi: Nat, +b: Nat, +t: Nt.Wd, +sum: {Nat.add(Fl.Val.length(vs), 0n) == 15n : Nat}, +o: Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi)) ->
  Packed(x, h, k, None{}, b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (d, (j, (wa, (wb, (et, _))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, et) : Packed(x, h, k, None{}, b, n, Fields(x, n, _, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  odd.packed(n, x, fine, h, live0, room, k, m, e, vs, good, fl, b, Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), fields.full(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), {==}, full.of(Fl.Val.length(vs), sum)))

def chain.none(h: Ss.Here, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, ln: LinksAt(h, Fl.Val.chain(Fl.Val.nil{}), t, m, lo, hi)) -> {t == Nt.Wd.lab{Unit.name()} : Nt.Wd}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      ln

# LAW: the fields of the pairs go to their places, when there are places for them
def made.run(rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(16n, Here.hp(h)), lo), +up: Gc.Le(hi, End(h)), +t: Nt.Wd, +ln: LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  match rest p:
    case Fl.Val.nil{} +p0:
      +et = chain.none(h, t, m, lo, hi, ln)
      %Equal.sym(Bool, Nat.is_le(0n, p0), True{}, K.le.of_zero(p0)) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, Fl.Val.nil{})), p0, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
      end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, all.of(Fl.Val.length(vs), p0, sum), p0, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))
    case Fl.Val.con{+u, +r2} 0n:
      made.full(n, x, fine, h, live0, room, k, m, e, vs, good, fl, u, r2, lo, hi, 0n, t, sum, links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln))
    case Fl.Val.con{+u, +r2} 1n+(+p2):
      +ok = Nat.is_le(Fl.Val.length(r2), p2)
      %total.next(ok, vs, u, r2, good) : Packed(x, h, k, _, 1n+p2, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
      +one = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr)), {==})
      made.step(n, x, fine, h, live0, room, k, m, e, vs, good, few.of(Fl.Val.length(vs), p2, sum), fl, u, r2, Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr), lo, hi, low, up, p2, Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2)), t, links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln),
        +q => +m2 => +t2 => +ln2 => +fl2 => made.run(r2, p2, q, x, fine, h, live0, room, k, m2, e, Fl.Val.snoc(vs, u), snoc.good(vs, u, good, one), fl2, sum.next(vs, u, good, p2, sum), Rk.field.rest(u, r2, gr), lo, hi, low, up, t2, ln2))
    case Fl.Val.lab{+k0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.lab{k0}), p), Fl.Val.lab{k0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.rfl{} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.rfl{}), p), Fl.Val.rfl{})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.opq{} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.opq{}), p), Fl.Val.opq{})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.tup{+q0, +a0, +b0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.tup{q0, a0, b0}), p), Fl.Val.tup{q0, a0, b0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.ctor{+k0, +vs0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.ctor{k0, vs0}), p), Fl.Val.ctor{k0, vs0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.nat{+n0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.nat{n0}), p), Fl.Val.nat{n0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.u32{+u0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.u32{u0}), p), Fl.Val.u32{u0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.word{+n0, +w0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.word{n0, w0}), p), Fl.Val.word{n0, w0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.odd{+k0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.odd{k0}), p), Fl.Val.odd{k0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.fun{+f0, +vs0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.fun{f0, vs0}), p), Fl.Val.fun{f0, vs0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.exp{+f0, +vs0} _:
      K.ff(Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.exp{f0, vs0}), p), Fl.Val.exp{f0, vs0})), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)

# A constructor in place of pairs
# -------------------------------

def words.less(l: Nat, b: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, le: Gc.Le(l, b), +e: {Hp.Mem.words(b, n, a) == Hp.Mem.words(b, m, a) : List<&2, Nt.Wd>}) -> {Hp.Mem.words(l, n, a) == Hp.Mem.words(l, m, a) : List<&2, Nt.Wd>}:
  match l b:
    case 0n _:
      {==}
    case 1n+(+l1) 0n:
      K.ff({Hp.Mem.words(1n+l1, n, a) == Hp.Mem.words(1n+l1, m, a) : List<&2, Nt.Wd>}, le)
    case 1n+(+l1) 1n+(+b1):
      +rest = words.less(l1, b1, m, n, 1n+a, le, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Wds.rest(ws), Hp.Mem.words(1n+b1, n, a), Hp.Mem.words(1n+b1, m, a), e))
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Wds.first(ws), Hp.Mem.words(1n+b1, n, a), Hp.Mem.words(1n+b1, m, a), e)) : {Con{_, Hp.Mem.words(l1, n, 1n+a)} == Hp.Mem.words(1n+l1, m, a) : List<&2, Nt.Wd>}
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Con{Nt.Mem.get(m, a), ws}, Hp.Mem.words(l1, n, 1n+a), Hp.Mem.words(l1, m, 1n+a), rest)

# the steps that p fields more can take, with one call of Rt.split
def Bound(+x: Ss.Fix, +p: Nat) -> Nat:
  Nat.add(17n, Nat.add(p, Ss.Far(x)))

# the words of a new cell p are kept, wherever it went
def spot.words(small: Bool, +a: Nat, +k: Nat, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -new2: List<&2, Gc.Spot>, -old2: List<&2, Gc.Spot>,
  keeps: Ah.Keeps(m, Hp.New.add(small, Gc.Spot{a, k}, new), Hp.Old.add(small, Gc.Spot{a, k}, old), n, new2, old2)) -> {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  match small keeps:
    case True{} Tuple{Tuple{Tuple{w, _}, _}, _}:
      w
    case False{} Tuple{Tuple{_, Tuple{Tuple{w, _}, _}}, _}:
      w

def add.keeps(small: Bool, +p: Gc.Spot, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) -> Ah.Keeps(m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old)):
  match small:
    case True{}:
      ((Hk.same.refl(new, m), (Hk.same.refl(old, m), (([p], {==}), (Hk.more.refl(old), {==})))), Ah.grows.refl(m))
    case False{}:
      ((Hk.same.refl(new, m), (Hk.same.refl(old, m), (Hk.more.refl(new), (([p], {==}), {==})))), Ah.grows.refl(m))

def Res.mem(r: Nt.Res) -> List<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}:
      m
    case _:
      Nil{}

def Res.is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def Here.top(h: Ss.Here) -> Nat:
  Nat.add(16n, Here.hp(h))

# r gives the pairs of the constructor k2 of vs2, past the 16 words; the fields vs stay there
def Gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(LinksAt(h, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, m2, Here.top(h), e2), Gc.Le(e2, End(h)))))))))

# the sums. s: the spare words
def past.le(+hc: Nat, +hp: Nat, +lim: Nat, +s: Nat, +up: Gc.Le(hc, Nat.add(32n, Nat.add(16n, hp))), +room: Gc.Le(Nat.add(16n, hp), lim), +some: Gc.Le(32n, s)) -> Gc.Le(hc, Nat.add(s, lim)):
  L.lin([hc, hp, lim, s], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, [L.F{L.V{0n}, L.P{L.C{32n}, L.P{L.C{16n}, L.V{1n}}}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}, L.F{L.C{32n}, L.V{3n}}], (up, (room, (some, Unit{}))), {==})

def fits.le(+hp: Nat, +lim: Nat, +s: Nat, +room: Gc.Le(Nat.add(16n, hp), lim), +some: Gc.Le(32n, s)) -> Gc.Le(Nat.add(32n, Nat.add(16n, hp)), Nat.add(s, lim)):
  L.lin([hp, lim, s], L.P{L.C{32n}, L.P{L.C{16n}, L.V{0n}}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.C{16n}, L.V{0n}}, L.V{1n}}, L.F{L.C{32n}, L.V{2n}}], (room, (some, Unit{})), {==})

def top.le(+hp: Nat, +lim: Nat, +s: Nat, +room: Gc.Le(Nat.add(16n, hp), lim)) -> Gc.Le(Nat.add(16n, hp), Nat.add(s, lim)):
  L.lin([hp, lim, s], L.P{L.C{16n}, L.V{0n}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.C{16n}, L.V{0n}}, L.V{1n}}], (room, Unit{}), {==})

def spare.of(+y: Rt.Layout, layout: Gc.Layout.fine(y)) -> Gc.Le(32n, Rt.Layout.spare(y)):
  (_, (h, _)) = layout
  h

def State.mem(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{m, _, _, _, _}:
      m

def Res.state(r: Nt.Res) -> List<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, s}:
      State.mem(s)
    case _:
      Nil{}

def mem.of(+m: List<&2, Nt.Wd>, r: Gc.Regs, g: Hp.Eng) -> {State.mem(Hp.State.of(m, r, g)) == m : List<&2, Nt.Wd>}:
  match r g:
    case Gc.Regs{_, _, _, _, _, _, _, _} Hp.Eng{_, _, _}:
      {==}

# two results of one run have the same memory
def mem.same(+r0: Nt.Res, +t: Nt.Wd, +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +e1: {r0 == Nt.Res.ret{t, Hp.State.of(mc, rc, gc)} : Nt.Res}, +t2: Nt.Wd, +md: List<&2, Nt.Wd>, +rd: Gc.Regs, +gd: Hp.Eng, +e2: {r0 == Nt.Res.ret{t2, Hp.State.of(md, rd, gd)} : Nt.Res}) -> {md == mc : List<&2, Nt.Wd>}:
  +one = {Nt.Res.ret{t, Hp.State.of(mc, rc, gc)} : Nt.Res}
  +two = {Nt.Res.ret{t2, Hp.State.of(md, rd, gd)} : Nt.Res}
  Equal.trans(List<&2, Nt.Wd>, md, Res.state(two), mc, Equal.sym(List<&2, Nt.Wd>, Res.state(two), md, mem.of(md, rd, gd)),
    Equal.trans(List<&2, Nt.Wd>, Res.state(two), Res.state(one), mc, Equal.cong(Nt.Res, List<&2, Nt.Wd>, r => Res.state(r), two, one, Equal.trans(Nt.Res, two, r0, one, Equal.sym(Nt.Res, r0, two, e2), e1)), mem.of(mc, rc, gc)))

def fits.at(+y: Rt.Layout, r: Gc.Regs, +room: Gc.Regs.room(r, 16n), +some: Gc.Le(32n, Rt.Layout.spare(y))) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))))), Hp.Regs.most(y, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))))):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      fits.le(hp, lim, Rt.Layout.spare(y), room, some)

def state.at(+t: Nt.Wd, +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +r2: Gc.Regs, +g: Hp.Eng, er: {rc == r2 : Gc.Regs}, eg: {gc == g : Hp.Eng}) -> {Nt.Res.ret{t, Hp.State.of(mc, rc, gc)} == Nt.Res.ret{t, Hp.State.of(mc, r2, g)} : Nt.Res}:
  %er : {Nt.Res.ret{t, Hp.State.of(mc, rc, gc)} == Nt.Res.ret{t, Hp.State.of(mc, _, g)} : Nt.Res}
  %eg : {Nt.Res.ret{t, Hp.State.of(mc, rc, gc)} == Nt.Res.ret{t, Hp.State.of(mc, rc, _)} : Nt.Res}
  {==}

# where the next free address is after Rt.split
def hp.last(+r: Gc.Regs, +a: Nat, +b: Nat, +rc: Gc.Regs, er: {rc == Hp.Regs.at(Hp.Regs.at(r, a), b) : Gc.Regs}) -> {rc == Hp.Regs.at(r, Gc.Regs.hp(rc)) : Gc.Regs}:
  %Equal.sym(Gc.Regs, rc, Hp.Regs.at(Hp.Regs.at(r, a), b), er) : {_ == Hp.Regs.at(r, Gc.Regs.hp(_)) : Gc.Regs}
  %Equal.sym(Nat, Gc.Regs.hp(Hp.Regs.at(Hp.Regs.at(r, a), b)), b, Rk.at.hp(Hp.Regs.at(r, a), b)) : {Hp.Regs.at(Hp.Regs.at(r, a), b) == Hp.Regs.at(r, _) : Gc.Regs}
  Rk.at.twice(r, a, b)

def gone.pair(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m: List<&2, Nt.Wd>, +keeps0: Ah.Keeps(m0, new, old, m, new, old), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res,
  +t: Nt.Wd, c: Ss.Here, +e1: {r0 == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, +ln1: Rl.Linked(Ss.Fix{y, q, max, st, ps}, 0n, Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, c, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t),
  +t2: Nt.Wd, d: Ss.Here, +e2: {r0 == Nt.Res.ret{t2, Ss.Here.state(d)} : Nt.Res}, +ln2: Rl.Linked(Ss.Fix{y, q, max, st, ps}, 0n, Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old)}, d, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t2)) -> Gone(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c ln1 d ln2:
    case Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{+low, +nd}, Tuple{_, +links}}}} Ss.Here{+md, +rd, +gd, +nn, +od} Tuple{_, Tuple{Tuple{+kb, _}, _}}:
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +top = Nat.add(16n, Gc.Regs.hp(r))
      +e4 = hp.last(r, top, b, rc, er)
      +low2 = {(%Rk.at.hp(r, top) : Gc.Le(_, hc); low) : Gc.Le(top, hc)}
      +nd2 = {(%Rk.at.hp(r, top) : Gc.Le(hc, Nat.add(32n, _)); nd) : Gc.Le(hc, Nat.add(32n, top))}
      +most = {past.le(hc, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), nd2, room.of(r, room), spare.of(y, layout)) : Gc.Le(hc, Hp.Regs.most(y, r))}
      +live3 = Hp.up(y, layout, q, max, r, g, new, old, live0, hc, K.le.trans(hp, top, hc, L.le.up(16n, hp), low2), most)
      +kn = Rl.keeps.narrow(m, new, old, mc, nc, oc, ka)
      +w16 = {(%mem.same(r0, t, mc, rc, gc, e1, t2, md, rd, gd, e2) : {Hp.Mem.words(16n, _, hp) == Hp.Mem.words(16n, m, hp) : List<&2, Nt.Wd>}; spot.words(Hp.Regs.is_small(y, r), hp, 16n, new, old, m, md, nn, od, kb)) : {Hp.Mem.words(16n, mc, hp) == Hp.Mem.words(16n, m, hp) : List<&2, Nt.Wd>}}
      +same = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(vs, True{})), Fl.Val.length(vs), tree.count(vs, good)) : {Hp.Mem.words(_, mc, hp) == Hp.Mem.words(_, m, hp) : List<&2, Nt.Wd>}; words.less(Fl.Val.length(vs), 16n, m, mc, hp, K.le.succ(Fl.Val.length(vs), 15n, few), w16)) : {Hp.Mem.words(Gc.Tree.count(Re.Val.tree(vs, True{})), mc, hp) == Hp.Mem.words(Gc.Tree.count(Re.Val.tree(vs, True{})), m, hp) : List<&2, Nt.Wd>}}
      +end = L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live0)))
      Inr{(t, (mc, (hc, (Equal.trans(Nt.Res, r0, Nt.Res.ret{t, Hp.State.of(mc, rc, gc)}, Nt.Res.ret{t, Hp.State.of(mc, Hp.Regs.at(r, hc), g)}, e1, state.at(t, mc, rc, gc, Hp.Regs.at(r, hc), g, e4, eg)),
        ((Sh.live.in(y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, Sh.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (Ah.keeps.trans(m0, new, old, m, new, old, mc, new, old, keeps0, kn), Ah.keep.list(Re.Val.tree(vs, True{}), m, new, old, mc, new, old, kn, hp, same, hl))),
          ((%Rk.at.hp(r, top) : Rl.Links(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, mc, new, old, _, hc); links), (%Gr.live.pages(y, q, max, r, g, new, old, live0) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Gc.Regs.end(r), most, end))))))))}

def gone.at(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m: List<&2, Nt.Wd>, +keeps0: Ah.Keeps(m0, new, old, m, new, old), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res,
  c1: Rs.Chained(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0), c2: Rs.Chained(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old)}, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0)) -> Gone(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c1 c2:
    case Inl{s} _:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+c, Tuple{+e1, +ln1}}}} Inl{Tuple{e2, _}}:
      K.ft(Gone(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0), Equal.trans(Bool, True{}, Res.is_ret(r0), False{}, Equal.sym(Bool, Res.is_ret(r0), True{}, Equal.cong(Nt.Res, Bool, r => Res.is_ret(r), r0, Nt.Res.ret{t, Ss.Here.state(c)}, e1)), Equal.cong(Nt.Res, Bool, r => Res.is_ret(r), r0, Nt.Res.more{}, e2)))
    case Inr{Tuple{+t, Tuple{+c, Tuple{+e1, +ln1}}}} Inr{Tuple{+t2, Tuple{+d, Tuple{+e2, +ln2}}}}:
      gone.pair(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m, keeps0, vs, good, few, hl, k2, vs2, n, r0, t, c, e1, ln1, t2, d, e2, ln2)

# A pair
# ------

def filled.live(-x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Ss.Here.live(x, At(h, m, e)):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, _}:
      a

def holds.same(h: Ss.Here, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +e: Nat, +z: Gc.Tree, +w: Nt.Wd, +same: Same(h, m, n), +hw: Ss.Here.holds(At(h, m, e), z, w)) -> Ss.Here.holds(At(h, n, e), z, w):
  match h:
    case Ss.Here{_, _, _, +new, +old}:
      Ah.keep(z, m, new, old, n, new, old, same, w, hw)

# the second component comes after the first one went to its place
def pair.last(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), v),
  +st: {Nt.State.store(Ss.Here.state(At(h, m, Here.top(h))), Nat.add(Fl.Val.length(vs), Here.hp(h)), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h)))} : Maybe<&2, Nt.State>}, +fl2: Filled(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h), Fl.Val.snoc(vs, u)), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h))), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h)), Re.Tree.of(b), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (+t2, (ld2, +h2)) = o
  round.go(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, few, u, t, v, ld, st, t2, data.word(u, v, tu, gu, Sv.tree.word(Re.Tree.of(u), At(h, m, Here.top(h)), v, Sp.tree.value(u), hv)), ld2, bd, c, way, +q => ih(q, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), t2, h2, fl2))

def pair.first.go(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), v), +fi: Fill(x, h, m, Here.top(h), vs, u, v), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (st, (fl2, same)) = fi
  +ls = {Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]} : List<&2, Nt.Wd>}
  +c2 = At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h))
  pair.last(n, x, fine, h, live0, room, k, m, vs, good, few, q0, u, b, tu, gu, t, v, ld, hv, st, fl2, bd, c, way,
    Sh.load(x, fine, c2, filled.live(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, holds.same(h, m, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h))), Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls, Rk.exp.loc(c2, 0n, ls, t, {==})), ih)

def pair.open(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (+v, (ld, +hv)) = o
  pair.first.go(n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way, v, ld, hv, fill(x, fine, h, live0, room, m, Here.top(h), vs, good, few, u, v, hv, fl), ih)

def pair.step(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.take(), Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) ->
  Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  +ls = {Con{t, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]} : List<&2, Nt.Wd>}
  pair.open(n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way,
    Sh.load(x, fine, At(h, m, Here.top(h)), filled.live(x, h, m, Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, Rk.exp.loc(At(h, m, Here.top(h)), 0n, ls, t, {==})), ih)

# A constructor
# -------------

def back.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +t2: Nt.Wd) -> {Runs(x, 1n+n, Fields.back(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, t2], c) == Fields(x, n, t2, a, i, k, d, c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, t2] : List<&2, Nt.Wd>}
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, Con{Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, i, k, d), Rk.exps.con(c, Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}, ls, t2, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Flag(d)}, Con{Nt.Wd.num{0n}, Nil{}}}}}}, Rk.exp.loc(c, 6n, ls, t2, {==}), Rk.exps.con(c, Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}, ls, Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Flag(d)}, Con{Nt.Wd.num{0n}, Nil{}}}}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exps.con(c, Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}, ls, Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Flag(d)}, Con{Nt.Wd.num{0n}, Nil{}}}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exps.con(c, Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}, ls, Nt.Wd.lab{k}, Con{Nt.Wd.num{Flag(d)}, Con{Nt.Wd.num{0n}, Nil{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exps.con(c, Rt.L(4n), Con{Rt.L(5n), Nil{}}, ls, Nt.Wd.num{Flag(d)}, Con{Nt.Wd.num{0n}, Nil{}}, Rk.exp.loc(c, 4n, ls, Nt.Wd.num{Flag(d)}, {==}), Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{0n}, {==}), Rk.exps.nil(c, ls))))))))

# the rest of the code after a call that gives r
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Nt.Ins.run(n, Fields.back(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def call.run(+q: Nat, +x: Ss.Fix, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +r: Nt.Res, e: {Rs.Split(x, q, t, c) == r : Nt.Res}) -> {Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, a, i, k, d), c) == After(x, 1n+q, Args(t, a, i, k, d), r) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.call(q, Sl.Rt.split(), [Rt.L(0n)], Fields.back(), ls, Ss.Here.state(c), Ss.Fix.fs(x), [t], r, Rk.exps.con(c, Rt.L(0n), Nil{}, ls, t, Nil{}, Rk.exp.loc(c, 0n, ls, t, {==}), Rk.exps.nil(c, ls)), e)

# the sums for the steps
def steps.more(+x: Ss.Fix, +q: Nat, +p: Nat, lt: Gc.Lt(q, Rs.Split.steps(x))) -> Gc.Lt(1n+q, Bound(x, p)):
  K.lt.le.lt(1n+q, 1n+Rs.Split.steps(x), Bound(x, p), lt, K.le.mono(17n, Ss.Far(x), Nat.add(p, Ss.Far(x)), L.le.up(p, Ss.Far(x))))

def steps.le(+x: Ss.Fix, +p: Nat) -> Gc.Le(2n+p, Bound(x, 1n+p)):
  K.le.mono(2n, p, Nat.add(16n, Nat.add(p, Ss.Far(x))), K.le.trans(p, Nat.add(p, Ss.Far(x)), Nat.add(16n, Nat.add(p, Ss.Far(x))), K.le.add(p, Ss.Far(x)), L.le.up(16n, Nat.add(p, Ss.Far(x)))))

def ctor.after(+q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +some: Gc.Le(Fl.Val.length(vs), 15n), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +g2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +t: Nt.Wd, +way: {Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  gone: Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), q, Rs.Split(x, q, t, At(h, m, Here.top(h))))) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 1n+p2), 1n+q, Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match gone:
    case Inl{Tuple{+e, lt}}:
      Inl{(Equal.trans(Nt.Res, Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Nt.Res.more{}, way, call.run(q, x, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Nt.Res.more{}, e)), steps.more(x, q, 1n+p2, lt))}
    case Inr{Tuple{+t2, Tuple{+m2, Tuple{+e2, Tuple{+e, Tuple{+fl2, Tuple{+links, up}}}}}}}:
      +r = {Nt.Res.ret{t2, Ss.Here.state(At(h, m2, e2))} : Nt.Res}
      +next = Fields(x, q, t2, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m2, e2))
      +one = {Equal.trans(Nt.Res, Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), next, way, Equal.trans(Nt.Res, Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), After(x, 1n+q, Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r), next,
        call.run(q, x, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), r, e), back.run(x, q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m2, e2), t2))) : {Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == next : Nt.Res}}
      packed.more(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 2n+p2, Bound(x, 1n+p2), steps.le(x, p2), 1n+q, Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), packed.step(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 1n+p2, q, Fields(x, 1n+q, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), next, one,
        made.run(Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g2, Here.top(h), e2, K.le.refl(Here.top(h)), up, t2, links)))

# The rest of a list of fields
# ----------------------------

def quan.ctor(n: Nat, +q: Bk.Quan, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Sv.Ad) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.Ctor.tree(n, k, d, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+n1):
      Sv.either(w => {Nt.Test.run(Nt.Test.pair{q}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+n1)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+n1}, d, Sv.Ad.a(a)}, {==}, +b => +s => +j => {==})

def quan.fun(n: Nat, +q: Bk.Quan, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def quan.exp(n: Nat, +q: Bk.Quan, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a value that is no pair has no quantity
def quan.no(v: Fl.Val, +q: Bk.Quan, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), other: {Ss.Is.pair(v) == False{} : Bool}) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +x, +z}:
      K.ft({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(Fl.Val.tup{q0, x, z}, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, other)
    case Fl.Val.ctor{+k, +vs}:
      quan.ctor(Fl.Val.length(vs), q, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(Fl.Val.odd{k}, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      quan.fun(Fl.Val.length(vs), q, f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.exp{+f, +vs}:
      quan.exp(Fl.Val.length(vs), q, f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(Fl.Val.nil{}, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(Fl.Val.con{x, z}, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)

def Is.some(c: Maybe<&2, Fl.View>) -> Bool:
  match c:
    case Some{_}:
      True{}
    case None{}:
      False{}

# a constructor has a view, and no other term has one
def ctor.view(v: Fl.Val, term: Ss.T(Fl.Val.is_term(v))) -> {Sv.Is.ctor(v) == Is.some(Fl.Val.view(v)) : Bool}:
  match v:
    case Fl.Val.lab{+k0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +a0, +b0}:
      {==}
    case Fl.Val.ctor{+k0, +vs0}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k0}:
      K.ff({Sv.Is.ctor(Fl.Val.odd{k0}) == Is.some(Fl.Val.view(Fl.Val.odd{k0})) : Bool}, term)
    case Fl.Val.fun{+f0, +vs0}:
      {==}
    case Fl.Val.exp{+f0, +vs0}:
      {==}
    case Fl.Val.nil{}:
      K.ff({Sv.Is.ctor(Fl.Val.nil{}) == Is.some(Fl.Val.view(Fl.Val.nil{})) : Bool}, term)
    case Fl.Val.con{+a0, +b0}:
      K.ff({Sv.Is.ctor(Fl.Val.con{a0, b0}) == Is.some(Fl.Val.view(Fl.Val.con{a0, b0})) : Bool}, term)

# the fields of a value that is no pair and no label are those of its constructor
def fields.view(p: Nat, v: Fl.Val, label: {Sv.Is.label(v) == False{} : Bool}, other: {Ss.Is.pair(v) == False{} : Bool}) -> {Fl.Val.fields(p, v) == Fl.Fields.view(Fl.Val.view(v), p) : Maybe<&2, Fl.Val>}:
  match p v:
    case 0n Fl.Val.lab{+k0}:
      K.ft({Fl.Val.fields(0n, Fl.Val.lab{k0}) == Fl.Fields.view(Fl.Val.view(Fl.Val.lab{k0}), 0n) : Maybe<&2, Fl.Val>}, label)
    case 0n Fl.Val.rfl{}:
      {==}
    case 0n Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      K.ft({Fl.Val.fields(0n, Fl.Val.tup{q0, a0, b0}) == Fl.Fields.view(Fl.Val.view(Fl.Val.tup{q0, a0, b0}), 0n) : Maybe<&2, Fl.Val>}, other)
    case 0n Fl.Val.ctor{+k0, +vs0}:
      {==}
    case 0n Fl.Val.nat{+n0}:
      {==}
    case 0n Fl.Val.u32{+u0}:
      {==}
    case 0n Fl.Val.word{+n0, +w0}:
      {==}
    case 0n Fl.Val.odd{+k0}:
      {==}
    case 0n Fl.Val.fun{+f0, +vs0}:
      {==}
    case 0n Fl.Val.exp{+f0, +vs0}:
      {==}
    case 0n Fl.Val.nil{}:
      {==}
    case 0n Fl.Val.con{+a0, +b0}:
      {==}
    case 1n+(+p1) Fl.Val.lab{+k0}:
      K.ft({Fl.Val.fields(1n+p1, Fl.Val.lab{k0}) == Fl.Fields.view(Fl.Val.view(Fl.Val.lab{k0}), 1n+p1) : Maybe<&2, Fl.Val>}, label)
    case 1n+(+p1) Fl.Val.rfl{}:
      {==}
    case 1n+(+p1) Fl.Val.opq{}:
      {==}
    case 1n+(+p1) Fl.Val.tup{+q0, +a0, +b0}:
      K.ft({Fl.Val.fields(1n+p1, Fl.Val.tup{q0, a0, b0}) == Fl.Fields.view(Fl.Val.view(Fl.Val.tup{q0, a0, b0}), 1n+p1) : Maybe<&2, Fl.Val>}, other)
    case 1n+(+p1) Fl.Val.ctor{+k0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.nat{+n0}:
      {==}
    case 1n+(+p1) Fl.Val.u32{+u0}:
      {==}
    case 1n+(+p1) Fl.Val.word{+n0, +w0}:
      {==}
    case 1n+(+p1) Fl.Val.odd{+k0}:
      {==}
    case 1n+(+p1) Fl.Val.fun{+f0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.exp{+f0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.nil{}:
      {==}
    case 1n+(+p1) Fl.Val.con{+a0, +b0}:
      {==}

def lt.is(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Nat.is_le(1n+a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+b1):
      Equal.sym(Bool, Nat.is_le(0n, b1), True{}, K.le.of_zero(b1))
    case 1n+(+a1) 0n:
      {==}
    case 1n+(+a1) 1n+(+b1):
      lt.is(a1, b1)

def lt.zero(a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def says.some(+x: Ss.Fix, +h: Ss.Here, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r: Nt.Res, +c: Maybe<&2, Fl.View>, ev: {c == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, s: Rs.Says(x, h, c, n, r)) -> Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r):
  %ev : Rs.Says(x, h, _, n, r)
  s

# a run does not see where the cells are
def split.cells(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>) -> {Rs.Split(x, n, w, Ss.Here{m, r, g, new2, old2}) == Rs.Split(x, n, w, Ss.Here{m, r, g, new, old}) : Nt.Res}:
  {==}

def split.top(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) -> {Rs.Split(x, n, w, At(Ss.Here{m0, r, g, new, old}, m, Here.top(Ss.Here{m0, r, g, new, old}))) == Rs.Split(x, n, w, Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}) : Nt.Res}:
  {==}

def says.same(+x: Ss.Fix, +h: Ss.Here, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r: Nt.Res, +r2: Nt.Res, e: {r == r2 : Nt.Res}, s: Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r)) -> Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r2):
  %e : Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, _)
  s

# Rt.split makes the pairs of the constructor v
def gone.run(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Here.top(h), vs), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +n: Nat) ->
  Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), n, Rs.Split(x, n, Sv.Val.word(v, a), At(h, m, Here.top(h)))):
  match x fine h fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, +named} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+l1, Tuple{+keeps, +hl}}:
      +w = Sv.Val.word(v, a)
      +flats = Sh.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, l1)
      +top = Nat.add(16n, Gc.Regs.hp(r))
      +lv = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +rm = room.of(r, room)
      +le = {top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), rm) : Gc.Le(top, Hp.Regs.most(y, r))}
      +fits = fits.at(y, r, room, spare.of(y, layout))
      +x1 = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h1 = {Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old} : Ss.Here}
      +h2 = {Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old)} : Ss.Here}
      +one = says.some(x1, h1, k2, vs2, n, Rs.Split(x1, n, Sv.Val.word(v, a), h1), Fl.Val.view(v), ev,
        Rs.split.value(v, a, x1, (layout, named), n, h1, Sh.live.in(y, q, max, st, ps, m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, Hp.up(y, layout, q, max, r, g, new, old, lv, top, L.le.up(16n, Gc.Regs.hp(r)), le), flats), fits, term, gv, other, hw))
      +two = says.same(x1, h2, k2, vs2, n, Rs.Split(x1, n, Sv.Val.word(v, a), h2), Rs.Split(x1, n, Sv.Val.word(v, a), h1), split.cells(x1, n, Sv.Val.word(v, a), m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old)), says.some(x1, h2, k2, vs2, n, Rs.Split(x1, n, Sv.Val.word(v, a), h2), Fl.Val.view(v), ev,
        Rs.split.value(v, a, x1, (layout, named), n, h2, Sh.live.in(y, q, max, st, ps, m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old), Hp.up.cell(y, layout, q, max, r, g, new, old, lv, 16n, {==}, top, K.le.refl(top), le), flats), fits, term, gv, other,
          Ah.keep(Re.Tree.of(v), m, new, old, m, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, old), add.keeps(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 16n}, new, old, m), w, hw))))
      %Equal.sym(Nt.Res, Rs.Split(x1, n, Sv.Val.word(v, a), At(Ss.Here{m0, r, g, new, old}, m, Here.top(Ss.Here{m0, r, g, new, old}))), Rs.Split(x1, n, Sv.Val.word(v, a), h1), split.top(x1, n, Sv.Val.word(v, a), m0, r, g, new, old, m)) : Gone(x1, Ss.Here{m0, r, g, new, old}, vs, k2, vs2, Rs.Split.steps(x1), n, _)
      gone.at(y, layout, q, max, st, ps, m0, r, g, new, old, lv, room, m, keeps, vs, good, few, hl, k2, vs2, n, Rs.Split(x1, n, Sv.Val.word(v, a), h1), one, two)

def lab.no(v: Fl.Val, -j: List<&2, Word(8n)>, label: {Sv.Is.label(v) == False{} : Bool}) -> {Sv.Is.lab(v, j) == False{} : Bool}:
  match v:
    case Fl.Val.lab{+k0}:
      K.ft({Sv.Is.lab(Fl.Val.lab{k0}, j) == False{} : Bool}, label)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +a0, +b0}:
      {==}
    case Fl.Val.ctor{+k0, +vs0}:
      {==}
    case Fl.Val.nat{+n0}:
      {==}
    case Fl.Val.u32{+u0}:
      {==}
    case Fl.Val.word{+n0, +w0}:
      {==}
    case Fl.Val.odd{+k0}:
      {==}
    case Fl.Val.fun{+f0, +vs0}:
      {==}
    case Fl.Val.exp{+f0, +vs0}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a0, +b0}:
      {==}

def ctor.run(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>},
  way: {Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}, Args(Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match n way:
    case 0n w0:
      Inl{(w0, {==})}
    case 1n+(+q) +w1:
      +some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), few.of(Fl.Val.length(vs), p2, sum))
      ctor.after(q, x, fine, h, live0, room, k, m, vs, good, some, k2, vs2, (%ev : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)), p2, sum, Sv.Val.word(v, a), w1, gone.run(x, fine, h, live0, room, m, vs, good, some, fl, v, a, term, gv, other, hw, k2, vs2, ev, q))

def other.more(c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}, +h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h5: {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{Is.some(c)} : Maybe<&2, Bool>}) -> Packed(x, h, k, Total(vs, Fl.Fields.view(c, 1n+p2)), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match c h5:
    case None{} g5:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p2), Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p2, sum)), quan.no(v, Bk.Quan.Q1{}, a, term, other), quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))
    case Some{Fl.View{+k2, +vs2}} g5:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      ctor.run(n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k2, vs2, ev, fields.ctor(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p2, sum)), quan.no(v, Bk.Quan.Q1{}, a, term, other), quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))

def other.at(p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(x, h, k, Total(vs, Fl.Fields.view(c, p)), Bound(x, p), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match p c:
    case 0n Some{Fl.View{+k2, +vs2}}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Unit.name()), False{}, lab.no(v, Unit.name(), label)))
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, lt.zero(Fl.Val.length(vs2))) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 0n), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, full.of(Fl.Val.length(vs), sum)))
    case 0n None{}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Unit.name()), False{}, lab.no(v, Unit.name(), label)))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Unit.name()), False{}, lab.no(v, Unit.name(), label)))
      +h5 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.ctor(v), Is.some(c1), Equal.trans(Bool, Sv.Is.ctor(v), Is.some(Fl.Val.view(v)), Is.some(c1), ctor.view(v, term), Equal.cong(Maybe<&2, Fl.View>, Bool, o => Is.some(o), Fl.Val.view(v), c1, ev))))
      other.more(c1, n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, ev, h1, h5)

# the label at the end of the pairs
def lab.run(b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Unit.name()) == b : Bool}) -> Packed(x, h, k, Total(vs, Fl.Fields.end(b)), Bound(x, p), n, Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, all.of(Fl.Val.length(vs), p0, sum), Bound(x, p0), Nt.Wd.lab{k0}, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Unit.name()), True{}, e))
    case False{} 0n:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Unit.name()), False{}, e), full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p2), Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Unit.name()), False{}, e), M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

def total.map(m: Maybe<&2, Fl.Val>, +vs: Fl.Val, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Total(Fl.Val.snoc(vs, u), m) == Total(vs, Maybe.map(&2, Fl.Val, Fl.Val, l => Fl.Val.con{u, l}, m)) : Maybe<&2, Fl.Val>}:
  match m:
    case Some{+l}:
      Equal.cong(Fl.Val, Maybe<&2, Fl.Val>, o => Some{o}, Fl.Val.append(Fl.Val.snoc(vs, u), l), Fl.Val.append(vs, Fl.Val.con{u, l}), Equal.sym(Fl.Val, Fl.Val.append(vs, Fl.Val.con{u, l}), Fl.Val.append(Fl.Val.snoc(vs, u), l), append.snoc(vs, u, l, good)))
    case None{}:
      {==}

# the parts of a good pair
def tup.a(+a: Fl.Val, +b: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Re.Place.value{}))) -> Ss.T(Fl.Val.is_term(a)):
  K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))

def tup.b(+a: Fl.Val, +b: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Re.Place.value{}))) -> Ss.T(Fl.Val.is_term(b)):
  K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))

def tup.ga(+a: Fl.Val, +b: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(a, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))

def tup.gb(+a: Fl.Val, +b: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(b, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)

# a word that holds the value v is the word of v at some address
def by.word(+v: Fl.Val, +t: Nt.Wd, +c: Ss.Here, -G: @-w: Nt.Wd -> Data, +e: Hp.Ex(Sv.Ad, j => {t == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}), +hw: Ss.Here.holds(c, Re.Tree.of(v), t), f: @+j: Sv.Ad -> @+hj: Ss.Here.holds(c, Re.Tree.of(v), Sv.Val.word(v, j)) -> G(Sv.Val.word(v, j))) -> G(t):
  (j, et) = e
  %Equal.sym(Nt.Wd, t, Sv.Val.word(v, j), et) : G(_)
  f(j, (%et : Ss.Here.holds(c, Re.Tree.of(v), _); hw))

# LAW: Rt.fields gives the constructor of the fields vs and of those that the pairs of v hold
def fields.at(p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(x, h, k, Total(vs, Fl.Val.fields(p, v)), Bound(x, p), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match p v:
    case 0n Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p1), Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      %total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Bound(x, 1n+p1), n, Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, tup.a(a0, b0, gv), tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), hw, Bound(x, p1), Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        fields.one(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => by.word(b0, t2, At(h, m2, Here.top(h)), w => Packed(x, h, k, Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Bound(x, p1), q, Fields(x, q, w, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), At(h, m2, Here.top(h)))), Sv.tree.word(Re.Tree.of(b0), At(h, m2, Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, k, m2, Fl.Val.snoc(vs, a0), snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), tup.a(a0, b0, gv), tup.ga(a0, b0, gv)), {==})), fl2, sum.next(vs, a0, good, p1, sum), tup.b(a0, b0, gv), tup.gb(a0, b0, gv), hj)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      %total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Bound(x, 1n+p1), n, Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q2{}, a0, b0, tup.a(a0, b0, gv), tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), hw, Bound(x, p1), Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        fields.two(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => by.word(b0, t2, At(h, m2, Here.top(h)), w => Packed(x, h, k, Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Bound(x, p1), q, Fields(x, q, w, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), At(h, m2, Here.top(h)))), Sv.tree.word(Re.Tree.of(b0), At(h, m2, Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, k, m2, Fl.Val.snoc(vs, a0), snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), tup.a(a0, b0, gv), tup.ga(a0, b0, gv)), {==})), fl2, sum.next(vs, a0, good, p1, sum), tup.b(a0, b0, gv), tup.gb(a0, b0, gv), hj)))
    case +p0 Fl.Val.rfl{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.rfl{}), Fl.Fields.view(Fl.Val.view(Fl.Val.rfl{}), p0), fields.view(p0, Fl.Val.rfl{}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.rfl{}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.rfl{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.rfl{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.opq{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.opq{}), Fl.Fields.view(Fl.Val.view(Fl.Val.opq{}), p0), fields.view(p0, Fl.Val.opq{}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.opq{}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.opq{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.opq{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.ctor{k0, vs0}), Fl.Fields.view(Fl.Val.view(Fl.Val.ctor{k0, vs0}), p0), fields.view(p0, Fl.Val.ctor{k0, vs0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.ctor{k0, vs0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.ctor{k0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.ctor{k0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nat{+n0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.nat{n0}), Fl.Fields.view(Fl.Val.view(Fl.Val.nat{n0}), p0), fields.view(p0, Fl.Val.nat{n0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.nat{n0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.nat{n0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.nat{n0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.u32{+u0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.u32{u0}), Fl.Fields.view(Fl.Val.view(Fl.Val.u32{u0}), p0), fields.view(p0, Fl.Val.u32{u0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.u32{u0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.u32{u0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.u32{u0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.word{+n0, +w0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.word{n0, w0}), Fl.Fields.view(Fl.Val.view(Fl.Val.word{n0, w0}), p0), fields.view(p0, Fl.Val.word{n0, w0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.word{n0, w0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.word{n0, w0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.word{n0, w0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.odd{+k0}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, Fl.Val.odd{k0})), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.odd{k0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
    case +p0 Fl.Val.fun{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.fun{f0, vs0}), Fl.Fields.view(Fl.Val.view(Fl.Val.fun{f0, vs0}), p0), fields.view(p0, Fl.Val.fun{f0, vs0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.fun{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.fun{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, Fl.Val.exp{f0, vs0}), Fl.Fields.view(Fl.Val.view(Fl.Val.exp{f0, vs0}), p0), fields.view(p0, Fl.Val.exp{f0, vs0}, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.exp{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.exp{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nil{}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, Fl.Val.nil{})), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.nil{}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
    case +p0 Fl.Val.con{+a0, +b0}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, Fl.Val.con{a0, b0})), Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
