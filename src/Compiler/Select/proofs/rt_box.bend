# selection: Rt.box
# =================
#
# A constructor whose name can also be that of a number gets its cell from a function of
# the runtime: Fun.box, one for each such name.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Native/proofs/special.bend as Sn
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_enter.bend as En
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_env.bend as Se
import ./sim_good.bend as Sg
import ./sim_atoms.bend as Sa
import ./rt_kit.bend as Rk
import ../../../Shared/proofs/split.bend as By

# Names
# -----

# the constructor that Fun.box makes
def Box.name(s: Nt.Special) -> List<&2, Word(8n)>:
  match s:
    case Nt.Special.succ{}:
      Nt.Name.succ()
    case Nt.Special.wcon{}:
      Pg.Program.name.wcon()
    case Nt.Special.u32{}:
      Nt.Name.u32()
    case _:
      Nil{}

def Special.pick(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> Nt.Special:
  Nt.Special.if(a, Nt.Special.zero{}, u => Nt.Special.if(b, Nt.Special.succ{}, u => Nt.Special.if(c, Nt.Special.wnil{}, u => Nt.Special.if(d, Nt.Special.wcon{}, u => Nt.Special.if(e, Nt.Special.u32{}, u => Nt.Special.none{})))))

def box.name(+k: List<&2, Word(8n)>, boxed: Ss.T(Ss.Box.is(Nt.Special.of(k)))) -> {k == Box.name(Nt.Special.of(k)) : List<&2, Word(8n)>}:
  %Equal.sym(Nt.Special, Nt.Special.of(k), Sn.Plain(k), Sn.of.is(k)) : {k == Box.name(_) : List<&2, Word(8n)>}
  {\{True: _ => _ => _ => _ => _ => _ => _ => no => K.ff({k == Nil{} : List<&2, Word(8n)>}, no); \{False: \{True: _ => _ => _ => h => _ => _ => _ => Nm.name.eq(k, Nt.Name.succ(), h); \{False: \{True: _ => _ => _ => _ => _ => no => K.ff({k == Nil{} : List<&2, Word(8n)>}, no); \{False: \{True: _ => _ => h => _ => _ => Nm.name.eq(k, Pg.Program.name.wcon(), h); \{False: \{True: _ => _ => h => _ => Nm.name.eq(k, Nt.Name.u32(), h); \{False: _ => _ => _ => no => K.ff({k == Nil{} : List<&2, Word(8n)>}, no); \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @c2: Bool -> @d2: Bool -> @e2: Bool -> @eb2: {Sd.Name.is_eq(k, Nt.Name.succ()) == b2 : Bool} -> @ed2: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == d2 : Bool} -> @ee2: {Sd.Name.is_eq(k, Nt.Name.u32()) == e2 : Bool} -> @boxed2: Ss.T(Ss.Box.is(Special.pick(a2, b2, c2, d2, e2))) -> {k == Box.name(Special.pick(a2, b2, c2, d2, e2)) : List<&2, Word(8n)>}}(Sd.Name.is_eq(k, Nt.Name.zero()), Sd.Name.is_eq(k, Nt.Name.succ()), Sd.Name.is_eq(k, Pg.Program.name.wnil()), Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(k, Nt.Name.u32()), {==}, {==}, {==}, (%Sn.of.is(k) : Ss.T(Ss.Box.is(_)); boxed))

# The function
# ------------

def box.found(x: Ss.Fix, s: Nt.Special, boxed: Ss.T(Ss.Box.is(s))) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, Box.name(s), Ss.Box.takes(s))} : Maybe<&2, Nt.Fun>}:
  match x s:
    case Ss.Fix{_, _, _, _, _} Nt.Special.succ{}:
      {==}
    case Ss.Fix{_, _, _, _, _} Nt.Special.wcon{}:
      {==}
    case Ss.Fix{_, _, _, _, _} Nt.Special.u32{}:
      {==}
    case Ss.Fix{_, _, _, _, _} Nt.Special.zero{}:
      K.ff({Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, Nil{}, 1n)} : Maybe<&2, Nt.Fun>}, boxed)
    case Ss.Fix{_, _, _, _, _} Nt.Special.wnil{}:
      K.ff({Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, Nil{}, 1n)} : Maybe<&2, Nt.Fun>}, boxed)
    case Ss.Fix{_, _, _, _, _} Nt.Special.none{}:
      K.ff({Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, Nil{}, 1n)} : Maybe<&2, Nt.Fun>}, boxed)

# the numbers of fields
def takes.few(s: Nt.Special) -> Gc.And(Gc.Le(1n, Ss.Box.takes(s)), Gc.Le(Ss.Box.takes(s), 15n)):
  match s:
    case Nt.Special.zero{}:
      ({==}, {==})
    case Nt.Special.succ{}:
      ({==}, {==})
    case Nt.Special.wnil{}:
      ({==}, {==})
    case Nt.Special.wcon{}:
      ({==}, {==})
    case Nt.Special.u32{}:
      ({==}, {==})
    case Nt.Special.none{}:
      ({==}, {==})

# The run
# -------

# the code of the function for n fields, on its n words ws
def box.code(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +lw: {List.length(&2, Nt.Wd, ws) == n : Nat}, +len: {Fl.Val.length(vs) == n : Nat},
  +few: Gc.And(Gc.Le(1n, n), Gc.Le(n, 15n)), +room: Ss.Here.room(h, n), +data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}, +holds: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +p: Nat) ->
  Ss.Gives(x, n, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, n}, Sl.Exp.locs(n, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{n}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  (some, most) = few
  +m = List.length(&2, Nt.Wd, ws)
  +mn = Equal.sym(Nat, m, n, lw)
  %lw : Ss.Gives(x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Nt.Ins.run(p, Nt.Ins.cell{Nt.Cell.ctor{k, _}, Sl.Exp.locs(_, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{_}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x)))
  Rk.cell.last(x, fine, p, Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), m, ws, h, live, ws, Re.Val.tree(vs, True{}), Re.Tree.of(Fl.Val.ctor{k, vs}), {\{Ss.Here: +m2 => +r => +g => _ => _ => (%K.app.nil(Nt.Wd, ws) : {Nt.State.exps(Hp.State.of(m2, r, g), Sl.Exp.locs(List.length(&2, Nt.Wd, ws), 0n, Nil{}), ws) == Some{_} : Maybe<&2, List<&2, Nt.Wd>>}; En.locs.run(ws, 0n, Nil{}, Nil{}, ws, m2, r, g, En.gets.refl(ws), {==})); \{}} : @h2: Ss.Here -> {Nt.State.exps(Ss.Here.state(h2), Sl.Exp.locs(List.length(&2, Nt.Wd, ws), 0n, Nil{}), ws) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}}(h), holds,
    ({==}, ((%mn : Gc.Le(1n, _); some), (%mn : Gc.Le(_, 15n); most))), (%mn : Ss.Here.room(h, _); room),
    (%Equal.trans(Nat, Fl.Val.length(vs), n, m, len, mn) : {Gc.Tree.cell{Nt.Cell.ctor{k, _}, Nt.Cell.is_data(Nt.Cell.ctor{k, _}, ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k, vs}) : Gc.Tree}; %Equal.sym(Bool, Nt.Wd.all_data(ws), Fl.Val.is_data.go(vs, True{}), data) : {Gc.Tree.cell{Nt.Cell.ctor{k, Fl.Val.length(vs)}, _, Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k, vs}) : Gc.Tree}; By.nat(Fl.Val.length(vs), n2 => @some2: Gc.Le(1n, n2) -> {Gc.Tree.cell{Nt.Cell.ctor{k, n2}, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})} == Re.Ctor.tree(n2, k, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})) : Gc.Tree}, some2 => K.ff({Gc.Tree.cell{Nt.Cell.ctor{k, 0n}, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})} == Re.Ctor.tree(0n, k, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})) : Gc.Tree}, some2), _ => some2 => {==})((%Equal.sym(Nat, Fl.Val.length(vs), m, Equal.trans(Nat, Fl.Val.length(vs), n, m, len, mn)) : Gc.Le(1n, _); (%mn : Gc.Le(1n, _); some)))), +w => Se.get.last(ws, w))

# the function that is found under the name s makes the constructor k
def box.fun(+x: Ss.Fix, +k: List<&2, Word(8n)>, +s: Nt.Special, +ek: {k == Box.name(s) : List<&2, Word(8n)>}, +boxed: Ss.T(Ss.Box.is(s))) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, k, Ss.Box.takes(s))} : Maybe<&2, Nt.Fun>}:
  %Equal.sym(List<&2, Word(8n)>, k, Box.name(s), ek) : {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.box(s)}) == Some{Rt.Fun.box(s, _, Ss.Box.takes(s))} : Maybe<&2, Nt.Fun>}
  box.found(x, s, boxed)

def Ss.box(x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n):
  +s = Nt.Special.of(k)
  +m = Ss.Box.takes(s)
  +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), m, Sa.all.length(h, vs, ws, Rk.held.of(vs, good), holds), all)
  %Equal.sym(Nat, Fl.Val.length(vs), m, all) : Ss.Gives(x, _, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Ss.Helper.run(x, n, Sl.Rt.box(s), ws, h))
  Rk.gives.eq(x, m, h, Re.Tree.of(Fl.Val.ctor{k, vs}), Ss.Helper.run(x, n, Sl.Rt.box(s), ws, h), Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.box(s)}, m, Nt.Ins.cell{Nt.Cell.ctor{k, m}, Sl.Exp.locs(m, 0n, Nil{}), Nt.Ins.ret{Nt.Exp.loc{m}}}, ws, Ss.Here.state(h), Ss.Fix.fs(x), box.fun(x, k, s, box.name(k, boxed), boxed),
      (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), m, lw) : Ss.T(Nat.is_eq(m, _)); K.eq.refl(m))),
    box.code(x, fine, h, live, k, vs, ws, m, lw, all, takes.few(s), (%all : Ss.Here.room(h, _); room), Sa.all.data(h, vs, ws, good, holds), holds, n))
