# selection: Rt.norm
# ==================
#
# A pair that holds a label and the pairs of some fields, as a constructor (law norm).
# Rt.fields fills the cell (rt_fields.bend); here is the code around it, and the new cell.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_size.bend as Gz
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf

# The new cell
# ------------

def top.live(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n)) -> Hp.Live(y, q, max, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old):
  Hp.up(y, layout, q, max, r, g, new, old, live0, Nat.add(16n, Gc.Regs.hp(r)), L.le.up(16n, Gc.Regs.hp(r)), Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room)))

# a result that is no pointer: the heap has no new cell
def flat.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +keeps: Hp.Keeps(m0, new, old, m2, new, old), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +w: Nt.Wd, +ew: {w == Sl.Wd.of(v) : Nt.Wd}, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{w, Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(v), r0):
  (w, (Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, (e, (Sh.live.in(y, q, max, st, ps, m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, top.live(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room)), ((keeps, ({==}, (Nat.add(16n, Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(16n, Gc.Regs.hp(r))))))),
    (%Equal.sym(Nt.Wd, w, Sl.Wd.of(v), ew) : Gc.Holds(Re.Tree.of(v), m2, new, old, _); Sp.flat.holds(v, Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, flat)))))))

# the constructor k of the fields a and b, which lie at the place
def cell.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +keeps: Hp.Keeps(m0, new, old, m2, new, old), +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(b), 15n),
  +hl: Gc.Holds.list(Re.Val.tree(Fl.Val.con{a, b}, True{}), m2, new, old, Gc.Regs.hp(r)), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}) -> Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  +n = {1n+Fl.Val.length(b) : Nat}
  +ec = Rf.tree.count(Fl.Val.con{a, b}, good)
  +t = {Nt.Cell.ctor{k, n} : Nt.Cell}
  +d = Fl.Val.is_data.go(Fl.Val.con{a, b}, True{})
  +small = Hp.Regs.is_small(y, r)
  +sp = {Gc.Spot{Gc.Regs.hp(r), Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{}))} : Gc.Spot}
  +some = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(1n, _); K.le.of_zero(Fl.Val.length(b))) : Gc.Le(1n, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})))}
  +past = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(Nat.add(_, Gc.Regs.hp(r)), Nat.add(16n, Gc.Regs.hp(r))); Y.le.right(n, 16n, Gc.Regs.hp(r), K.le.succ(n, 15n, few))) : Gc.Le(Nat.add(Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), Gc.Regs.hp(r)), Nat.add(16n, Gc.Regs.hp(r)))}
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r)}, (Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old)}, (e,
    (Sh.live.in(y, q, max, st, ps, m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old),
      Hp.up.cell(y, layout, q, max, r, g, new, old, live0, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), some, Nat.add(16n, Gc.Regs.hp(r)), past, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room)))),
      ((Hp.keeps.trans(m0, new, old, m2, new, old, m2, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old), keeps, Rf.add.keeps(small, sp, new, old, m2)), ({==}, (Nat.add(16n, Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(16n, Gc.Regs.hp(r))))))),
        Hp.up.holds(y, layout, q, max, m2, r, g, new, old, live0, t, d, Re.Val.tree(Fl.Val.con{a, b}, True{}), hl, (%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : {Nt.Op.size.of(t, Nt.Mem.get(m2, Gc.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; Gz.size.ctor(k, n, Nt.Mem.get(m2, Gc.Regs.hp(r)))), some))))))

def con.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +says: Rf.Pack.says(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, Some{Fl.Val.con{a, b}}, m2, e2), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  ((_, (keeps, hl)), (good, few)) = says
  cell.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, keeps, k, a, b, good, few, hl, r0, e)

# the word that Rt.fields gives holds the constructor, when hp is past the place again
def pack.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, c: Maybe<&2, Fl.Val>, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.of(c, k, Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}, says: Rf.Pack.says(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, c, m2, e2)) -> Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0):
  match c says:
    case None{} Tuple{_, Tuple{+keeps, _}}:
      flat.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, keeps, Fl.Val.odd{k}, {==}, Nt.Wd.odd{k}, {==}, r0, e)
    case Some{Fl.Val.nil{}} Tuple{Tuple{_, Tuple{+keeps, _}}, _}:
      flat.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, keeps, Fl.Val.ctor{k, Fl.Val.nil{}}, {==}, Nt.Wd.ctor{k}, {==}, r0, e)
    case Some{Fl.Val.con{+a, +b}} +says1:
      con.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, a, b, says1, r0, e)
    case Some{Fl.Val.lab{+k0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.lab{k0}})), r0), good)
    case Some{Fl.Val.rfl{}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.rfl{}})), r0), good)
    case Some{Fl.Val.opq{}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.opq{}})), r0), good)
    case Some{Fl.Val.tup{+q0, +a0, +b0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.tup{q0, a0, b0}})), r0), good)
    case Some{Fl.Val.ctor{+k0, +vs0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.ctor{k0, vs0}})), r0), good)
    case Some{Fl.Val.nat{+n0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.nat{n0}})), r0), good)
    case Some{Fl.Val.u32{+u0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.u32{u0}})), r0), good)
    case Some{Fl.Val.word{+n0, +w0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.word{n0, w0}})), r0), good)
    case Some{Fl.Val.odd{+k0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.odd{k0}})), r0), good)
    case Some{Fl.Val.fun{+f0, +vs0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.fun{f0, vs0}})), r0), good)
    case Some{Fl.Val.exp{+f0, +vs0}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{Fl.Val.exp{f0, vs0}})), r0), good)

# The code of Rt.norm
# -------------------

def Norm.last() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), Nt.Ins.ret{Rt.L(3n)}}

def Norm.words() -> List<&2, Nt.Exp>:
  [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)]

def Norm.call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.fields(), Norm.words(), Norm.last()}

def Norm.open() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), Norm.call()}}

def Norm.lab() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{}))}

def Norm.live() -> Nt.Ins:
  Rt.Eq(Rt.N(0n), Rt.N(0n), Norm.lab(), Rt.Ret(Nt.Wd.none{}))

def Norm.two() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Norm.live(), Rt.Ret(Nt.Wd.none{}))

def Norm.code() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Norm.lab(), Norm.two())

def norm.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.norm()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# After Rt.fields
# ---------------

# the rest of the code after a call that gives r1
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, w => s2 => Nt.Ins.run(n, Norm.last(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def hp.fits(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n)) -> {Nt.Nat.fits(Nat.add(16n, Gc.Regs.hp(r))) == True{} : Bool}:
  +end = Gc.Regs.end(r)
  +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live0)))
  Ft.below(Nat.add(16n, Gc.Regs.hp(r)), end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live0), Gr.live.pages(y, q, max, r, g, new, old, live0)),
    K.le.trans(Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.most(y, r), end, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room)), top))

# hp goes past the place
def hp.next(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), d}, ls, Ss.Here.state(Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) == Nt.Ins.run(n, d, ls, Ss.Here.state(Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}:
  +c = {Ss.Here{m, Hp.Regs.at(r, e), g, new, old} : Ss.Here}
  +s2 = Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(16n, Gc.Regs.hp(r))})
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), d}, ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, d, ls, s2, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, d, ls, Ss.Here.state(Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
    Rk.run.set(n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), d, ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.adr{Nat.add(16n, Gc.Regs.hp(r))},
      Rk.exp.op(c, Nt.Op.plus{}, Rt.L(2n), Rt.N(16n), ls, Nt.Wd.adr{Gc.Regs.hp(r)}, Nt.Wd.num{16n}, Some{Nt.Wd.adr{Nat.add(16n, Gc.Regs.hp(r))}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.adr{Gc.Regs.hp(r)}, has), Rk.exp.imm(c, Nt.Wd.num{16n}, ls), O.plus(Gc.Regs.hp(r), 16n, hp.fits(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room)))),
    Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, d, ls, s, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), s2, Ss.Here.state(Ss.Here{m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}),
      Equal.trans(Nt.State, s2, Hp.State.of(m, Hp.Regs.at(Hp.Regs.at(r, e), Nat.add(16n, Gc.Regs.hp(r))), g), Hp.State.of(m, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g), Hp.set.hp(m, Hp.Regs.at(r, e), g, Nat.add(16n, Gc.Regs.hp(r))),
        Equal.cong(Gc.Regs, Nt.State, v => Hp.State.of(m, v, g), Hp.Regs.at(Hp.Regs.at(r, e), Nat.add(16n, Gc.Regs.hp(r))), Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), Rk.at.twice(r, e, Nat.add(16n, Gc.Regs.hp(r)))))))

def norm.after(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, c, 32n, n, r1)) ->
  Gc.Alt(Ss.Ends.more(33n, 1n+n, After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], r1)), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], r1))):
  match p:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Gc.Alt(Ss.Ends.more(33n, 1n+n, After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], _)), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], _)))
      Inl{({==}, lt)}
    case Inr{Tuple{+m2, Tuple{+e2, Tuple{+e, says}}}}:
      +w = Rf.Pack.of(c, k, Gc.Regs.hp(r))
      +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}, w] : List<&2, Nt.Wd>}
      +s2 = Ss.Here.state(Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old})
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, Ss.Here.state(Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old})}, e) : Gc.Alt(Ss.Ends.more(33n, 1n+n, After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], _)), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], _)))
      Inr{pack.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, c, Nt.Ins.run(1n+n, Norm.last(), ls, Ss.Here.state(Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        Equal.trans(Nt.Res, Nt.Ins.run(1n+n, Norm.last(), ls, Ss.Here.state(Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(1n+n, Nt.Ins.ret{Rt.L(3n)}, ls, s2, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Res.ret{w, s2}, hp.next(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, 1n+n, m2, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==}),
          Sr.run.ret(1n+n, Rt.L(3n), ls, s2, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), w, Rk.exp.loc(Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, 3n, ls, w, {==}))), says)}

def call.run(n: Nat, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +k: List<&2, Word(8n)>, +t: Nt.Wd, +t2: Nt.Wd, +c: Maybe<&2, Fl.Val>, +el: {Nt.State.exp(Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}]) == Some{t2} : Maybe<&2, Nt.Wd>},
  p: @+q0: Nat -> Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, c, 32n, q0, Rf.Fields(Ss.Fix{y, q, max, st, ps}, q0, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}))) -> Gc.Alt(Ss.Ends.more(33n, n, Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+n1):
      +c1 = {Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old} : Ss.Here}
      +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}] : List<&2, Nt.Wd>}
      +a = {Nt.Wd.adr{Gc.Regs.hp(r)} : Nt.Wd}
      +e6 = Rk.exps.con(c1, Rt.N(0n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Rk.exp.imm(c1, Nt.Wd.num{0n}, ls), Rk.exps.nil(c1, ls))
      +e5 = Rk.exps.con(c1, Rt.N(1n), [Rt.N(0n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{0n}], Rk.exp.imm(c1, Nt.Wd.num{1n}, ls), e6)
      +e4 = Rk.exps.con(c1, Rt.L(1n), [Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{0n}], Rk.exp.loc(c1, 1n, ls, Nt.Wd.lab{k}, {==}), e5)
      +e3 = Rk.exps.con(c1, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], Rk.exp.imm(c1, Nt.Wd.num{0n}, ls), e4)
      +e2 = Rk.exps.con(c1, Rt.L(2n), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], Rk.exp.loc(c1, 2n, ls, a, {==}), e3)
      +e1 = Rk.exps.con(c1, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(2n), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], el, e2)
      %Equal.sym(Nt.Res, Nt.Ins.run(1n+n1, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), After(Ss.Fix{y, q, max, st, ps}, 1n+n1, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Rf.Fields(Ss.Fix{y, q, max, st, ps}, n1, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old})),
        Sr.run.call(n1, Rt.Rt.fields(), Norm.words(), Norm.last(), ls, Ss.Here.state(c1), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rf.Args(t2, Gc.Regs.hp(r), 0n, k, True{}), Rf.Fields(Ss.Fix{y, q, max, st, ps}, n1, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), e1, {==})) : Gc.Alt(Ss.Ends.more(33n, 1n+n1, _), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), _))
      norm.after(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n1, k, t, c, Rf.Fields(Ss.Fix{y, q, max, st, ps}, n1, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), p(n1))

def reg.hp(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.self(r: Gc.Regs) -> {Hp.Regs.at(r, Gc.Regs.hp(r)) == r : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# from the label to the call: hp is past the place
def open.run(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd) -> {Nt.Ins.run(n, Norm.open(), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) == Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}:
  +mid = Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), Norm.call()}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))
  Equal.trans(Nt.Res, Nt.Ins.run(n, Norm.open(), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), mid, Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
    Sr.run.let(n, Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), Norm.call()}, [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.adr{Gc.Regs.hp(r)}, reg.hp(m0, r, g, [t, Nt.Wd.lab{k}])),
    (%at.self(r) : {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(16n)), Norm.call()}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Hp.State.of(m0, _, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) == Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res};
      hp.next(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, m0, Gc.Regs.hp(r), Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], {==})))

# The law
# -------

def total.nil(c: Maybe<&2, Fl.Val>) -> {Rf.Total(Fl.Val.nil{}, c) == c : Maybe<&2, Fl.Val>}:
  match c:
    case Some{_}:
      {==}
    case None{}:
      {==}

# Rt.fields starts with no field, and the rest of the pairs in the word t2
def rest.run(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t2: Nt.Wd, +h2: Gc.Holds(Re.Tree.of(b0), m0, new, old, t2), +n: Nat) -> Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, Fl.Val.fields(15n, b0), 32n, n, Rf.Fields(Ss.Fix{y, q, max, st, ps}, n, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old})):
  +h = {Ss.Here{m0, r, g, new, old} : Ss.Here}
  +live = Sh.live.in(y, q, max, st, ps, m0, r, g, new, old, live0)
  +fl = {(Sh.live.in(y, q, max, st, ps, m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, top.live(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room)), (Hp.keeps.refl(m0, new, old), Unit{})) : Rf.Filled(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m0, Nat.add(16n, Gc.Regs.hp(r)), Fl.Val.nil{})}
  Rf.by.word(b0, t2, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, w => Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, Fl.Val.fields(15n, b0), 32n, n, Rf.Fields(Ss.Fix{y, q, max, st, ps}, n, w, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old})), Sv.tree.word(Re.Tree.of(b0), Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, t2, Sp.tree.value(b0), h2), h2,
    +j => +hj => (%total.nil(Fl.Val.fields(15n, b0)) : Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, _, 32n, n, Rf.Fields(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(b0, j), Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}));
      Rf.fields.at(15n, b0, j, n, Ss.Fix{y, q, max, st, ps}, fine, h, live, room, k, m0, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)))

def lab.open(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd,
  o: Hp.Ex(Nt.Wd, y1 => Gc.And({Nt.State.exp(Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}]) == Some{y1} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, Re.Tree.of(b0), y1)))) -> Gc.Alt(Ss.Ends.more(33n, n, Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  (+t2, (el, +h2)) = o
  call.run(n, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, k, t, t2, Fl.Val.fields(15n, b0), el, +q1 => rest.run(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, k, b0, tb, gb, t2, h2, q1))

def steps.most(-x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, +n: Nat, -r: Nt.Res, g: Gc.Alt(Ss.Ends.more(33n, n, r), Ss.Gives(x, a, h, z, r))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, r), Ss.Gives(x, a, h, z, r)):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, 33n, 64n, lt, {==}))}
    case Inr{o}:
      Inr{o}

def steps.up(-x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, +n: Nat, -r: Nt.Res, -r1: Nt.Res, e: {r == r1 : Nt.Res}, g: Gc.Alt(Ss.Ends.more(33n, n, r1), Ss.Gives(x, a, h, z, r1))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, r), Ss.Gives(x, a, h, z, r)):
  %Equal.sym(Nt.Res, r, r1, e) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, _), Ss.Gives(x, a, h, z, _))
  steps.most(x, a, h, z, n, r1, g)

# what the pair of a0 and b0 is as a constructor, when it is live
def First(a0: Fl.Val, +b0: Fl.Val) -> Maybe<&2, Fl.Val>:
  match a0:
    case Fl.Val.lab{k}:
      Some{Fl.Norm.of(k, Fl.Val.fields(15n, b0))}
    case _:
      None{}

def first.no(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +n: Nat, +t: Nt.Wd, +v: Nt.Wd, way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, v], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})):
  +ls = {[t, v] : List<&2, Nt.Wd>}
  +c = {Ss.Here{m0, r, g, new, old} : Ss.Here}
  +none = Nt.Ins.run(n, Rt.Ret(Nt.Wd.none{}), ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))
  (Ss.Here.state(c), Equal.trans(Nt.Res, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}), Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, v], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)}, way, Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, v], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), none, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)}, Sr.run.if(n, False{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rk.test.one(c, Nt.Test.is_lab{}, Rt.L(1n), ls, v, False{}, Rk.exp.loc(c, 1n, ls, v, {==}), no)), Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.none{}, Rk.exp.imm(c, Nt.Wd.none{}, ls)))))

def lab.at(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Gc.Holds(Re.Tree.of(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), m0, new, old, t),
  way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  +ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}
  +c = {Ss.Here{m0, r, g, new, old} : Ss.Here}
  steps.up(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}), Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
    Equal.trans(Nt.Res, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}), Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), way, Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, Norm.open(), [t, Nt.Wd.lab{k}], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Ss.Here.state(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Sr.run.if(n, True{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, Ss.Here.state(c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rk.test.one(c, Nt.Test.is_lab{}, Rt.L(1n), ls, Nt.Wd.lab{k}, True{}, Rk.exp.loc(c, 1n, ls, Nt.Wd.lab{k}, {==}), {==})), open.run(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, k, t))),
    lab.open(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, q0, k, b0, tb, gb, t,
      Sh.load(Ss.Fix{y, q, max, st, ps}, fine, Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, Sh.live.in(y, q, max, st, ps, m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old, top.live(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room)), Nt.Cell.pair{q0}, Fl.Val.is_data(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, hw,
        1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], Rk.exp.loc(Ss.Here{m0, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, new, old}, 0n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], t, {==}))))

# the first component a0 is in the word of a0 at j
def first.at(a0: Fl.Val, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Gc.Holds(Re.Tree.of(Fl.Val.tup{q0, a0, b0}), m0, new, old, t), +j: Nat,
  way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, Sv.Val.word(a0, j)], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, First(a0, b0), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  match a0:
    case Fl.Val.lab{+k}:
      lab.at(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, q0, k, b0, tb, gb, t, hw, way)
    case Fl.Val.rfl{}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.rfl{}, j), way, Sv.test.label(Fl.Val.rfl{}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.opq{}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.opq{}, j), way, Sv.test.label(Fl.Val.opq{}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.tup{+q0, +c1, +c2}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.tup{q0, c1, c2}, j), way, Sv.test.label(Fl.Val.tup{q0, c1, c2}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.ctor{+k0, +vs0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.ctor{k0, vs0}, j), way, Sv.test.label(Fl.Val.ctor{k0, vs0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.nat{+n0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.nat{n0}, j), way, Sv.test.label(Fl.Val.nat{n0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.u32{+u0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.u32{u0}, j), way, Sv.test.label(Fl.Val.u32{u0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.word{+n0, +w0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.word{n0, w0}, j), way, Sv.test.label(Fl.Val.word{n0, w0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.odd{+k0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.odd{k0}, j), way, Sv.test.label(Fl.Val.odd{k0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.fun{+f0, +vs0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.fun{f0, vs0}, j), way, Sv.test.label(Fl.Val.fun{f0, vs0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.exp{+f0, +vs0}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.exp{f0, vs0}, j), way, Sv.test.label(Fl.Val.exp{f0, vs0}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.nil{}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.nil{}, j), way, Sv.test.label(Fl.Val.nil{}, j, Nt.Wd.none{}, ta))}
    case Fl.Val.con{+c1, +c2}:
      Inr{first.no(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, n, t, Sv.Val.word(Fl.Val.con{c1, c2}, j), way, Sv.test.label(Fl.Val.con{c1, c2}, j, Nt.Wd.none{}, ta))}

# the ways through the tests
def none.run(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h)):
  (Ss.Here.state(h), Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}, Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), norm.found(x), {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}, Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}), t1)), Equal.trans(Nt.Res, Nt.Ins.run(n, Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Ret(Nt.Wd.none{}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}, Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Norm.live(), Rt.Ret(Nt.Wd.none{}), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}), t2)), Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, [w], Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Rk.exp.imm(h, Nt.Wd.none{}, [w]))))))

def one.run(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h) == Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), norm.found(x), {==}), Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, True{}, Rk.exp.loc(h, 0n, [w], w, {==}), t1)))

def two.run(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h) == Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Helper.run(x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), norm.found(x), {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Norm.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}), t1)), Equal.trans(Nt.Res, Nt.Ins.run(n, Norm.two(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.live(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Norm.lab(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Norm.live(), Rt.Ret(Nt.Wd.none{}), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [w], w, True{}, Rk.exp.loc(h, 0n, [w], w, {==}), t2)), Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), Norm.lab(), Rt.Ret(Nt.Wd.none{}), [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.two(h, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), [w], Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, Rk.exp.imm(h, Nt.Wd.num{0n}, [w]), Rk.exp.imm(h, Nt.Wd.num{0n}, [w]), {==})))))

def tup.word(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Gc.Holds(Re.Tree.of(Fl.Val.tup{q0, a0, b0}), m0, new, old, t), way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Norm.lab(), [t], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res},
  +v0: Nt.Wd, +el: {Nt.State.exp(Ss.Here.state(Ss.Here{m0, r, g, new, old}), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{v0} : Maybe<&2, Nt.Wd>}, +e: Hp.Ex(Nat, j => {v0 == Sv.Tree.word(Re.Tree.of(a0), j) : Nt.Wd})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, First(a0, b0), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  (j, ev) = e
  +w0 = Sv.Val.word(a0, j)
  +el2 = {(%ev : {Nt.State.exp(Ss.Here.state(Ss.Here{m0, r, g, new, old}), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{_} : Maybe<&2, Nt.Wd>}; el) : {Nt.State.exp(Ss.Here.state(Ss.Here{m0, r, g, new, old}), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{w0} : Maybe<&2, Nt.Wd>}}
  first.at(a0, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, q0, b0, ta, tb, gb, t, hw, j, Equal.trans(Nt.Res, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}), Nt.Ins.run(n, Norm.lab(), [t], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t, w0], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), way,
    Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{})), [t], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), w0, el2)))

def tup.open(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Gc.Holds(Re.Tree.of(Fl.Val.tup{q0, a0, b0}), m0, new, old, t), way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Norm.lab(), [t], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res},
  o: Hp.Ex(Nt.Wd, v0 => Gc.And({Nt.State.exp(Ss.Here.state(Ss.Here{m0, r, g, new, old}), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{v0} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Ss.Here{m0, r, g, new, old}, Re.Tree.of(a0), v0)))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, First(a0, b0), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  (+v0, (el, hv)) = o
  tup.word(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, q0, a0, b0, ta, tb, gb, t, hw, way, v0, el, Sv.tree.word(Re.Tree.of(a0), Ss.Here{m0, r, g, new, old}, v0, Sp.tree.value(a0), hv))

# a live pair
def tup.run(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Gc.Holds(Re.Tree.of(Fl.Val.tup{q0, a0, b0}), m0, new, old, t), way: {Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Norm.lab(), [t], Ss.Here.state(Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, First(a0, b0), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  tup.open(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, q0, a0, b0, ta, tb, gb, t, hw, way,
    Sh.load(Ss.Fix{y, q, max, st, ps}, fine, Ss.Here{m0, r, g, new, old}, Sh.live.in(y, q, max, st, ps, m0, r, g, new, old, live0), Nt.Cell.pair{q0}, Fl.Val.is_data(Fl.Val.tup{q0, a0, b0}), Re.Pair.trees(Re.Tree.of(a0), Re.Tree.of(b0)), t, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [t], Rk.exp.loc(Ss.Here{m0, r, g, new, old}, 0n, [t], t, {==})))

def norm.q1(a0: Fl.Val, +b0: Fl.Val) -> {Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}) == First(a0, b0) : Maybe<&2, Fl.Val>}:
  match a0:
    case Fl.Val.lab{+k0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +c1, +c2}:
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
    case Fl.Val.con{+c1, +c2}:
      {==}

def norm.q2(a0: Fl.Val, +b0: Fl.Val) -> {Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}) == First(a0, b0) : Maybe<&2, Fl.Val>}:
  match a0:
    case Fl.Val.lab{+k0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +c1, +c2}:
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
    case Fl.Val.con{+c1, +c2}:
      {==}

def norm.q0(a0: Fl.Val, +b0: Fl.Val) -> {Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}) == None{} : Maybe<&2, Fl.Val>}:
  match a0:
    case Fl.Val.lab{+k0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q0, +c1, +c2}:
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
    case Fl.Val.con{+c1, +c2}:
      {==}

# every value of a term but a constructor
def norm.value(v: Fl.Val, +a: Nat, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 16n), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +hw: Gc.Holds(Re.Tree.of(v), m0, new, old, Sv.Val.word(v, a))) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(v), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], Ss.Here{m0, r, g, new, old}))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}), None{}, norm.q0(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, _, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})))
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a), Ss.Here{m0, r, g, new, old}, {==}, {==})}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}), First(c1, c2), norm.q1(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, _, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})))
      tup.run(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, Bk.Quan.Q1{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a), hw, one.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a), Ss.Here{m0, r, g, new, old}, {==}))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}), First(c1, c2), norm.q2(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, _, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a)], Ss.Here{m0, r, g, new, old})))
      tup.run(y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, fine, n, Bk.Quan.Q2{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a), hw, two.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a), Ss.Here{m0, r, g, new, old}, {==}, {==}))
    case Fl.Val.lab{+k0}:
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.lab{k0}, a), Ss.Here{m0, r, g, new, old}, Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.rfl{}:
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.rfl{}, a), Ss.Here{m0, r, g, new, old}, Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.opq{}:
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.opq{}, a), Ss.Here{m0, r, g, new, old}, Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.ctor{+k0, +vs0}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.ctor{k0, vs0}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.ctor{k0, vs0}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.ctor{k0, vs0}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.nat{0n}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{0n}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.nat{0n}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{0n}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.nat{1n+(+c1)}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{1n+c1}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.nat{1n+c1}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{1n+c1}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.u32{U32{+c1}}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.u32{U32{c1}}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.u32{U32{c1}}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.u32{U32{c1}}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.word{0n, +c1}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{0n, c1}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.word{0n, c1}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{0n, c1}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.word{1n+(+c1), WCon{+c2, +c3}}:
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{1n+c1, WCon{c2, c3}}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.word{1n+c1, WCon{c2, c3}}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{1n+c1, WCon{c2, c3}}, a)], Ss.Here{m0, r, g, new, old}))), other)
    case Fl.Val.odd{+k0}:
      K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.odd{k0}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.odd{k0}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.odd{k0}, a)], Ss.Here{m0, r, g, new, old}))), term)
    case Fl.Val.fun{+f0, +vs0}:
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), Ss.Here{m0, r, g, new, old}, Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.exp{+f0, +vs0}:
      Inr{none.run(Ss.Fix{y, q, max, st, ps}, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), Ss.Here{m0, r, g, new, old}, Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.nil{}:
      K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nil{}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.nil{}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nil{}, a)], Ss.Here{m0, r, g, new, old}))), term)
    case Fl.Val.con{+c1, +c2}:
      K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.con{c1, c2}, a)], Ss.Here{m0, r, g, new, old})), Ss.Gives.maybe(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Fl.Val.norm(Fl.Val.con{c1, c2}), Ss.Helper.run(Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.con{c1, c2}, a)], Ss.Here{m0, r, g, new, old}))), term)

def fine.layout(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> Gc.Layout.fine(y):
  (a, _) = fine
  a

def norm.open(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +v: Fl.Val, +a: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool},
  +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Ss.Helper.run(x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old}:
      norm.value(v, a, y, fine.layout(y, q, max, st, ps, fine), q, max, st, ps, m0, r, g, new, old, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live), room, fine, n, term, good, other, hw)

def Ss.norm(x, fine, h, live, room, v, term, good, other, w, holds, n):
  Rf.by.word(v, w, h, w0 => Gc.Alt(Ss.Ends.more(Ss.Helper.steps(), n, Ss.Helper.run(x, n, Sl.Rt.norm(), [w0], h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Ss.Helper.run(x, n, Sl.Rt.norm(), [w0], h))), Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    +a => +hw => norm.open(x, fine, h, live, room, v, a, term, good, other, hw, n))
