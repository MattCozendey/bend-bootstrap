# selection: Rt.norm
# ==================
#
# A pair that holds a label and the pairs of some fields, as a constructor (law norm).
# Rt.fields fills the cell (rt_fields.bend); here is the code around it, and the new cell.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_size.bend as Gz
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./good_list.bend as Gl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ../../../Shared/proofs/split.bend as By
import ./sim_env.bend as Ssim_en
import ./sim_call.bend as Ssim_ca
import ./terms.bend as Te

# The new cell
# ------------

def run.norm(x: Ss.Fix, n: Nat, v: Fl.Val, a: Sv.Ad, h: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h)

def Alt.more(-x: Ss.Fix, -n: Nat, -v: Fl.Val, -a: Sv.Ad, -h: Ss.Here) -> Data:
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, run.norm(x, n, v, a, h)), Ss.Gives.maybe(x, 24n, h, Fl.Val.norm(v), run.norm(x, n, v, a, h)))

def top.live(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n)) -> Hp.Live(y, q, max, Hp.at.hp(r), g, new, old):
  Hp.up(y, layout, q, max, r, g, new, old, live0, Nat.add(16n, Gc.Regs.hp(r)), L.le.up(16n, Gc.Regs.hp(r)), Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room)))

# a result that is no pointer: the heap has no new cell
def flat.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +flats: Ah.Flats(m2, max), +keeps: Ah.Keeps(m0, new, old, m2, new, old), +v: Fl.Val, +flat: K.Yes(Fl.Val.is_flat(v)), +w: Nt.Wd, +ew: {w == Sl.Wd.of(v) : Nt.Wd}, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{w, Hp.State.of(m2, Hp.at.hp(r), g)} : Nt.Res}) ->
  Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(v), r0):
  (w, (Ss.Here{m2, Hp.at.hp(r), g, new, old}, (e, (Sh.live.in(y, q, max, st, ps, m2, Hp.at.hp(r), g, new, old, top.live(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room), flats), ((keeps, (Ah.asked.refl(g), (Nat.add(16n, Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(16n, Gc.Regs.hp(r))))))),
    (%Equal.sym(Nt.Wd, w, Sl.Wd.of(v), ew) : Ah.Holds(Re.Tree.of(v), m2, new, old, _); Sp.flat.holds(v, Ss.Here{m2, Hp.at.hp(r), g, new, old}, flat)))))))

# the constructor k of the fields a and b, which lie at the place
def cell.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +flats: Ah.Flats(m2, max), +keeps: Ah.Keeps(m0, new, old, m2, new, old), +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(b), 15n),
  +hl: Ah.Holds.list(Re.Val.tree(Fl.Val.con{a, b}, True{}), m2, new, old, Gc.Regs.hp(r)), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}) -> Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  +n = {1n+Fl.Val.length(b) : Nat}
  +ec = Rf.tree.count(Fl.Val.con{a, b}, good)
  +t = {Nt.Cell.ctor{k, n} : Nt.Cell}
  +d = Fl.Val.is_data.go(Fl.Val.con{a, b}, True{})
  +small = Hp.Regs.is_small(y, r)
  +sp = {Gc.Spot{Gc.Regs.hp(r), Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{}))} : Gc.Spot}
  +some = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(1n, _); K.le.of_zero(Fl.Val.length(b))) : Gc.Le(1n, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})))}
  +past = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(Nat.add(_, Gc.Regs.hp(r)), Nat.add(16n, Gc.Regs.hp(r))); Y.le.right(n, 16n, Gc.Regs.hp(r), K.le.succ(n, 15n, few))) : Gc.Le(Nat.add(Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), Gc.Regs.hp(r)), Nat.add(16n, Gc.Regs.hp(r)))}
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), False{}}, (Ss.Here{m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old)}, (e,
    (Sh.live.in(y, q, max, st, ps, m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old),
      Hp.up.cell(y, layout, q, max, r, g, new, old, live0, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), some, Nat.add(16n, Gc.Regs.hp(r)), past, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room))), flats),
      ((Ah.keeps.trans(m0, new, old, m2, new, old, m2, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old), keeps, Rf.add.keeps(small, sp, new, old, m2)), (Ah.asked.refl(g), (Nat.add(16n, Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(16n, Gc.Regs.hp(r))))))),
        Ah.up.holds(y, layout, q, max, m2, r, g, new, old, live0, t, d, False{}, Re.Val.tree(Fl.Val.con{a, b}, True{}), hl, (%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : {Nt.Op.size.of(t, Nt.Mem.get(m2, Gc.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; Gz.size.ctor(k, n, Nt.Mem.get(m2, Gc.Regs.hp(r)))), some))))))

def con.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +says: Rf.Pack.says(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, Some{Fl.Val.con{a, b}}, m2, e2), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  ((+l, (keeps, hl)), (good, few)) = says
  cell.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, m2, Sh.live.flats(y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, k, a, b, good, few, hl, r0, e)

# the word that Rt.fields gives holds the constructor, when hp is past the place again
def pack.gives(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, c: Maybe<&2, Fl.Val>, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.of(c, k, Gc.Regs.hp(r)), Hp.State.of(m2, Hp.Regs.at(r, Nat.add(16n, Gc.Regs.hp(r))), g)} : Nt.Res}, says: Rf.Pack.says(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, c, m2, e2)) -> Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0):
  match c says:
    case None{} Tuple{+l, Tuple{+keeps, _}}:
      flat.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, m2, Sh.live.flats(y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, Fl.Val.odd{k}, {==}, Nt.Wd.odd{k}, {==}, r0, e)
    case Some{Fl.Val.nil{}} Tuple{Tuple{+l, Tuple{+keeps, _}}, _}:
      flat.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, m2, Sh.live.flats(y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, Fl.Val.ctor{k, Fl.Val.nil{}}, {==}, Nt.Wd.ctor{k}, {==}, r0, e)
    case Some{Fl.Val.con{+a, +b}} +says1:
      con.gives(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, m2, e2, k, a, b, says1, r0, e)
    case Some{Fl.Val.lab{_}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.rfl{}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.opq{}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.tup{_, _, _}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.ctor{_, _}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.nat{_}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.u32{_}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.word{_, _}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.odd{_}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.fun{_, _}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)
    case Some{Fl.Val.exp{_, _}} Tuple{_, Tuple{+good, _}}:
      K.ff(Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0), good)

# The code of Rt.norm
# -------------------

def Norm.last() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), Nt.Ins.ret{Rt.L(3n)}}

def Norm.words() -> List<&2, Nt.Exp>:
  [Nt.Exp.load{Rt.L(0n), 1n}, Rt.Plus(Rt.L(2n), Rt.N(8n)), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)]

def Norm.call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.fields(), Norm.words(), Norm.last()}

def Norm.open() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), Norm.call()}}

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

def hp.fits(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +a: Nat, +le: Gc.Le(a, Nat.add(16n, Gc.Regs.hp(r)))) -> K.Yes(Nt.Nat.fits(a)):
  +end = Gc.Regs.end(r)
  +top = K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live0)))
  Ft.below(a, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live0), Gr.live.pages(y, q, max, r, g, new, old, live0)),
    K.le.trans(a, Hp.Regs.most(y, r), end, K.le.trans(a, Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.most(y, r), le, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room))), top))

# hp goes past the place
def hp.next(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), d}, ls, Ss.Here.state(Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Ss.fs.Fix(y, q, max, st, ps)) == Nt.Ins.run(n, d, ls, Ss.Here.state(Ss.Here{m, Hp.at.hp(r), g, new, old}), Ss.fs.Fix(y, q, max, st, ps)) : Nt.Res}:
  +t3: Nt.Wd = Nt.Wd.adr{Nat.add(16n, Gc.Regs.hp(r))}
  +t2 = Ss.fs.Fix(y, q, max, st, ps)
  +c = {Ss.Here{m, Hp.Regs.at(r, e), g, new, old} : Ss.Here}
  -t1 = Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), d}, ls, Ss.Here.state(c), t2)
  +s2 = Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), t3)
  %Rk.at.twice(r, e, Nat.add(16n, Gc.Regs.hp(r))) : {t1 == Nt.Ins.run(n, d, ls, Hp.State.of(m, _, g), t2) : Nt.Res}
  %Hp.set.hp(m, Hp.Regs.at(r, e), g, Nat.add(16n, Gc.Regs.hp(r))) : {t1 == Nt.Ins.run(n, d, ls, _, t2) : Nt.Res}
  Sr.run.set(n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), d, ls, Ss.Here.state(c), t2, t3,
      Rk.exp.op(c, Nt.Op.plus{}, Rt.L(2n), Rt.N(24n), ls, Nt.Wd.adr{j}, Nt.Wd.num{24n}, Some{t3}, Rk.exp.loc(c, 2n, ls, Nt.Wd.adr{j}, has), Ssim_en.exp.imm(c, Nt.Wd.num{24n}, ls), (%Equal.sym(Nat, Gc.Regs.hp(r), 8n+j, ej) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{24n}) == Some{Nt.Wd.adr{Nat.add(16n, _)}} : Maybe<&2, Nt.Wd>}; O.plus(j, 24n, (%ej : K.Yes(Nt.Nat.fits(Nat.add(16n, _))); hp.fits(y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, Nat.add(16n, Gc.Regs.hp(r)), K.le.refl(Nat.add(16n, Gc.Regs.hp(r)))))))))

def norm.after(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +flats0: Ah.Flats(m0, max), +room: Gc.Regs.room(r, 16n), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: Rf.Packed(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, c, Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, r1)) ->
  Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), 1n+n, After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], r1)), Ss.Gives(Ss.Fix{y, q, max, st, ps}, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], r1))):
  match p:
    case Inl{Tuple{e, lt}}:
      -t1: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t1, 15n), 1n+n, After(t1, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)), Ss.Gives(t1, 16n, Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), After(t1, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)))
      Inl{({==}, lt)}
    case Inr{Tuple{+i, Tuple{over, Tuple{+m2, Tuple{+e2, Tuple{+e, says}}}}}}:
      +t6 = Ss.fs.Fix(y, q, max, st, ps)
      -t5 = Re.Tree.of(Fl.Norm.of(k, c))
      +t4: Ss.Here = Ss.Here{m0, r, g, new, old}
      -t3: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(c, k, Gc.Regs.hp(r)), Ss.Here.state(Rf.At(i, m2, e2))}, e) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t3, 15n), 1n+n, After(t3, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)), Ss.Gives(t3, 16n, t4, t5, After(t3, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)))
      Inr{{\{Ss.Here: +m1 => +r12 => +g1 => +new1 => +old1 => (+t2 = Ss.Here.state(Ss.Here{m2, Hp.Regs.at(r12, e2), g1, new1, old1}); \{Tuple: +live => (+t8 = Sh.live.out(y, q, max, st, ps, m1, r12, g1, new1, old1, live); (+t7 = Sh.live.flats(y, q, max, st, ps, m1, r12, g1, new1, old1, live); \{Tuple: +room2 => \{Tuple: after => eh0 => says2 => (+eh = {eh0 : {Gc.Regs.hp(r12) == Rf.Here.hp(t4) : Nat}}; Rk.gives.after(t3, 0n, 16n, t4, Ss.Here{m1, r12, g1, new1, old1}, t5, Nt.Ins.run(1n+n, Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, Rf.Here.hp(t4))], t2, t6), after, (%eh : Ss.Gives(t3, 16n, Ss.Here{m1, r12, g1, new1, old1}, t5, Nt.Ins.run(1n+n, Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, _)], t2, t6)); (+w = Rf.Pack.of(c, k, Gc.Regs.hp(r12)); +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, w] : List<&2, Nt.Wd>}; +s2 = Ss.Here.state(Ss.Here{m2, Hp.at.hp(r12), g1, new1, old1}); +fs = t6; +t9 = Nt.Ins.run(1n+n, Norm.last(), ls, t2, fs); pack.gives(y, layout, q, max, st, ps, m1, r12, g1, new1, old1, t8, t7, room2, m2, e2, k, c, t9, (%Sr.run.ret(1n+n, Rt.L(3n), ls, s2, fs, w, Rk.exp.loc(Ss.Here{m2, Hp.at.hp(r12), g1, new1, old1}, 3n, ls, w, {==})) : {t9 == _ : Nt.Res}; hp.next(y, layout, q, max, st, ps, m1, r12, g1, new1, old1, t8, t7, room2, j, (%ej : {Gc.Regs.hp(r12) == _ : Nat}; eh), 1n+n, m2, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==})), says2))))); \{}}; \{}})); \{}}); \{}} : @i2: Ss.Here -> @over2: Rf.Over(t3, t4, i2) -> @says2: Rf.Pack.says(t3, i2, c, m2, e2) -> Ss.Gives(t3, 16n, t4, t5, Nt.Ins.run(1n+n, Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, Rf.Here.hp(t4))], Ss.Here.state(Rf.At(i2, m2, e2)), t6))}(i, over, says)}

def reg.hp(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.self(r: Gc.Regs) -> {Hp.Regs.at(r, Gc.Regs.hp(r)) == r : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# from the label to the call: hp is past the place
def total.nil(c: Maybe<&2, Fl.Val>) -> {Rf.Total(Fl.Val.nil{}, c) == c : Maybe<&2, Fl.Val>}:
  match c:
    case Some{_}:
      {==}
    case None{}:
      {==}

# The code before the call, for any functions
# --------------------------------------------

def First.code() -> Nt.Ins:
  Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), Norm.open(), Rt.Ret(Nt.Wd.none{}))

# what the pair of a0 and b0 is as a constructor, when it is live
def First(a0: Fl.Val, +b0: Fl.Val) -> Maybe<&2, Fl.Val>:
  match a0:
    case Fl.Val.lab{k}:
      Some{Fl.Norm.of(k, Fl.Val.fields(15n, b0))}
    case _:
      None{}

def first.no(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 24n), +n: Nat, +t: Nt.Wd, +v: Nt.Wd, way: {Ss.run.norm(x, n, t, h) == Nt.Ins.run(n, First.code(), [t, v], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(Ss.run.norm(x, n, t, h)):
  +t1 = Ss.Here.state(h)
  (t1, Equal.trans(Nt.Res, Ss.run.norm(x, n, t, h), Nt.Ins.run(n, First.code(), [t, v], t1, Ss.Fix.fs(x)), Ss.ret.none(h), way, (+ls = {[t, v] : List<&2, Nt.Wd>}; (%Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, t1, Ss.Fix.fs(x), Nt.Wd.none{}, Ssim_en.exp.imm(h, Nt.Wd.none{}, ls)) : {Nt.Ins.run(n, First.code(), ls, t1, Ss.Fix.fs(x)) == _ : Nt.Res}; Sr.run.if(n, False{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, t1, Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.is_lab{}, Rt.L(1n), ls, v, False{}, Rk.exp.loc(h, 1n, ls, v, {==}), no))))))

def alt.after(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +z: Gc.Tree, +b: Nat, +n: Nat, +r: Nt.Res, after: Ss.Here.after(8n, h, k), g: Gc.Alt(Ss.Ends.more(b, n, r), Ss.Gives(x, 16n, k, z, r))) -> Gc.Alt(Ss.Ends.more(b, n, r), Ss.Gives(x, 24n, h, z, r)):
  match g:
    case Inl{_}:
      g
    case Inr{o}:
      Inr{Rk.gives.after(x, 8n, 16n, h, k, z, r, after, o)}

def fine.layout(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> Gc.Layout.fine(y):
  (a, _) = fine
  a

# the first component a0 is in the word of a0 at j
def first.at(a0: Fl.Val, +x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 24n), +fine: Ss.Fix.fine(x), +n: Nat, +q0: Bk.Quan, +b0: Fl.Val, +ta: K.Yes(Fl.Val.is_term(a0)), +tb: K.Yes(Fl.Val.is_term(b0)), +gb: K.Yes(Re.is_good.value(b0)), +t: Nt.Wd, +hw: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), +j: Sv.Ad,
  way: {Ss.run.norm(x, n, t, h) == Nt.Ins.run(n, First.code(), [t, Sv.Val.word(a0, j)], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.run.norm(x, n, t, h)), Ss.Gives.maybe(x, 24n, h, First(a0, b0), Ss.run.norm(x, n, t, h))):
  match a0:
    case Fl.Val.lab{+k}:
      match x h:
        case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old}:
          +t21 = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live)
          +t16 = Fl.Val.fields(15n, b0)
          +t13: Nt.Ins = Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(24n)), Norm.call()}
          +t11 = Re.Tree.of(Fl.Norm.of(k, t16))
          +t10 = fine.layout(y, q, max, st, ps, fine)
          +t9 = Ss.fs.Fix(y, q, max, st, ps)
          +t7 = Sh.live.flats(y, q, max, st, ps, m0, r, g, new, old, live)
          +t6: Nt.Wd = Nt.Wd.adr{Gc.Regs.hp(r)}
          +t4: Ss.Fix = Ss.Fix{y, q, max, st, ps}
          +h3 = {Ss.Here{m0, r, g, new, old} : Ss.Here}
          -t22 = Ss.Helper.run(t4, n, Sl.Rt.norm(), [t], h3)
          +t18 = Ss.Here.state(h3)
          +fs = t9
          +rb = Hp.Regs.at(r, 8n+Gc.Regs.hp(r))
          +t5: Ss.Here = Ss.Here{m0, rb, g, new, old}
          +t12 = Rf.At(t5, m0, Rf.Here.top(t5))
          +t3: Ss.Here = Ss.Here{m0, Hp.at.hp(rb), g, new, old}
          +t15 = Ss.Here.state(t3)
          -t20 = Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, t6], t15, t9)
          +t8 = Nt.Ins.run(n, Norm.call(), [t, Nt.Wd.lab{k}, t6], t15, fs)
          +back = Equal.trans(Gc.Regs, Hp.Regs.at(rb, Gc.Regs.hp(r)), Hp.Regs.at(r, Gc.Regs.hp(r)), r, Rk.at.twice(r, 8n+Gc.Regs.hp(r), Gc.Regs.hp(r)), at.self(r))
          +r16 = {Sh.room.less(h3, 16n, 8n, room) : Gc.Regs.room(r, 16n)}
          +after = {(Ah.keeps.refl(m0, new, old), (Ah.asked.refl(g), (8n+Gc.Regs.hp(r), ({==}, K.le.refl(8n+Gc.Regs.hp(r)))))) : Ss.Here.after(8n, h3, t5)}
          +live1 = {Hp.up(y, t10, q, max, r, g, new, old, t21, 8n+Gc.Regs.hp(r), L.le.up(8n, Gc.Regs.hp(r)), K.le.trans(8n+Gc.Regs.hp(r), Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.most(y, r), L.le.right(8n, 16n, Gc.Regs.hp(r), {==}), Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, r16)))) : Hp.Live(y, q, max, rb, g, new, old)}
          +rm = {Sh.room.after(8n, h3, t5, after, 16n, room) : Gc.Regs.room(rb, 16n)}
          +t17 = top.live(y, t10, q, max, st, ps, m0, rb, g, new, old, live1, t7, rm)
          +ej = Rk.at.hp(r, 8n+Gc.Regs.hp(r))
          +base = {(Gc.Regs.hp(r), (ej, (%Equal.sym(Gc.Regs, Hp.Regs.at(rb, Gc.Regs.hp(r)), r, back) : Gc.And(Ss.Here.live(t4, Ss.Here{m0, _, g, new, old}), Ss.Here.room(Ss.Here{m0, _, g, new, old}, 24n)); (Sh.live.in(y, q, max, st, ps, m0, r, g, new, old, t21, t7), room)))) : Rf.Base(t4, t5)}
          +z = t11
          +t1 = t17
          %Equal.sym(Nt.Res, t22, t8, (%Equal.trans(Nt.Res, Nt.Ins.run(n, First.code(), [t, Nt.Wd.lab{k}], t18, fs), Nt.Ins.run(n, t13, [t, Nt.Wd.lab{k}, t6], t18, fs), t8, (+ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}; (%Sr.run.let(n, Rt.Reg(Nt.Reg.hp()), t13, ls, t18, t9, t6, reg.hp(m0, r, g, [t, Nt.Wd.lab{k}])) : {Nt.Ins.run(n, First.code(), ls, t18, t9) == _ : Nt.Res}; Sr.run.if(n, True{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, t18, t9, Rk.test.one(h3, Nt.Test.is_lab{}, Rt.L(1n), ls, Nt.Wd.lab{k}, True{}, Rk.exp.loc(h3, 1n, ls, Nt.Wd.lab{k}, {==}), {==})))), (%back : {Nt.Ins.run(n, t13, [t, Nt.Wd.lab{k}, t6], Ss.Here.state(Ss.Here{m0, _, g, new, old}), fs) == t8 : Nt.Res}; hp.next(y, t10, q, max, st, ps, m0, rb, g, new, old, live1, t7, rm, Gc.Regs.hp(r), ej, n, m0, Gc.Regs.hp(r), Norm.call(), [t, Nt.Wd.lab{k}, t6], {==}))) : {t22 == _ : Nt.Res}; way)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(t4), n, _), Ss.Gives(t4, 24n, h3, z, _))
          {\{Inl: \{Tuple: m => lt => Inl{(m, K.lt.le.lt(n, 1n+Rf.Bound(t4, 15n), Ss.Helper.steps(t4), lt, L.le.right(33n, 64n, Ss.Far(t4), {==})))}; \{}}; \{Inr: w1247 => Inr{w1247}; \{}}} : @g2: Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t4, 15n), n, t8), Ss.Gives(t4, 24n, h3, z, t8)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(t4), n, t8), Ss.Gives(t4, 24n, h3, z, t8))}(alt.after(t4, h3, t5, z, 1n+Rf.Bound(t4, 15n), n, t8, after, {\{Tuple: +t2 => \{Tuple: el => +h2 => By.nat(n, n2 => (-t19 = Nt.Ins.run(n2, Norm.call(), [t, Nt.Wd.lab{k}, t6], t15, t9); Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t4, 15n), n2, t19), Ss.Gives(t4, 16n, t5, t11, t19))), Inl{({==}, {==})}, +n1 => (+t14 = Rf.Fields(t4, n1, t2, Gc.Regs.hp(rb), 0n, k, True{}, t3); (%Equal.sym(Nt.Res, Nt.Ins.run(1n+n1, Norm.call(), [t, Nt.Wd.lab{k}, t6], t15, t9), After(t4, 1n+n1, [t, Nt.Wd.lab{k}, t6], t14), (+ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}] : List<&2, Nt.Wd>}; +a = {Nt.Wd.adr{Gc.Regs.hp(rb)} : Nt.Wd}; +e6 = Rk.exps.con(t3, Rt.N(0n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Ssim_en.exp.imm(t3, Nt.Wd.num{0n}, ls), Ssim_ca.exps.nil(t3, ls)); +e5 = Rk.exps.con(t3, Rt.N(1n), [Rt.N(0n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{0n}], Ssim_en.exp.imm(t3, Nt.Wd.num{1n}, ls), e6); +e4 = Rk.exps.con(t3, Rt.L(1n), [Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{0n}], Rk.exp.loc(t3, 1n, ls, Nt.Wd.lab{k}, {==}), e5); +e3 = Rk.exps.con(t3, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], Ssim_en.exp.imm(t3, Nt.Wd.num{0n}, ls), e4); +e2 = Rk.exps.con(t3, Rt.Plus(Rt.L(2n), Rt.N(8n)), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], Rk.exp.op(t3, Nt.Op.plus{}, Rt.L(2n), Rt.N(8n), [t, Nt.Wd.lab{k}, t6], t6, Nt.Wd.num{8n}, Some{Nt.Wd.adr{Gc.Regs.hp(rb)}}, Rk.exp.loc(t3, 2n, [t, Nt.Wd.lab{k}, t6], t6, {==}), Ssim_en.exp.imm(t3, Nt.Wd.num{8n}, [t, Nt.Wd.lab{k}, t6]), (%Equal.sym(Nat, Gc.Regs.hp(rb), 8n+Gc.Regs.hp(r), ej) : {Nt.Op.run(Nt.Op.plus{}, t6, Nt.Wd.num{8n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; O.plus(Gc.Regs.hp(r), 8n, (%ej : K.Yes(Nt.Nat.fits(_)); hp.fits(y, t10, q, max, st, ps, m0, rb, g, new, old, live1, t7, rm, Gc.Regs.hp(rb), L.le.up(16n, Gc.Regs.hp(rb))))))), e3); +e1 = Rk.exps.con(t3, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.Plus(Rt.L(2n), Rt.N(8n)), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], el, e2); Sr.run.call(n1, Rt.Rt.fields(), Norm.words(), Norm.last(), ls, Ss.Here.state(t3), Ss.Fix.fs(t4), Rf.Args(t2, Gc.Regs.hp(rb), 0n, k, True{}), Rf.Fields(t4, n1, t2, Gc.Regs.hp(rb), 0n, k, True{}, t3), e1, {==}))) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t4, 15n), 1n+n1, _), Ss.Gives(t4, 16n, t5, t11, _)); norm.after(y, t10, q, max, st, ps, m0, rb, g, new, old, live1, t7, rm, Gc.Regs.hp(r), ej, n1, k, t, t16, t14, (+fl = {(Sh.live.in(y, q, max, st, ps, m0, Hp.at.hp(rb), g, new, old, t17, t7), (Ah.keeps.refl(m0, new, old), Unit{})) : Rf.Filled(t4, t5, m0, Rf.Here.top(t5), Fl.Val.nil{})}; %{{==} : {Rf.Fields(t4, n1, t2, Rf.Here.hp(t5), 0n, k, True{}, t12) == t14 : Nt.Res}} : Rf.Packed(t4, t5, k, t16, Rf.Bound(t4, 15n), n1, _); Rf.by.word(b0, t2, t12, w => Rf.Packed(t4, t5, k, t16, Rf.Bound(t4, 15n), n1, Rf.Fields(t4, n1, w, Rf.Here.hp(t5), 0n, k, True{}, t12)), Sv.tree.word(Re.Tree.of(b0), t12, t2, Sp.tree.value(b0), h2), h2, +j2 => hj => (%total.nil(t16) : Rf.Packed(t4, t5, k, _, Rf.Bound(t4, 15n), n1, Rf.Fields(t4, n1, Sv.Val.word(b0, j2), Rf.Here.hp(t5), 0n, k, True{}, t12)); Rf.fields.at(15n, b0, j2, n1, t4, fine, t5, Sh.live.in(y, q, max, st, ps, m0, rb, g, new, old, live1, t7), rm, base, k, m0, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)))))))); \{}}; \{}} : @o2: Hp.Ex(Nt.Wd, y1 => Gc.And({Nt.State.exp(t15, Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, t6]) == Some{y1} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(t3, Re.Tree.of(b0), y1))) -> Gc.Alt(Ss.Ends.more(1n+Rf.Bound(t4, 15n), n, t20), Ss.Gives(t4, 16n, t5, t11, t20))}(Sh.load(t4, fine, t3, Sh.live.in(y, q, max, st, ps, m0, Hp.at.hp(rb), g, new, old, t1, t7), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, hw, 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), [t, Nt.Wd.lab{k}, t6], Rk.exp.loc(t3, 0n, [t, Nt.Wd.lab{k}, t6], t, {==})))))
    case Fl.Val.rfl{}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.opq{}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.tup{+q0, +c1, +c2}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.ctor{+k0, +vs0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.nat{+n0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.u32{+u0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.word{+n0, +w0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.odd{+k0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.fun{+f0, +vs0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.exp{+f0, +vs0}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.nil{}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}
    case Fl.Val.con{+c1, +c2}:
      Inr{first.no(x, h, live, room, n, t, Sv.Val.word(a0, j), way, Sv.test.label(a0, j, Nt.Wd.none{}, ta))}

# the ways through the tests
def none.run(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Te.run.pair(w) == Some{False{}} : Maybe<&2, Bool>}, t2: {Te.run.Q2(w) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(Ss.run.norm(x, n, w, h)):
  -t4 = Ss.run.norm(x, n, w, h)
  +t3 = Ss.Here.state(h)
  (t3, (%Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, [w], t3, Ss.Fix.fs(x), Nt.Wd.none{}, Ssim_en.exp.imm(h, Nt.Wd.none{}, [w])) : {t4 == _ : Nt.Res}; %Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Norm.live(), Rt.Ret(Nt.Wd.none{}), [w], t3, Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}), t2)) : {t4 == _ : Nt.Res}; %Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [w], t3, Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, False{}, Rk.exp.loc(h, 0n, [w], w, {==}), t1)) : {t4 == _ : Nt.Res}; Sr.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [w], t3, Ss.Fix.fs(x), norm.found(x), {==})))

# a live pair
def tup.run(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 24n), +fine: Ss.Fix.fine(x), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: K.Yes(Fl.Val.is_term(a0)), +tb: K.Yes(Fl.Val.is_term(b0)), +gb: K.Yes(Re.is_good.value(b0)), +t: Nt.Wd, +hw: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), way: {Ss.run.norm(x, n, t, h) == Nt.Ins.run(n, Norm.lab(), [t], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.run.norm(x, n, t, h)), Ss.Gives.maybe(x, 24n, h, First(a0, b0), Ss.run.norm(x, n, t, h))):
  -t3 = Ss.run.norm(x, n, t, h)
  -t2 = Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), 0n}, [t])
  -t1 = Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, t3), Ss.Gives.maybe(x, 24n, h, First(a0, b0), t3))
  {\{Tuple: +v0 => \{Tuple: el => hv => {\{Tuple: j => ev => (+w0 = Sv.Val.word(a0, j); +el2 = {(%ev : {t2 == Some{_} : Maybe<&2, Nt.Wd>}; el) : {t2 == Some{w0} : Maybe<&2, Nt.Wd>}}; first.at(a0, x, h, live, room, fine, n, q0, b0, ta, tb, gb, t, hw, j, (%Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, First.code(), [t], Ss.Here.state(h), Ss.Fix.fs(x), w0, el2) : {t3 == _ : Nt.Res}; way))); \{}} : @+e2: Hp.Ex(Sv.Ad, j2 => {v0 == Sv.word.of(a0, j2) : Nt.Wd}) -> t1}(Sv.tree.word(Re.Tree.of(a0), h, v0, Sp.tree.value(a0), hv)); \{}}; \{}} : @o2: Hp.Ex(Nt.Wd, v02 => Gc.And({t2 == Some{v02} : Maybe<&2, Nt.Wd>}, Ss.holds.of(h, a0, v02))) -> t1}(Sh.load(x, fine, h, live, Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, a0, b0}), Re.trees.of(a0, b0), t, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [t], Rk.exp.loc(h, 0n, [t], t, {==})))

def norm.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 24n), +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +other: K.No(Maybe.is_some(&2, Fl.View, Fl.Val.view(v))),
  +hw: Sv.holds.of(h, v, a), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, run.norm(x, n, v, a, h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), run.norm(x, n, v, a, h))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(v), None{}, {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @a04: Fl.Val -> {Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, a04, c2}) == None{} : Maybe<&2, Fl.Val>}}(c1)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, run.norm(x, n, v, a, h)), Ss.Gives.maybe(x, 24n, h, _, run.norm(x, n, v, a, h)))
      Inr{none.run(x, n, Sv.Val.word(v, a), h, {==}, {==})}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      -t2 = run.norm(x, n, v, a, h)
      +t1 = Sv.Val.word(v, a)
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(v), First(c1, c2), {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @a02: Fl.Val -> {Fl.Val.norm(Te.tup.Q1(a02, c2)) == First(a02, c2) : Maybe<&2, Fl.Val>}}(c1)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, t2), Ss.Gives.maybe(x, 24n, h, _, t2))
      tup.run(x, h, live, room, fine, n, Bk.Quan.Q1{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), t1, hw, (%Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [t1], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [t1], t1, True{}, Rk.exp.loc(h, 0n, [t1], t1, {==}), {==})) : {t2 == _ : Nt.Res}; Sr.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [t1], Ss.Here.state(h), Ss.Fix.fs(x), norm.found(x), {==})))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c1, +c2}:
      +t5 = Ss.Here.state(h)
      -t4 = run.norm(x, n, v, a, h)
      +t3 = Sv.Val.word(v, a)
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(v), First(c1, c2), {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @a03: Fl.Val -> {Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, a03, c2}) == First(a03, c2) : Maybe<&2, Fl.Val>}}(c1)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, t4), Ss.Gives.maybe(x, 24n, h, _, t4))
      tup.run(x, h, live, room, fine, n, Bk.Quan.Q2{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), t3, hw, (%Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), Norm.lab(), Rt.Ret(Nt.Wd.none{}), [t3], t5, Ss.Fix.fs(x), Rk.test.two(h, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), [t3], Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, Ssim_en.exp.imm(h, Nt.Wd.num{0n}, [t3]), Ssim_en.exp.imm(h, Nt.Wd.num{0n}, [t3]), {==})) : {t4 == _ : Nt.Res}; %Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Norm.live(), Rt.Ret(Nt.Wd.none{}), [t3], t5, Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [t3], t3, True{}, Rk.exp.loc(h, 0n, [t3], t3, {==}), {==})) : {t4 == _ : Nt.Res}; %Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Norm.lab(), Norm.two(), [t3], t5, Ss.Fix.fs(x), Rk.test.one(h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [t3], t3, False{}, Rk.exp.loc(h, 0n, [t3], t3, {==}), {==})) : {t4 == _ : Nt.Res}; Sr.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Norm.code(), [t3], t5, Ss.Fix.fs(x), norm.found(x), {==})))
    case Fl.Val.lab{+k0}:
      Inr{none.run(x, n, Sv.Val.word(v, a), h, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.rfl{}:
      Inr{none.run(x, n, Sv.Val.word(v, a), h, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.opq{}:
      Inr{none.run(x, n, Sv.Val.word(v, a), h, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.ctor{_, _}:
      K.ft(Alt.more(x, n, v, a, h), other)
    case Fl.Val.nat{0n}:
      K.ft(Alt.more(x, n, v, a, h), other)
    case Fl.Val.nat{1n+(+c1)}:
      -t6 = Ss.Helper.run(x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{1n+c1}, a)], h)
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, t6), Ss.Gives.maybe(x, 24n, h, Fl.Val.norm(Fl.Val.nat{1n+c1}), t6)), other)
    case Fl.Val.u32{U32{_}}:
      K.ft(Alt.more(x, n, v, a, h), other)
    case Fl.Val.word{0n, _}:
      K.ft(Alt.more(x, n, v, a, h), other)
    case Fl.Val.word{1n+(+c1), WCon{+c2, +c3}}:
      -t7 = Ss.Helper.run(x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{1n+c1, WCon{c2, c3}}, a)], h)
      K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, t7), Ss.Gives.maybe(x, 24n, h, Fl.Val.norm(Fl.Val.word{1n+c1, WCon{c2, c3}}), t7)), other)
    case Fl.Val.odd{_}:
      K.ff(Alt.more(x, n, v, a, h), term)
    case Fl.Val.fun{+f0, +vs0}:
      Inr{none.run(x, n, Sv.Val.word(v, a), h, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.exp{+f0, +vs0}:
      Inr{none.run(x, n, Sv.Val.word(v, a), h, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.nil{}:
      K.ff(Alt.more(x, n, v, a, h), term)
    case Fl.Val.con{_, _}:
      K.ff(Alt.more(x, n, v, a, h), term)

def Ss.norm(x, fine, h, live, room, v, term, good, other, w, holds, n):
  Rf.by.word(v, w, h, w0 => Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.norm(), [w0], h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Ss.Helper.run(x, n, Sl.Rt.norm(), [w0], h))), Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    a => hw => norm.open(x, fine, h, live, room, v, a, term, good, other, hw, n))
