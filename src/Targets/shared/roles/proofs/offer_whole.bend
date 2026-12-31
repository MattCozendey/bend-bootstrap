# roles: an offer, from its first step to its last one
# ====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Gf
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../slots.bend as Ss
import ../block.bend as Bl
import ../main.bend as Ma
import ../pays.bend as Py
import ./names_spec.bend as Ns
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./tail_run.bend as Tr
import ./message_fields.bend as Mf
import ./block_spec.bend as S
import ./said_base.bend as Sb
import ./said_item.bend as Si
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ./said_wait.bend as Sw
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_frame.bend as Fr
import ./offer_off.bend as Oo
import ./offer_open.bend as Op
import ./offer_write.bend as Ow
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om
import ./offer_run.bend as Or
import ./offer_after.bend as Oa
import ./said_put.bend as Sp
import ./offer_count.bend as Oc
import ./offer_item.bend as Oi

# The cell of the call
# --------------------

def New(+y: Rt.Layout, +n: Nat, +r: Gc.Regs, +new: Lv.Spots()) -> Lv.Spots():
  Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 2n+n}, new)

def Old(+y: Rt.Layout, +n: Nat, +r: Gc.Regs, +old: Lv.Spots()) -> Lv.Spots():
  Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), 2n+n}, old)

def Made(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +n: Nat) -> Data:
  +m1 = Op.Mem(n, f, h, ws, m, r)
  Gc.And({Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Op.Cell(n, f, h, ws)) == Nt.Made{Op.Ptr(Gc.Regs.hp(r)), R.St(m1, Op.Regs(n, r), g)} : Nt.Made},
    Gc.And(Hp.Live(y, l, max, Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old)), Ah.Keeps(m, new, old, m1, New(y, n, r, new), Old(y, n, r, old))))

def made.part(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +tree: Gc.Tree,
  c: Ah.Cell.made(y, l, max, m, r, g, new, old, Nt.Cell.frame{}, Op.Cell(Nv.Wds.length(ws), f, h, ws), tree)) -> Made(y, l, max, f, h, ws, m, r, g, new, old, Nv.Wds.length(ws)):
  (e, (live, (keeps, _))) = c
  (e, (live, keeps))

def made.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +tree: Gc.Tree, +live: Hp.Live(y, l, max, r, g, new, old), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(n, 24n),
  +holds: Ah.Holds.all(tree, m, new, old, Op.Cell(n, f, h, ws)), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Made(y, l, max, f, h, ws, m, r, g, new, old, n):
  +j = Nv.Wds.length(ws)
  %ew : Made(y, l, max, f, h, ws, m, r, g, new, old, _)
  made.part(y, l, max, f, h, ws, m, r, g, new, old, tree, Ah.cell(y, fine, l, max, m, r, g, new, old, live, Nt.Cell.frame{}, Op.Cell(j, f, h, ws), tree, (%Equal.sym(Nat, j, n, ew) : Ah.Holds.all(tree, m, new, old, Op.Cell(_, f, h, ws)); holds),
    ({==}, (K.le.of_zero(j), (%Equal.sym(Nat, j, n, ew) : Gc.Le(2n+_, Nt.Cell.limit()); K.le.trans(2n+n, 33n, Nt.Cell.limit(), K.le.trans(2n+n, 26n, 33n, few, {==}), Op.limit.more())))),
    (%Equal.sym(Nat, j, n, ew) : Gc.Le(Nat.add(2n+_, Gc.Regs.hp(r)), Hp.Regs.most(y, r)); K.le.trans(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r), Hp.Regs.most(y, r), room, L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r))))))

def made.live(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +n: Nat, c: Made(y, l, max, f, h, ws, m, r, g, new, old, n)) -> Hp.Live(y, l, max, Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old)):
  (_, (live, _)) = c
  live

def made.keeps(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +n: Nat, c: Made(y, l, max, f, h, ws, m, r, g, new, old, n)) -> Ah.Keeps(m, new, old, Op.Mem(n, f, h, ws, m, r), New(y, n, r, new), Old(y, n, r, old)):
  (_, (_, keeps)) = c
  keeps

# the free memory starts before the end when hp is before the limit
def at.end(r: Gc.Regs, +a: Nat) -> Gc.And({Gc.Regs.end(Hp.Regs.at(r, a)) == Gc.Regs.end(r) : Nat}, Gc.And({Hp.Regs.lim(Hp.Regs.at(r, a)) == Hp.Regs.lim(r) : Nat}, {Gc.Regs.hp(Hp.Regs.at(r, a)) == a : Nat})):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      ({==}, ({==}, {==}))

def free.end(b: Bool, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +e: {Hp.Regs.is_small(y, r) == b : Bool}, +le: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r))) -> Gc.Le(Hp.Regs.free(y, r), Gc.Regs.end(r)):
  match b:
    case True{}:
      %Equal.sym(Nat, Hp.Regs.free(y, r), Gf.Regs.top(r), Gf.free.of(y, r, True{}, e)) : Gc.Le(_, Gc.Regs.end(r))
      Sb.top.end(y, r, new, old, e, fine, fit)
    case False{}:
      +s = Rt.Layout.spare(y)
      %Equal.sym(Nat, Hp.Regs.free(y, r), Nat.add(s, Gc.Regs.hp(r)), Gf.free.of(y, r, False{}, e)) : Gc.Le(_, Gc.Regs.end(r))
      K.le.trans(Nat.add(s, Gc.Regs.hp(r)), Hp.Regs.most(y, r), Gc.Regs.end(r), K.le.mono(s, Gc.Regs.hp(r), Hp.Regs.lim(r), le), L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)))

# The memory
# ----------

def ask.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nat, +p: Nat, +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +f: {Nt.Nat.fits(Nat.add(Op.Want(), p)) == True{} : Bool}) -> {Nt.State.exps(R.St(m, r, g), [Rt.Plus(Op.P(n), Rt.N(Op.Want()))], ls) == Some{[Nt.Wd.adr{Nat.add(Op.Want(), p)}]} : Maybe<&2, T.Mem()>}:
  Gl.cons.to(Nt.State.exp(R.St(m, r, g), Rt.Plus(Op.P(n), Rt.N(Op.Want())), ls), Some{Nil{}}, Nt.Wd.adr{Nat.add(Op.Want(), p)}, Nil{},
    Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, 5n+n), Some{Nt.Wd.num{Op.Want()}}, Nt.Wd.adr{p}, Nt.Wd.num{Op.Want()}, Some{Nt.Wd.adr{Nat.add(Op.Want(), p)}}, ip, {==}, O.plus(p, Op.Want(), f)), {==})

def offers.of(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +bn: B.Names, +item: Maybe<&2, B.Item>, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +q: Nat, +fs: R.Funs(), +run: Nt.Res, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, +i: Hp.Eng, +end: Nat, +live: Hp.Live(y, l, max, Hp.Regs.ended(r, end), i, new, old), +up: Gc.Le(Gc.Regs.end(r), end),
  h: Hp.Ex(T.Mem(), mb => Gc.And(Gc.And(S.Same.below(p, m, mb), Ah.Keeps(m, new, old, mb, new, old)), Or.Ends(pays, d, n, ws, f, bn, item, mb, p, t, w, Hp.Regs.ended(r, end), i, j, a, c, xs, q, fs, run, Lo)))) -> Or.Offers(y, l, max, pays, d, n, ws, f, bn, item, m, p, t, w, r, new, old, j, a, c, xs, q, fs, run, Lo):
  (+mb, (same, ends)) = h
  Inr{(i, (end, (mb, ((live, up), (same, ends)))))}

# LEMMA: the run from where main asks for memory, by how Rt.ensure ends
def with.ask(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +it: B.Item, +rs: Lv.Vals(), +c24: Word(24n), +ec: {Word.to_nat(24n, c24) == Lv.len(rs) : Nat},
  +lv: Si.Leaves(Ow.Stack(rs, mask, name, c24), Ns.Names.of(ns, us), it), +ls: T.Mem(), +af: Nat, +uf: Bool, +has: Op.Call.has(Op.Call{ws, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, af, uf}, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 7n+n : Nat},
  +m: T.Mem(), +r1: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r1, new, old), +t: Nat, +w: Nt.Wd, +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Hp.Regs.free(y, r1)), +p40: Gc.Le(40n, Hp.Regs.free(y, r1)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{Hp.Regs.free(y, r1)}), +ic: Of.Is(ls, 4n+n, w), +icnt: Of.Is(ls, 6n+n, Nt.Wd.num{Lv.len(rs)}), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +few: Gc.Le(t, 64n), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +sums: Oo.Sums(pays, Gc.Regs.hp(r1)),
  +held: Lv.Held(rs, m, new, old, af), +before: Gc.Le(2n+Nat.add(Lv.len(rs), af), Hp.Regs.free(y, r1)), +fv: Gc.Le(Lv.len(rs), 31n), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Om.W()), +steps: Gc.Le(S.Steps(Nat.add(S.Count(Ow.Stack(rs, mask, name, c24)), most), ns), q), +s33: Gc.Le(33n, q), +fwant: {Nt.Nat.fits(Nat.add(Op.Want(), Hp.Regs.free(y, r1))) == True{} : Bool},
  +run: Nt.Res, go: @+z: Nt.Res -> Do.Does(Op.Ask(b, pays, n), q, ls, R.St(m, r1, g), fs, z) -> {run == z : Nt.Res}, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data,
  goto: @+z: Nt.Res -> @+d9: Do.Does(Op.Ask(b, pays, n), q, ls, R.St(m, r1, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Op.Ask(b, pays, n), q, ls, R.St(m, r1, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9), grew: Sb.Grew(y, l, max, q, Nat.add(Op.Want(), Hp.Regs.free(y, r1)), m, r1, g, new, old, fs)) ->
  Or.Offers(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), Some{it}, m, Hp.Regs.free(y, r1), t, w, r1, new, old, j, a, c, xs, q, fs, run, Lo):
  match grew:
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{+up, Inl{Tuple{+want, +e}}}}}}:
      +p = Hp.Regs.free(y, r1)
      +r2 = Hp.Regs.ended(r1, end)
      +n0 = {Nt.Wd.num{0n} : Nt.Wd}
      +ls1 = Nt.Wds.snoc(ls, n0)
      +ee = {En.ended.end(r1, end) : {Gc.Regs.end(r2) == end : Nat}}
      +pg = {Equal.trans(Nat, end, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(i), Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r2), end, ee), Gr.live.pages(y, l, max, r2, i, new, old, live)) : {end == Nat.mul(Hp.Eng.pages(i), Nt.Page.words()) : Nat}}
      +cap = {En.cap.of(i, end, Gr.live.engine(y, l, max, r2, i, new, old, live), pg) : Ft.Cap(Gc.Pages.most(), end)}
      +pe = {K.le.trans(p, Nat.add(Op.Want(), p), end, L.le.up(Op.Want(), p), want) : Gc.Le(p, end)}
      +k0 = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, af, uf} : Nt.Wd}
      +item = {Some{it} : Maybe<&2, B.Item>}
      offers.of(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), item, m, p, t, w, r1, new, old, j, a, c, xs, q, fs, run, Lo, i, end, live, up, Or.with.memory(y, fine, l, max, b, fs, ns, o, linked, nf, us, pays, d, n, ws, f, name, mask, h, it, rs, c24, ec, lv, ls1, af, uf, Op.call.snoc(Op.Call{ws, k0, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls, n0, has),
        Equal.trans(Nat, Nv.Wds.length(ls1), 1n+Nv.Wds.length(ls), 8n+n, Of.snoc.len(ls, n0), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(ls), 7n+n, len)), m, r1, r2, i, end, ee, new, old, live, fit, t, w, pg, cap, K.le.trans(39n, 40n, end, {==}, K.le.trans(40n, p, end, p40, pe)), q, a, c, xs, j, tab, fput, flev, lo, past, p40, hi, far, sj, fw,
        Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, n0, ip), Of.snoc.old(ls, 4n+n, w, n0, ic), Of.snoc.old(ls, 6n+n, Nt.Wd.num{Lv.len(rs)}, n0, icnt), ht, few, hd, dm, (%Equal.sym(Nat, Gc.Regs.hp(r2), Gc.Regs.hp(r1), Or.end.hp(r1, end)) : Oo.Sums(pays, _); sums), want, held, before, fv, most, hm, mm, steps, s33, run,
        +z => next => go(z, ([Nt.Wd.adr{Nat.add(Op.Want(), p)}], (n0, (R.St(m, r2, i), (ask.exp(m, r1, g, ls, n, p, ip, fwant), (e,
          Inr{(Ao.test.at(Nt.Test.none{}, Nt.Wds.get(ls1, 7n+n), Some{Nt.Wd.none{}}, n0, Nt.Wd.none{}, Some{False{}}, (%len : Of.Is(ls1, _, n0); Of.snoc.new(ls, n0)), {==}, {==}), next)})))))),
        Lo, +z => +d9 => +x9 => +us9 => +t9 => h9 => goto(z, ([Nt.Wd.adr{Nat.add(Op.Want(), p)}], (n0, (R.St(m, r2, i), (ask.exp(m, r1, g, ls, n, p, ip, fwant), (e,
          Inr{(Ao.test.at(Nt.Test.none{}, Nt.Wds.get(ls1, 7n+n), Some{Nt.Wd.none{}}, n0, Nt.Wd.none{}, Some{False{}}, (%len : Of.Is(ls1, _, n0); Of.snoc.new(ls, n0)), {==}, {==}), d9)}))))), x9, us9, t9, h9)))
    case Tuple{+i, Tuple{+end, Tuple{+live, Tuple{_, Inr{Tuple{+no, +e}}}}}}:
      +p = Hp.Regs.free(y, r1)
      +r2 = Hp.Regs.ended(r1, end)
      +v = {Nt.Wd.none{} : Nt.Wd}
      +ls1 = Nt.Wds.snoc(ls, v)
      Inl{(no, (R.St(m, r2, i), go(Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, ([Nt.Wd.adr{Nat.add(Op.Want(), p)}], (v, (R.St(m, r2, i), (ask.exp(m, r1, g, ls, n, p, ip, fwant), (e,
        Inl{(Ao.test.at(Nt.Test.none{}, Nt.Wds.get(ls1, 7n+n), Some{Nt.Wd.none{}}, v, Nt.Wd.none{}, Some{True{}}, (%len : Of.Is(ls1, _, v); Of.snoc.new(ls, v)), {==}, {==}), (Nt.Status.memory(), ({==}, {==})))}))))))))}

# The run
# -------

def Same.cell(+ws: T.Mem(), +m: T.Mem(), +a: Nat, +p: Nat, +le: Gc.Le(p, a)) -> S.Same.below(p, m, Nt.Mem.put(ws, m, a)):
  Me.put.low(ws, p, m, a, 0n, (%Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : Gc.Le(_, a); le))

# LEMMA: the same with the frame that F is, and the cell that was made
def with.made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +it: B.Item,
  +vs: Fl.Val, +fk: Nt.Fn, +c24: Word(24n), +ec: {Word.to_nat(24n, c24) == Fl.Val.length(vs) : Nat}, +lv: Si.Leaves(Oi.Entries(vs, mask, name, c24), Ns.Names.of(ns, us), it), +fv: Gc.Le(Fl.Val.length(vs), 31n), +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat},
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +sums: Oo.Sums(pays, Nat.add(2n+n, Gc.Regs.hp(r))), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()),
  +space: Sb.Space(y, l, max, Nat.add(Op.Want(), Hp.Regs.free(y, Op.Regs(n, r)))), +sj: Gc.Le(1n+j, q), +steps: Gc.Le(S.Steps(Nat.add(S.Count(Oi.Entries(vs, mask, name, c24)), most), ns), q), +s33: Gc.Le(33n, q), +sm: Gc.Le(2n+max, q),
  -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+z: Nt.Res -> @+d9: Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9),
  made: Made(y, l, max, f, h, ws, m, r, g, new, old, n), +live1: Hp.Live(y, l, max, Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old)), +ecap: Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r)), +epg: {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(Hp.Regs.lim(r), Gc.Regs.end(r)), +fend: Gc.Le(Hp.Regs.free(y, Op.Regs(n, r)), Gc.Regs.end(r)),
  w: Fr.Where(y, fk, vs, Op.Mem(n, f, h, ws, m, r), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), k)) ->
  Or.Offers(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), Some{it}, Op.Mem(n, f, h, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), t, Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), j, a, c, xs, q, fs,
    Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs), Lo):
  match made w:
    case Tuple{+em, _} Tuple{+af, Tuple{+uf, Tuple{+ek, Tuple{+ehd, Tuple{+bef, +held}}}}}:
      +hp = Gc.Regs.hp(r)
      +r1 = Op.Regs(n, r)
      +m1 = Op.Mem(n, f, h, ws, m, r)
      +new2 = New(y, n, r, new)
      +old2 = Old(y, n, r, old)
      +p = Hp.Regs.free(y, r1)
      +rs = Fr.Back(vs, Nil{})
      +end = Gc.Regs.end(r)
      +k0 = {Nt.Wd.ptr{Nt.Cell.frame{}, False{}, af, uf} : Nt.Wd}
      +start = Rt.Layout.start(y)
      +er = {Equal.trans(Nat, Lv.len(rs), Nat.add(Fl.Val.length(vs), 0n), Fl.Val.length(vs), Fr.back.len(vs, Nil{}), K.add.zero(Fl.Val.length(vs))) : {Lv.len(rs) == Fl.Val.length(vs) : Nat}}
      +fv2 = {(%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : Gc.Le(_, 31n); fv) : Gc.Le(Lv.len(rs), 31n)}
      +hs = {Sb.hp.start(y, r, new, old, fit) : Gc.Le(start, hp)}
      +ps = {Sb.free.start(y, fine, r1, new2, old2, Wr.live.fit(y, l, max, r1, g, new2, old2, live1)) : Gc.Le(start, p)}
      +same = {Same.cell(Op.Cell(n, f, h, ws), m, hp, start, hs) : S.Same.below(start, m, m1)}
      +e40 = {K.le.trans(40n, start, end, after, K.le.trans(start, p, end, ps, fend)) : Gc.Le(40n, end)}
      +has2 = {(%ek : Op.Call.has(Op.Call{ws, _, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls); has) : Op.Call.has(Op.Call{ws, k0, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls)}
      +l1 = Nt.Wds.snoc(ls, Op.Ptr(hp))
      +l2 = Nt.Wds.snoc(l1, Nt.Wd.adr{p})
      +l3 = Nt.Wds.snoc(l2, Nt.Wd.num{Lv.len(rs)})
      +c1 = {Op.Call{ws, k0, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h} : Op.Call}
      +n1 = {Equal.trans(Nat, Nv.Wds.length(l1), 1n+Nv.Wds.length(ls), 5n+n, Of.snoc.len(ls, Op.Ptr(hp)), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(ls), 4n+n, len)) : {Nv.Wds.length(l1) == 5n+n : Nat}}
      +n2 = {Equal.trans(Nat, Nv.Wds.length(l2), 1n+Nv.Wds.length(l1), 6n+n, Of.snoc.len(l1, Nt.Wd.adr{p}), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(l1), 5n+n, n1)) : {Nv.Wds.length(l2) == 6n+n : Nat}}
      +n3 = {Equal.trans(Nat, Nv.Wds.length(l3), 1n+Nv.Wds.length(l2), 7n+n, Of.snoc.len(l2, Nt.Wd.num{Lv.len(rs)}), Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(l2), 6n+n, n2)) : {Nv.Wds.length(l3) == 7n+n : Nat}}
      +bef2 = {(%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : Gc.Le(2n+Nat.add(_, af), p); bef) : Gc.Le(2n+Nat.add(Lv.len(rs), af), p)}
      +hp1 = {L.snd({Hp.Regs.lim(r1) == Hp.Regs.lim(r) : Nat}, {Gc.Regs.hp(r1) == Nat.add(2n+n, hp) : Nat}, L.snd({Gc.Regs.end(r1) == end : Nat}, Gc.And({Hp.Regs.lim(r1) == Hp.Regs.lim(r) : Nat}, {Gc.Regs.hp(r1) == Nat.add(2n+n, hp) : Nat}), at.end(r, Nat.add(2n+n, hp)))) : {Gc.Regs.hp(r1) == Nat.add(2n+n, hp) : Nat}}
      with.ask(y, fine, l, max, b, fs, ns, o, linked, nf, us, pays, d, n, ws, f, name, mask, h, it, rs, c24, (%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : {Word.to_nat(24n, c24) == _ : Nat}; ec), lv, l3, af, uf,
        Op.call.snoc(c1, n, l2, Nt.Wd.num{Lv.len(rs)}, Op.call.snoc(c1, n, l1, Nt.Wd.adr{p}, Op.call.snoc(c1, n, ls, Op.Ptr(hp), has2))), n3, m1, r1, g, new2, old2, Wr.live.fit(y, l, max, r1, g, new2, old2, live1), t, Op.Ptr(hp), q, a, c, xs, j,
        Om.table.below(xs, start, m, m1, a, c, lo, past, same, tab), fput, flev, lo, K.le.trans(Nat.add(c, Nat.add(a, c)), start, p, past, ps), K.le.trans(40n, start, p, after, ps), hi, far, sj, fw,
        Of.snoc.old(l2, 5n+n, Nt.Wd.adr{p}, Nt.Wd.num{Lv.len(rs)}, (%n1 : Of.Is(l2, _, Nt.Wd.adr{p}); Of.snoc.new(l1, Nt.Wd.adr{p}))), Of.snoc.old(l2, 4n+n, Op.Ptr(hp), Nt.Wd.num{Lv.len(rs)}, Of.snoc.old(l1, 4n+n, Op.Ptr(hp), Nt.Wd.adr{p}, (%len : Of.Is(l1, _, Op.Ptr(hp)); Of.snoc.new(ls, Op.Ptr(hp))))),
        (%n2 : Of.Is(l3, _, Nt.Wd.num{Lv.len(rs)}); Of.snoc.new(l2, Nt.Wd.num{Lv.len(rs)})),
        Equal.trans(Nt.Wd, Nt.Mem.get(m1, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{t}, Ot.below.get(start, m, m1, 26n, K.le.trans(27n, 40n, start, {==}, after), same), ht), few,
        Equal.trans(Nt.Wd, Nt.Mem.get(m1, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, Ot.below.get(start, m, m1, 25n, K.le.trans(26n, 40n, start, {==}, after), same), hd), dm, (%Equal.sym(Nat, Gc.Regs.hp(r1), Nat.add(2n+n, hp), hp1) : Oo.Sums(pays, _); sums), held, bef2, fv2, most,
        Equal.trans(Nt.Wd, Nt.Mem.get(m1, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{most}, Ot.below.get(start, m, m1, 38n, K.le.trans(39n, 40n, start, {==}, after), same), hm), mm, steps, s33,
        Sb.free.fits(y, fine, l, max, r1, g, new2, old2, live1, Op.Want(), ({==}, {==})), Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs),
        +z => next => Do.fun.run(Ma.Fun.offer(b, bs, y, pays, n), q, ls, R.St(m, r, g), fs, z, fo, (%Equal.sym(Nat, Nv.Wds.length(ls), 4n+n, len) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)),
          Op.open.does(y, fine, l, max, b, bs, pays, n, ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h, ls, has, len, t, few, m, r, g, end, {==}, epg, ecap, K.le.trans(39n, 40n, end, {==}, e40), ht, room, le, em, new2, old2, live1, af, uf, Lv.len(rs), fk, ek,
            (%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : {Nt.Mem.get(m1, af) == Nt.Wd.hdr{2n+_, fk} : Nt.Wd}; ehd), fv2,
            K.le.trans(1n+af, 2n+Nat.add(Lv.len(rs), af), end, K.le.trans(1n+af, 2n+af, 2n+Nat.add(Lv.len(rs), af), L.le.up(1n, 1n+af), L.le.up(Lv.len(rs), af)), K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, bef2, fend)), q, fs, z, next)),
        Lo, +z => +d9 => +x9 => +us9 => +t9 => h9 => goto(z, Op.open.does(y, fine, l, max, b, bs, pays, n, ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h, ls, has, len, t, few, m, r, g, end, {==}, epg, ecap, K.le.trans(39n, 40n, end, {==}, e40), ht, room, le, em, new2, old2, live1, af, uf, Lv.len(rs), fk, ek,
            (%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : {Nt.Mem.get(m1, af) == Nt.Wd.hdr{2n+_, fk} : Nt.Wd}; ehd), fv2,
            K.le.trans(1n+af, 2n+Nat.add(Lv.len(rs), af), end, K.le.trans(1n+af, 2n+af, 2n+Nat.add(Lv.len(rs), af), L.le.up(1n, 1n+af), L.le.up(Lv.len(rs), af)), K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, bef2, fend)), q, fs, z, d9), x9, us9, t9, Op.open.ends(y, fine, l, max, b, bs, pays, n, ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h, ls, has, len, t, few, m, r, g, end, {==}, epg, ecap, K.le.trans(39n, 40n, end, {==}, e40), ht, room, le, em, new2, old2, live1, af, uf, Lv.len(rs), fk, ek,
            (%Equal.sym(Nat, Lv.len(rs), Fl.Val.length(vs), er) : {Nt.Mem.get(m1, af) == Nt.Wd.hdr{2n+_, fk} : Nt.Wd}; ehd), fv2,
            K.le.trans(1n+af, 2n+Nat.add(Lv.len(rs), af), end, K.le.trans(1n+af, 2n+af, 2n+Nat.add(Lv.len(rs), af), L.le.up(1n, 1n+af), L.le.up(Lv.len(rs), af)), K.le.trans(2n+Nat.add(Lv.len(rs), af), p, end, bef2, fend)), q, fs, z, d9, x9, us9, t9, h9)),
        Sb.ensured(y, fine, l, max, q, Nat.add(Op.Want(), p), m1, r1, g, new2, old2, fs, fe, live1, space, sm))

def with.live(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +f: Nt.Fn, +h: Nt.Fn, +ws: T.Mem(), +n: Nat, +vs: Fl.Val, +fk: Nt.Fn, +rest: List<&2, Fl.Frame>, +k: Nt.Wd,
  +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, rest}), m, new, old, k), +live1: Hp.Live(y, l, max, Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old)), +keeps: Ah.Keeps(m, new, old, Op.Mem(n, f, h, ws, m, r), New(y, n, r, new), Old(y, n, r, old))) ->
  Fr.Where(y, fk, vs, Op.Mem(n, f, h, ws, m, r), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), k):
  Fr.open(y, fine, K.le.trans(4n, 40n, Rt.Layout.start(y), {==}, after), l, max, Op.Mem(n, f, h, ws, m, r), Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old), live1, fk, vs, rest, good, k,
    Ah.keep(Re.Frames.tree(Con{Fl.Frame{fk, vs}, rest}), m, new, old, Op.Mem(n, f, h, ws, m, r), New(y, n, r, new), Old(y, n, r, old), keeps, k, hold))

def free.at(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +a: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, Hp.Regs.at(r, a), new, old), +le: Gc.Le(a, Hp.Regs.lim(r)), e: Gc.And({Gc.Regs.end(Hp.Regs.at(r, a)) == Gc.Regs.end(r) : Nat}, Gc.And({Hp.Regs.lim(Hp.Regs.at(r, a)) == Hp.Regs.lim(r) : Nat}, {Gc.Regs.hp(Hp.Regs.at(r, a)) == a : Nat}))) -> Gc.Le(Hp.Regs.free(y, Hp.Regs.at(r, a)), Gc.Regs.end(r)):
  (+e1, (+e2, +e3)) = e
  +s = Hp.Regs.at(r, a)
  %e1 : Gc.Le(Hp.Regs.free(y, s), _)
  free.end(Hp.Regs.is_small(y, s), y, fine, s, new, old, fit, {==}, (%Equal.sym(Nat, Hp.Regs.lim(s), Hp.Regs.lim(r), e2) : Gc.Le(Gc.Regs.hp(s), _); %Equal.sym(Nat, Gc.Regs.hp(s), a, e3) : Gc.Le(_, Hp.Regs.lim(r)); le))

def at.hp(r: Gc.Regs, +a: Nat, +k: Nat, h: {Nt.Nat.fits(Nat.add(k, Gc.Regs.hp(Hp.Regs.at(r, a)))) == True{} : Bool}) -> {Nt.Nat.fits(Nat.add(k, a)) == True{} : Bool}:
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# LEMMA: the same, when the entries have an item
def offer.run(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn, +it: B.Item,
  +vs: Fl.Val, +fk: Nt.Fn, +rest: List<&2, Fl.Frame>, +c24: Word(24n), +ec: {Word.to_nat(24n, c24) == Fl.Val.length(vs) : Nat}, +lv: Si.Leaves(Oi.Entries(vs, mask, name, c24), Ns.Names.of(ns, us), it), +fv: Gc.Le(Fl.Val.length(vs), 31n), +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +ls: T.Mem(),
  +ew: {Nv.Wds.length(ws) == n : Nat}, +has: Op.Call.has(Op.Call{ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +fn: Gc.Le(n, Ma.Args.most()),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +tree: Gc.Tree, +holds: Ah.Holds.all(tree, m, new, old, Op.Cell(n, f, h, ws)), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, rest}), m, new, old, k), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)),
  +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +pf: Oo.Fine(pays), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()),
  +space: Sb.Space(y, l, max, Nat.add(Op.Want(), Hp.Regs.free(y, Op.Regs(n, r)))), +sj: Gc.Le(1n+j, q), +steps: Gc.Le(S.Steps(Nat.add(S.Count(Oi.Entries(vs, mask, name, c24)), most), ns), q), +s33: Gc.Le(33n, q), +sm: Gc.Le(2n+max, q),
  -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+z: Nt.Res -> @+d9: Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9)) ->
  Or.Offers(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), Some{it}, Op.Mem(n, f, h, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), t, Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), j, a, c, xs, q, fs,
    Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs), Lo):
  +made = {made.of(y, fine, l, max, f, h, ws, m, r, g, new, old, tree, live, n, ew, fn, holds, room) : Made(y, l, max, f, h, ws, m, r, g, new, old, n)}
  +live1 = made.live(y, l, max, f, h, ws, m, r, g, new, old, n, made)
  +r1 = Op.Regs(n, r)
  +new2 = New(y, n, r, new)
  +old2 = Old(y, n, r, old)
  +fit1 = Wr.live.fit(y, l, max, r1, g, new2, old2, live1)
  +fb = {Sb.free.fits(y, fine, l, max, r1, g, new2, old2, live1, Oo.Far(), Ft.upto.of(Oo.Far(), Gc.Ask.most(), Oo.far.le())) : {Nt.Nat.fits(Nat.add(Oo.Far(), Hp.Regs.free(y, r1))) == True{} : Bool}}
  +sums = {(at.hp(r, Nat.add(2n+n, Gc.Regs.hp(r)), Oo.Far(), Sg.fits.less(Nat.add(Oo.Far(), Gc.Regs.hp(r1)), Nat.add(Oo.Far(), Hp.Regs.free(y, r1)), K.le.mono(Oo.Far(), Gc.Regs.hp(r1), Hp.Regs.free(y, r1), Sb.free.hp(y, fine, r1, new2, old2, fit1)), fb)), pf) : Oo.Sums(pays, Nat.add(2n+n, Gc.Regs.hp(r)))}
  +fit = Wr.live.fit(y, l, max, r, g, new, old, live)
  +pg = {Gr.live.pages(y, l, max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  with.made(y, fine, after, l, max, b, bs, fs, ns, o, linked, nf, us, pays, d, n, ws, k, f, name, mask, h, it, vs, fk, c24, ec, lv, fv, ls, has, len, m, r, g, new, old, fit, room, t, few, q, a, c, xs, j, tab, fo, fe, fput, flev, fw, lo, past, hi, far, ht, hd, dm, sums, most, hm, mm, space, sj, steps, s33, sm, Lo, goto, made, live1,
    En.cap.of(g, Gc.Regs.end(r), Gr.live.engine(y, l, max, r, g, new, old, live), pg), pg, Sw.lim.end(y, fine, r, new, old, fit), free.at(y, fine, r, Nat.add(2n+n, Gc.Regs.hp(r)), New(y, n, r, new), Old(y, n, r, old), Wr.live.fit(y, l, max, Op.Regs(n, r), g, New(y, n, r, new), Old(y, n, r, old), live1), room, at.end(r, Nat.add(2n+n, Gc.Regs.hp(r)))),
    with.live(y, fine, after, l, max, m, r, g, new, old, f, h, ws, n, vs, fk, rest, k, good, hold, live1, made.keeps(y, l, max, f, h, ws, m, r, g, new, old, n, made)))

def count.from(+vs: Fl.Val, h: Oc.Counted(2n+Fl.Val.length(vs))) -> Hp.Ex(Word(24n), c => {Word.to_nat(24n, c) == Fl.Val.length(vs) : Nat}):
  (+c, +e) = h
  (c, Equal.trans(Nat, Word.to_nat(24n, c), Nat.sub(Fl.Val.length(vs), 0n), Fl.Val.length(vs), e, K.sub.zero(Fl.Val.length(vs))))

def with.count(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn,
  +vs: Fl.Val, +fk: Nt.Fn, +rest: List<&2, Fl.Frame>, +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +ls: T.Mem(),
  +ew: {Nv.Wds.length(ws) == n : Nat}, +has: Op.Call.has(Op.Call{ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +fn: Gc.Le(n, Ma.Args.most()),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +tree: Gc.Tree, +holds: Ah.Holds.all(tree, m, new, old, Op.Cell(n, f, h, ws)), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, rest}), m, new, old, k), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)),
  +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +pf: Oo.Fine(pays), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()),
  +space: Sb.Space(y, l, max, Nat.add(Op.Want(), Hp.Regs.free(y, Op.Regs(n, r)))), +sj: Gc.Le(1n+j, q), +steps: Gc.Le(S.Steps(Nat.add(1n+Fl.Val.length(vs), most), ns), q), +s33: Gc.Le(33n, q), +sm: Gc.Le(2n+max, q), -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+z: Nt.Res -> @+d9: Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9),
  cw: Hp.Ex(Word(24n), c => {Word.to_nat(24n, c) == Fl.Val.length(vs) : Nat})) ->
  Or.Offers(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), Some{Oi.Call(fk, vs, mask)}, Op.Mem(n, f, h, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), t, Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), j, a, c, xs, q, fs,
    Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs), Lo):
  (+c24, +ec) = cw
  +ei = {(Oi.item.is(vs, mask, name, c24, ec, Ns.Names.of(ns, us), Nil{}, fk, ef), Unit{}) : Si.Leaves(Oi.Entries(vs, mask, name, c24), Ns.Names.of(ns, us), Oi.Call(fk, vs, mask))}
  +rs = Fr.Back(vs, Nil{})
  +en = {Equal.trans(Nat, S.Count(Oi.Entries(vs, mask, name, c24)), 1n+Lv.len(rs), 1n+Fl.Val.length(vs), Ow.stack.count(rs, mask, name, c24), Equal.cong(Nat, Nat, x => 1n+x, Lv.len(rs), Fl.Val.length(vs),
      Equal.trans(Nat, Lv.len(rs), Nat.add(Fl.Val.length(vs), 0n), Fl.Val.length(vs), Fr.back.len(vs, Nil{}), K.add.zero(Fl.Val.length(vs))))) : {S.Count(Oi.Entries(vs, mask, name, c24)) == 1n+Fl.Val.length(vs) : Nat}}
  +st = {(%Equal.sym(Nat, S.Count(Oi.Entries(vs, mask, name, c24)), 1n+Fl.Val.length(vs), en) : Gc.Le(S.Steps(Nat.add(_, most), ns), q); steps) : Gc.Le(S.Steps(Nat.add(S.Count(Oi.Entries(vs, mask, name, c24)), most), ns), q)}
  offer.run(y, fine, after, l, max, b, bs, fs, ns, o, linked, nf, us, pays, d, n, ws, k, f, name, mask, h, Oi.Call(fk, vs, mask), vs, fk, rest, c24, ec, ei, fv, good, ls, ew, has, len, fn, m, r, g, new, old, live, tree, holds, hold, room, t, few, q, a, c, xs, j, tab, fo, fe, fput, flev, fw, lo, past, hi, far, ht, hd, dm, pf, most, hm, mm, space, sj, st, s33, sm, Lo, goto)

# FACT: the run of Fun.offer. Lo holds of each goto that ends a way through the code (tail_run.bend), so of that to the call. The locals ls are the n words ws of the call, the frame k of the function fk and its values vs last, and
# then the function f of the call and the name, the mask and the cut h of the frame.
# Either main has no memory, which only a run of a memory that is not known can come to; or it goes on with the call and only numbers
# are new; or the step ends, the host reads the fork of the ticket t with the block bs, and bs says the call of fk with these values, those
# that do not go over as holes
def offer.fork(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +b: Nat, +bs: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Ma.Code.block(b), ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: U32, +mask: U32, +h: Nt.Fn,
  +vs: Fl.Val, +fk: Nt.Fn, +rest: List<&2, Fl.Frame>, +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +ls: T.Mem(),
  +ew: {Nv.Wds.length(ws) == n : Nat}, +has: Op.Call.has(Op.Call{ws, k, f, Fs.Wd.u32(name), Fs.Wd.u32(mask), h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +fn: Gc.Le(n, Ma.Args.most()),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +tree: Gc.Tree, +holds: Ah.Holds.all(tree, m, new, old, Op.Cell(n, f, h, ws)), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, rest}), m, new, old, k), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)),
  +t: Nat, +few: Gc.Le(t, Ma.Open.most()), +q: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +flev: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Ma.Code.codec(b), fs),
  +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +dm: Gc.Le(d, Oo.Far()), +pf: Oo.Fine(pays), +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()),
  +space: Sb.Space(y, l, max, Nat.add(Op.Want(), Hp.Regs.free(y, Op.Regs(n, r)))), +sj: Gc.Le(1n+j, q), +steps: Gc.Le(S.Steps(Nat.add(1n+Fl.Val.length(vs), most), ns), q), +s33: Gc.Le(33n, q), +sm: Gc.Le(2n+max, q),
  -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+z: Nt.Res -> @+d9: Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, z, d9, x9, us9, t9) -> Lo(x9)(us9)(t9)) ->
  Or.Offers(y, l, max, pays, d, n, ws, f, Ns.Names.of(ns, us), Some{Oi.Call(fk, vs, mask)}, Op.Mem(n, f, h, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), t, Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), New(y, n, r, new), Old(y, n, r, old), j, a, c, xs, q, fs,
    Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs), Lo):
  with.count(y, fine, after, l, max, b, bs, fs, ns, o, linked, nf, us, pays, d, n, ws, k, f, name, mask, h, vs, fk, rest, ef, fv, good, ls, ew, has, len, fn, m, r, g, new, old, live, tree, holds, hold, room, t, few, q, a, c, xs, j, tab, fo, fe, fput, flev, fw, lo, past, hi, far, ht, hd, dm, pf, most, hm, mm, space, sj, steps, s33, sm, Lo, goto, count.from(vs, Oc.counted(2n+Fl.Val.length(vs), Op.few.of(Fl.Val.length(vs), fv))))

def full.does(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end),
  +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +t: Nat, +full: Gc.Le(1n+Ma.Open.most(), t), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +q: Nat, +fs: R.Funs()) ->
  Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, Oa.Off(pays, d, n, ws, f, m, r, g, q, fs)):
  match r room le sums:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full2, +end2, +nx} +room +le +sums:
      +rs = {Gc.Regs{hp, lim, from, to, top, full2, end2, nx} : Gc.Regs}
      +x = {Nat.add(2n+n, hp) : Nat}
      Inr{(Ao.test.at(Nt.Test.lt{}, Nt.State.exp(R.St(m, rs, g), Rt.Reg(1n), ls), Nt.State.exp(R.St(m, rs, g), Rt.Plus(Rt.Reg(0n), Rt.N(2n+n)), ls), Nt.Wd.adr{lim}, Nt.Wd.adr{x}, Some{False{}}, {==}, O.plus(hp, 2n+n, Ft.below(x, end, cap, K.le.trans(x, lim, end, room, le))), O.lt.no(lim, x, room)),
        Inl{(R.test.of(m, rs, g, ls, Nt.Test.lt{}, Rt.N(Ma.Open.most()), Ma.Low.get(26n), Ma.Open.most(), t, True{}, {==}, Sp.low.exp(m, rs, g, end, pg, ls, 26n, t, K.le.trans(27n, 39n, end, {==}, low), ht), O.less.yes(Ma.Open.most(), t, full)),
          Oa.off.does(pays, d, n, ws, k, f, name, mask, h, ls, has, m, rs, g, end, pg, low, q, fs, dist, Oo.sums.at(pays, Gc.Regs.hp(Gc.Regs{hp, lim, from, to, top, full2, end2, nx}), Gc.Regs.hp(rs), {==}, sums)))})}

# its way ends with the goto to the call
def full.ends(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end),
  +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +t: Nat, +full: Gc.Le(1n+Ma.Open.most(), t), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +q: Nat, +fs: R.Funs()) ->
  Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs, y, pays, n)), q, ls, R.St(m, r, g), fs, Oa.Off(pays, d, n, ws, f, m, r, g, q, fs), full.does(b, bs, y, pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, cap, low, room, le, t, full, ht, dist, sums, q, fs), Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g)):
  match r room le sums:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full2, +end2, +nx} +room +le +sums:
      +rs = {Gc.Regs{hp, lim, from, to, top, full2, end2, nx} : Gc.Regs}
      Oa.off.ends(pays, d, n, ws, k, f, name, mask, h, ls, has, m, rs, g, end, pg, low, q, fs, dist, Oo.sums.at(pays, Gc.Regs.hp(Gc.Regs{hp, lim, from, to, top, full2, end2, nx}), Gc.Regs.hp(rs), {==}, sums))

# FACT: when all tickets are out, main goes on with the call and makes no cell
def offer.full(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end),
  +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +t: Nat, +full: Gc.Le(1n+Ma.Open.most(), t), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +q: Nat, +fs: R.Funs(),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}) -> {Gc.Fn.run(1n+q, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs) == Oa.Off(pays, d, n, ws, f, m, r, g, q, fs) : Nt.Res}:
  Do.fun.run(Ma.Fun.offer(b, bs, y, pays, n), q, ls, R.St(m, r, g), fs, Oa.Off(pays, d, n, ws, f, m, r, g, q, fs), fo, (%Equal.sym(Nat, Nv.Wds.length(ls), 4n+n, len) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)),
    full.does(b, bs, y, pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, cap, low, room, le, t, full, ht, dist, sums, q, fs))


# FACT: with no step it has too few
def full.zero(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +d: Nat, +n: Nat, +ws: T.Mem(), +k: Nt.Wd, +f: Nt.Fn, +name: Nt.Wd, +mask: Nt.Wd, +h: Nt.Fn, +ls: T.Mem(), +has: Op.Call.has(Op.Call{ws, k, f, name, mask, h}, n, ls), +len: {Nv.Wds.length(ls) == 4n+n : Nat}, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end),
  +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +le: Gc.Le(Hp.Regs.lim(r), end), +t: Nat, +full: Gc.Le(1n+Ma.Open.most(), t), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +dist: Oo.Dist(pays, m, d), +sums: Oo.Sums(pays, Gc.Regs.hp(r)), +q: Nat, +fs: R.Funs(),
  +fo: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}) ->
  {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}, ls, R.St(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  Tr.fun.zero(Ma.Fun.offer(b, bs, y, pays, n), q, ls, R.St(m, r, g), fs, Oa.Off(pays, d, n, ws, f, m, r, g, q, fs), fo, (%Equal.sym(Nat, Nv.Wds.length(ls), 4n+n, len) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)), full.does(b, bs, y, pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, cap, low, room, le, t, full, ht, dist, sums, q, fs), Nt.Wd.hdr{2n+n, f}, ws, R.St(Oo.Mem(pays, m, r, d), Oo.Regs(pays, r, d), g), full.ends(b, bs, y, pays, d, n, ws, k, f, name, mask, h, ls, has, m, r, g, end, pg, cap, low, room, le, t, full, ht, dist, sums, q, fs))
