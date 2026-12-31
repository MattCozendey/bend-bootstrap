# roles: a helper ends a step
# ===========================
#
# Fun.finish of worker.bend: the calls of this step that are done are in Reg.next. The step ends with a message that says for each of
# them that it is ready, with a block that means its value, or that there is no value. The word w stays in Reg.next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../message.bend as Ms
import ../block.bend as Bl
import ../worker.bend as Wk
import ../codec.bend as Cd
import ./names_spec.bend as Ns
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./block_spec.bend as S
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_ask.bend as Sa
import ./said_rows.bend as Sr
import ./said_wait.bend as Sw
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om
import ./pack_spec.bend as Ps
import ./pack_write.bend as Pw
import ./pack_words.bend as Pd
import ./pack_step.bend as Pp
import ./pack_end.bend as Pe
import ./pack_inv.bend as Pi
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_new.bend as Nw
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../main.bend as Ma
import ./pack_run.bend as Pr
import ./pack_loop.bend as Pl
import ./pack_all.bend as Pa

# Where the fields and the blocks start
# -------------------------------------

def Mid(+y: Rt.Layout, +r: Gc.Regs, +c: Nat) -> Nat:
  Nat.add(1n+Nat.mul(3n, c), Hp.Regs.free(y, r))

def B0(+y: Rt.Layout, +r: Gc.Regs, +c: Nat) -> Nat:
  Nat.add(Nat.mul(5n, c), Mid(y, r, c))

def Room() -> Nat:
  Nat.mul(5n, Wk.Done.most())

def cost.mul(ds: Ps.Calls(), +k: Nat) -> {Pi.Cost(ds, k) == Nat.mul(Pi.Cost(ds, 1n), k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(k, n), Pi.Cost(rest, k), Nat.mul(Pi.Cost(rest, 1n), k), cost.mul(rest, k))

# k words for each of c calls
def cost.of(+ds: Ps.Calls(), +k: Nat, +c: Nat, +ec: {Pi.Cost(ds, 1n) == c : Nat}) -> {Pi.Cost(ds, k) == Nat.mul(k, c) : Nat}:
  %ec : {Pi.Cost(ds, k) == Nat.mul(k, _) : Nat}
  Equal.trans(Nat, Pi.Cost(ds, k), Nat.mul(Pi.Cost(ds, 1n), k), Nat.mul(k, Pi.Cost(ds, 1n)), cost.mul(ds, k), Li.mul.flip(Pi.Cost(ds, 1n), k))

def times.le(+k: Nat, +c: Nat, +few: Gc.Le(c, 64n)) -> Gc.Le(Nat.mul(k, c), Nat.mul(64n, k)):
  %Li.mul.flip(c, k) : Gc.Le(_, Nat.mul(64n, k))
  L.le.mul(c, 64n, k, few)

def keep.free(+y: Rt.Layout, r: Gc.Regs, +w: Nt.Wd) -> {Hp.Regs.free(y, Hp.Regs.keep(r, w)) == Hp.Regs.free(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def self.keep(r: Gc.Regs, +w: Nt.Wd) -> {Hp.Regs.ended(Hp.Regs.keep(r, w), Gc.Regs.end(r)) == Hp.Regs.keep(r, w) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def keep.fit(+y: Rt.Layout, r: Gc.Regs, +w: Nt.Wd, +new: Lv.Spots(), +old: Lv.Spots(), fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Regs.fit(y, Hp.Regs.keep(r, w), new, old):
  match r fit:
    case Gc.Regs{_, _, _, _, _, _, _, _} fit:
      fit

def room.le(+a: Nat, +want: Nat, +c: Nat, +h: Nat, +room: Nat, +le: Gc.Le(room, want)) -> Gc.Le(Nat.add(room, h), Nat.add(a, Nat.add(want, Nat.add(c, h)))):
  L.lin([a, want, c, h, room], L.P{L.V{4n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}, [L.F{L.V{4n}, L.V{1n}}], (le, Unit{}), {==})

# Numbers
# -------

def times.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ls: T.Mem(), +c: Nat, +k: Nat, +le: Gc.Le(35n, end), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +f: {Nt.Nat.fits(Nat.mul(k, c)) == True{} : Bool}) -> R.Num(m, r, g, ls, Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(k)}, Nat.mul(k, c)):
  Ao.op.at(Nt.Op.mul{}, Nt.State.exp(R.St(m, r, g), Ma.Low.get(34n), ls), Some{Nt.Wd.num{k}}, Nt.Wd.num{c}, Nt.Wd.num{k}, Some{Nt.Wd.num{Nat.mul(k, c)}}, Sp.low.exp(m, r, g, end, pg, ls, 34n, c, le, hc), {==}, Ao.mul(c, k, f))

def mid.exp(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +ls: T.Mem(), +c: Nat, +le: Gc.Le(35n, end), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd},
  +f3: {Nt.Nat.fits(Nat.mul(3n, c)) == True{} : Bool}, +f4: {Nt.Nat.fits(1n+Nat.mul(3n, c)) == True{} : Bool}, +fm: {Nt.Nat.fits(Mid(y, r, c)) == True{} : Bool}) ->
  {Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.Exp.free(y), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(3n)}, Rt.N(1n)}), ls) == Some{Nt.Wd.adr{Mid(y, r, c)}} : Maybe<&2, Nt.Wd>}:
  +e3 = {Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(3n)} : Nt.Exp}
  Ao.op.at(Nt.Op.plus{}, Nt.State.exp(R.St(m, r, g), Rt.Exp.free(y), ls), Nt.State.exp(R.St(m, r, g), Nt.Exp.op{Nt.Op.add{}, e3, Rt.N(1n)}, ls), Nt.Wd.adr{Hp.Regs.free(y, r)}, Nt.Wd.num{1n+Nat.mul(3n, c)}, Some{Nt.Wd.adr{Mid(y, r, c)}}, Hp.free(y, fine, l, max, m, r, g, new, old, live, ls),
    Ao.op.at(Nt.Op.add{}, Nt.State.exp(R.St(m, r, g), e3, ls), Some{Nt.Wd.num{1n}}, Nt.Wd.num{Nat.mul(3n, c)}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+Nat.mul(3n, c)}}, times.exp(m, r, g, end, pg, ls, c, 3n, le, hc, f3), {==}, O.add(Nat.mul(3n, c), 1n, f4)), O.plus(Hp.Regs.free(y, r), 1n+Nat.mul(3n, c), fm))

def b0.exp(+y: Rt.Layout, +r0: Gc.Regs, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +a: Nt.Wd, +b: Nt.Wd, +d: Nt.Wd, +c: Nat, +le: Gc.Le(35n, end), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +f5: {Nt.Nat.fits(Nat.mul(5n, c)) == True{} : Bool}, +fb: {Nt.Nat.fits(B0(y, r0, c)) == True{} : Bool}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(1n), Rt.L(2n), Rt.L(2n), Rt.Plus(Rt.L(2n), Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(5n)}), Rt.L(2n), Rt.N(0n)], [a, b, Nt.Wd.adr{Mid(y, r0, c)}, d]) == Some{Pp.Args(b, Mid(y, r0, c), Mid(y, r0, c), B0(y, r0, c), Mid(y, r0, c), 0n)} : Maybe<&2, T.Mem()>}:
  +h = {Nt.Wd.adr{Mid(y, r0, c)} : Nt.Wd}
  +ls = {[a, b, h, d] : T.Mem()}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.L(2n), Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(5n)}), ls), Some{Nt.Wd.adr{B0(y, r0, c)}},
      Ao.op.at(Nt.Op.plus{}, Some{h}, Nt.State.exp(R.St(m, r, g), Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(5n)}, ls), h, Nt.Wd.num{Nat.mul(5n, c)}, Some{Nt.Wd.adr{B0(y, r0, c)}}, {==}, times.exp(m, r, g, end, pg, ls, c, 5n, le, hc, f5), O.plus(Mid(y, r0, c), Nat.mul(5n, c), fb))) :
    {Nt.Wds.cons(Some{b}, Nt.Wds.cons(Some{h}, Nt.Wds.cons(Some{h}, Nt.Wds.cons(_, Some{[h, Nt.Wd.num{0n}]})))) == Some{Pp.Args(b, Mid(y, r0, c), Mid(y, r0, c), B0(y, r0, c), Mid(y, r0, c), 0n)} : Maybe<&2, T.Mem()>}
  {==}

# The run
# -------

def Next.code(+b: Nat) -> Nt.Ins:
  Wk.Ins.ensure(Rt.L(2n), Room(), 3n, Rt.Go(Wk.Code.pack(b), [Rt.L(1n), Rt.L(2n), Rt.L(2n), Rt.Plus(Rt.L(2n), Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(5n)}), Rt.L(2n), Rt.N(0n)]))

# LEMMA: the code up to where the helper asks for memory
def first.does(+y: Rt.Layout, +b: Nat, +w: Nt.Wd, +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +q: Nat, +fs: R.Funs(), +z: Nt.Res, +h: Nat,
  em: {Nt.State.exp(R.St(m, r, g), Rt.Plus(Rt.Exp.free(y), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.mul{}, Ma.Low.get(34n), Rt.N(3n)}, Rt.N(1n)}), [w, Gc.Regs.next(r)]) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>},
  next: Do.Does(Next.code(b), q, [w, Gc.Regs.next(r), Nt.Wd.adr{h}], R.St(m, Hp.Regs.keep(r, w), g), fs, z)) -> Do.Does(Do.Fun.body(Wk.Fun.finish(b, y)), q, [w], R.St(m, r, g), fs, z):
  match r em next:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} em next:
      (nx, ({==}, (Nt.Wd.adr{h}, (em, (w, ({==}, next))))))

def packs.run(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +bn: B.Names, +ds: Ps.Calls(), +k: Nat, +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +j: Nat, +b: Nat, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +run: Nt.Res, +run2: Nt.Res, +e: {run == run2 : Nt.Res}, h: Ps.Packs(y, l, max, bn, ds, k, ns, es, j, b, m, r, new, old, run2)) -> Ps.Packs(y, l, max, bn, ds, k, ns, es, j, b, m, r, new, old, run):
  %Equal.sym(Nt.Res, run, run2, e) : Ps.Packs(y, l, max, bn, ds, k, ns, es, j, b, m, r, new, old, _)
  h

# LEMMA: the run by how Rt.ensure ends
def with.grew(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs,
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +ff0: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.finish(b)}) == Some{Wk.Fun.finish(b, y)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ds: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(ds, 1n) == c : Nat}, +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(y)), +live0: Hp.Live(y, l, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(ds, m, new, old, Hp.Regs.free(y, r), Gc.Regs.next(r)),
  +sp: Sb.Space(y, l, max, Nat.add(Pi.Cost(ds, Pw.V()), Nat.add(Pw.Want(), B0(y, r, c)))), grew: Pr.Grew(y, l, max, Nat.add(Pi.Cost(ds, 1n), 1n+kk), Nat.add(Room(), Mid(y, r, c)), m, Hp.Regs.keep(r, w), Gc.Regs.end(r), g, new, old, fs)) ->
  Ps.Packs(y, l, max, Pr.Bn(nm, us), ds, 0n, Nil{}, Nil{}, 0n, B0(y, r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+Nat.add(Pi.Cost(ds, 1n), 1n+kk), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), fs)):
  match grew:
    case Tuple{+i, Tuple{+end2, Tuple{+live, Tuple{_, Inr{Tuple{+no, +er}}}}}}:
      +q = {Nat.add(Pi.Cost(ds, 1n), 1n+kk) : Nat}
      +q0 = Hp.Regs.free(y, r)
      +h = Mid(y, r, c)
      +b0 = B0(y, r, c)
      +nx = Gc.Regs.next(r)
      +r1 = Hp.Regs.keep(r, w)
      +r2 = Hp.Regs.ended(r1, end2)
      +end = Gc.Regs.end(r)
      +fit = Wr.live.fit(y, l, max, r, g, new, old, live0)
      +fit1 = keep.fit(y, r, w, new, old, fit)
      +pg = Gr.live.pages(y, l, max, r, g, new, old, live0)
      +e35 = {K.le.trans(35n, 40n, end, {==}, K.le.trans(40n, Rt.Layout.start(y), end, after, K.le.trans(Rt.Layout.start(y), Gc.Regs.hp(r), end, Sb.hp.start(y, r, new, old, fit), K.le.trans(Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Nw.hp.most(y, fine, r, new, old, fit), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit)))))) : Gc.Le(35n, end)}
      +m3 = {times.le(3n, c, few) : Gc.Le(Nat.mul(3n, c), 192n)}
      +big = {Sb.free.fits(y, fine, l, max, r, g, new, old, live0, 513n, ({==}, {==})) : {Nt.Nat.fits(Nat.add(513n, q0)) == True{} : Bool}}
      +rl = {L.lin([Nat.mul(3n, c), q0], L.P{L.C{320n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}, L.P{L.C{513n}, L.V{1n}}, [L.F{L.V{0n}, L.C{192n}}], (m3, Unit{}), {==}) : Gc.Le(Nat.add(Room(), h), Nat.add(513n, q0))}
      +fr = {Sg.fits.less(Nat.add(Room(), h), Nat.add(513n, q0), rl, big) : {Nt.Nat.fits(Nat.add(Room(), h)) == True{} : Bool}}
      +fb = {Sg.fits.less(b0, Nat.add(Room(), h), L.le.right(Nat.mul(5n, c), Room(), h, times.le(5n, c, few)), fr) : {Nt.Nat.fits(b0) == True{} : Bool}}
      +fm = {Sg.fits.less(h, Nat.add(Room(), h), L.le.up(Room(), h), fr) : {Nt.Nat.fits(h) == True{} : Bool}}
      +f3 = {Sp.fits.few(Nat.mul(3n, c), 192n, m3, ({==}, {==})) : {Nt.Nat.fits(Nat.mul(3n, c)) == True{} : Bool}}
      +f4 = {Sp.fits.few(1n+Nat.mul(3n, c), 193n, m3, ({==}, {==})) : {Nt.Nat.fits(1n+Nat.mul(3n, c)) == True{} : Bool}}
      +f5 = {Sp.fits.few(Nat.mul(5n, c), 320n, times.le(5n, c, few), ({==}, {==})) : {Nt.Nat.fits(Nat.mul(5n, c)) == True{} : Bool}}
      +em = mid.exp(y, fine, l, max, m, r, g, end, pg, new, old, live0, [w, nx], c, e35, hc, f3, f4, fm)
      +er2 = {(%self.keep(r, w) : {En.Ensure(q, Nat.add(Room(), h), m, _, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, r2, i)} : Nt.Res}; er) : {En.Ensure(q, Nat.add(Room(), h), m, r1, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, r2, i)} : Nt.Res}}
      Inl{(no, (R.St(m, r2, i), Do.fun.run(Wk.Fun.finish(b, y), q, [w], R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, ff0, {==}, first.does(y, b, w, m, r, g, q, fs, Nt.Res.ret{Nt.Status.memory(), R.St(m, r2, i)}, h, em,
        ([Nt.Wd.adr{Nat.add(Room(), h)}], (Nt.Wd.none{}, (R.St(m, r2, i), (Sw.plus.exp(h, Room(), fr), (er2, Inl{({==}, (Nt.Status.memory(), ({==}, {==})))})))))))))}
    case Tuple{+i, Tuple{+end2, Tuple{+live, Tuple{+gr, Inl{Tuple{+want, +er}}}}}}:
      +q = {Nat.add(Pi.Cost(ds, 1n), 1n+kk) : Nat}
      +q0 = Hp.Regs.free(y, r)
      +h = Mid(y, r, c)
      +b0 = B0(y, r, c)
      +nx = Gc.Regs.next(r)
      +r1 = Hp.Regs.keep(r, w)
      +r2 = Hp.Regs.ended(r1, end2)
      +end = Gc.Regs.end(r)
      +fit = Wr.live.fit(y, l, max, r, g, new, old, live0)
      +fit1 = keep.fit(y, r, w, new, old, fit)
      +pg = Gr.live.pages(y, l, max, r, g, new, old, live0)
      +e35 = {K.le.trans(35n, 40n, end, {==}, K.le.trans(40n, Rt.Layout.start(y), end, after, K.le.trans(Rt.Layout.start(y), Gc.Regs.hp(r), end, Sb.hp.start(y, r, new, old, fit), K.le.trans(Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Nw.hp.most(y, fine, r, new, old, fit), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit)))))) : Gc.Le(35n, end)}
      +m3 = {times.le(3n, c, few) : Gc.Le(Nat.mul(3n, c), 192n)}
      +big = {Sb.free.fits(y, fine, l, max, r, g, new, old, live0, 513n, ({==}, {==})) : {Nt.Nat.fits(Nat.add(513n, q0)) == True{} : Bool}}
      +rl = {L.lin([Nat.mul(3n, c), q0], L.P{L.C{320n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}, L.P{L.C{513n}, L.V{1n}}, [L.F{L.V{0n}, L.C{192n}}], (m3, Unit{}), {==}) : Gc.Le(Nat.add(Room(), h), Nat.add(513n, q0))}
      +fr = {Sg.fits.less(Nat.add(Room(), h), Nat.add(513n, q0), rl, big) : {Nt.Nat.fits(Nat.add(Room(), h)) == True{} : Bool}}
      +fb = {Sg.fits.less(b0, Nat.add(Room(), h), L.le.right(Nat.mul(5n, c), Room(), h, times.le(5n, c, few)), fr) : {Nt.Nat.fits(b0) == True{} : Bool}}
      +fm = {Sg.fits.less(h, Nat.add(Room(), h), L.le.up(Room(), h), fr) : {Nt.Nat.fits(h) == True{} : Bool}}
      +f3 = {Sp.fits.few(Nat.mul(3n, c), 192n, m3, ({==}, {==})) : {Nt.Nat.fits(Nat.mul(3n, c)) == True{} : Bool}}
      +f4 = {Sp.fits.few(1n+Nat.mul(3n, c), 193n, m3, ({==}, {==})) : {Nt.Nat.fits(1n+Nat.mul(3n, c)) == True{} : Bool}}
      +f5 = {Sp.fits.few(Nat.mul(5n, c), 320n, times.le(5n, c, few), ({==}, {==})) : {Nt.Nat.fits(Nat.mul(5n, c)) == True{} : Bool}}
      +em = mid.exp(y, fine, l, max, m, r, g, end, pg, new, old, live0, [w, nx], c, e35, hc, f3, f4, fm)
      +er2 = {(%self.keep(r, w) : {En.Ensure(q, Nat.add(Room(), h), m, _, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r2, i)} : Nt.Res}; er) : {En.Ensure(q, Nat.add(Room(), h), m, r1, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r2, i)} : Nt.Res}}
      +pg2 = Pr.pages.of(y, l, max, r1, end2, i, new, old, live)
      +he = {K.le.trans(h, Nat.add(Room(), h), end2, L.le.up(Room(), h), want) : Gc.Le(h, end2)}
      +e40 = {K.le.trans(40n, h, end2, K.le.trans(40n, q0, h, K.le.trans(40n, Rt.Layout.start(y), q0, after, Sb.free.start(y, fine, r, new, old, fit)), L.le.up(1n+Nat.mul(3n, c), q0)), he) : Gc.Le(40n, end2)}
      +m5 = {times.le(5n, c, few) : Gc.Le(Nat.mul(5n, c), 320n)}
      +be = {K.le.trans(b0, Nat.add(Room(), h), end2, L.le.right(Nat.mul(5n, c), Room(), h, m5), want) : Gc.Le(b0, end2)}
      +run2 = Pp.Pack(b, q, nx, h, h, b0, h, 0n, m, r2, i, fs)
      +go = {Do.fun.run(Wk.Fun.finish(b, y), q, [w], R.St(m, r, g), fs, run2, ff0, {==}, first.does(y, b, w, m, r, g, q, fs, run2, h, em,
        ([Nt.Wd.adr{Nat.add(Room(), h)}], (Nt.Wd.num{0n}, (R.St(m, r2, i), (Sw.plus.exp(h, Room(), fr), (er2, Inr{({==}, (Pp.Args(nx, h, h, b0, h, 0n), (b0.exp(y, r, m, r2, i, end2, pg2, w, nx, Nt.Wd.num{0n}, c, K.le.trans(35n, 40n, end2, {==}, e40), hc, f5, fb), {==})))}))))))) : {Gc.Fn.run(1n+q, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), fs) == run2 : Nt.Res}}
      +c3 = {cost.of(ds, 3n, c, ec) : {Pi.Cost(ds, 3n) == Nat.mul(3n, c) : Nat}}
      +c5 = {cost.of(ds, 5n, c, ec) : {Pi.Cost(ds, 5n) == Nat.mul(5n, c) : Nat}}
      +c8 = {cost.of(ds, 8n, c, ec) : {Pi.Cost(ds, 8n) == Nat.mul(8n, c) : Nat}}
      +ek = {keep.free(y, r, w) : {Hp.Regs.free(y, r1) == q0 : Nat}}
      +inv = {(live, (Unit{}, (({==}, {==}), (((%Equal.sym(Nat, Hp.Regs.free(y, r1), q0, ek) : Gc.Le(Nat.add(1n+Pi.Cost(ds, 3n), _), h); %Equal.sym(Nat, Pi.Cost(ds, 3n), Nat.mul(3n, c), c3) : Gc.Le(Nat.add(1n+_, q0), h); K.le.refl(h)), (%Equal.sym(Nat, Pi.Cost(ds, 5n), Nat.mul(5n, c), c5) : Gc.Le(Nat.add(_, h), b0); K.le.refl(b0))),
          ({==}, (Unit{}, (((%Equal.sym(Nat, Pi.Cost(ds, 8n), Nat.mul(8n, c), c8) : Gc.Le(Nat.add(_, 1n), Pe.Fields()); L.le.right(Nat.mul(8n, c), 512n, 1n, times.le(8n, c, few))), (%Equal.sym(Nat, Pi.Cost(ds, 1n), c, ec) : Gc.Le(Nat.add(_, 0n), 64n); %Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)) : Gc.Le(_, 64n); few)),
            (((be, (%Equal.sym(Nat, Gc.Regs.end(r1), end, Al.end.keep(r, w)) : Gc.Le(_, end2); gr)), sp), (%Equal.sym(Nat, Hp.Regs.free(y, r1), q0, ek) : Ps.Done(ds, m, new, old, _, nx); dn))))))))) : Pi.Inv(y, l, max, b0, new, old, r1, ds, Nil{}, Nil{}, 0n, 0n, h, h, b0, h, nx, m, end2, i)}
      packs.run(y, l, max, Pr.Bn(nm, us), ds, 0n, Nil{}, Nil{}, 0n, b0, m, r1, new, old, Gc.Fn.run(1n+q, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), fs), run2, go,
        Pa.loop(ds, y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r1, fit1, fp, fe, ft, fz, ff, fw, kk, k1, k2, K.le.trans(1n, h, b0, K.le.trans(1n, 1n+Nat.mul(3n, c), h, K.le.of_zero(Nat.mul(3n, c)), K.le.add(1n+Nat.mul(3n, c), q0)), L.le.up(Nat.mul(5n, c), h)), k3, Nil{}, Nil{}, 0n, 0n, h, m, run2, Pa.step.of(ds, h, y, fine, l, max, b, fs, nm, o, linked, nf, us, b0, new, old, r1, fit1, fp, fe, ft, fz, ff, fw, kk, k1, k2, k3, Nil{}, Nil{}, 0n, 0n, h, b0, h, nx, m, end2, i, inv)))

# FACT: Fun.finish ends the step. ds: the calls that are done, the last one first; c: how many. The message has a note for each of them, in
# the order of their ends (Ps.Tell): the block of a value is where its entry says and means the value, and no other word of the blocks
# or of a cell changes after that. Reg.next is w
def finish.run(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b: Nat, +fs: R.Funs(), +nm: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(Wk.Code.block(b), nm, o), fs), +nf: Ns.Names.fine(nm), +us: List<&2, B.Func>, +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs,
  +fp: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.pack(b)}) == Some{Wk.Fun.pack(b)} : Maybe<&2, Nt.Fun>}, +ff0: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.finish(b)}) == Some{Wk.Fun.finish(b, y)} : Maybe<&2, Nt.Fun>}, +fe: Sb.Has.ensure(y, fs), +ft: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.tell(Wk.Code.tell(b))}) == Some{Ms.Fun.tell(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>},
  +fz: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.size(Wk.Code.tell(b))}) == Some{Ms.Fun.size(Wk.Code.tell(b))} : Maybe<&2, Nt.Fun>}, +ff: {Nt.Fun.find(fs, Nt.Fn.rt{Ms.Code.fields(Wk.Code.tell(b))}) == Some{Ms.Fun.fields(Wk.Code.tell(b), Wk.Code.codec(b))} : Maybe<&2, Nt.Fun>}, +fw: Mf.Writes(Wk.Code.codec(b), fs),
  +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), nm), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), +ds: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(ds, 1n) == c : Nat}, +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(y)), +live0: Hp.Live(y, l, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(ds, m, new, old, Hp.Regs.free(y, r), Gc.Regs.next(r)),
  +sp: Sb.Space(y, l, max, Nat.add(Pi.Cost(ds, Pw.V()), Nat.add(Pw.Want(), B0(y, r, c))))) ->
  Ps.Packs(y, l, max, Pr.Bn(nm, us), ds, 0n, Nil{}, Nil{}, 0n, B0(y, r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+Nat.add(Pi.Cost(ds, 1n), 1n+kk), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), fs)):
  +q = {Nat.add(Pi.Cost(ds, 1n), 1n+kk) : Nat}
  +h = Mid(y, r, c)
  +r1 = Hp.Regs.keep(r, w)
  +live1 = {(%Equal.sym(Gc.Regs, Hp.Regs.ended(r1, Gc.Regs.end(r)), r1, self.keep(r, w)) : Hp.Live(y, l, max, _, g, new, old); Hp.next(y, l, max, r, g, new, old, live0, w)) : Hp.Live(y, l, max, Hp.Regs.ended(r1, Gc.Regs.end(r)), g, new, old)}
  with.grew(y, fine, l, max, b, fs, nm, o, linked, nf, us, new, old, r, fp, ff0, fe, ft, fz, ff, fw, kk, k1, k2, k3, ds, c, ec, w, m, g, after, live0, few, hc, dn, sp, Pr.grown(y, fine, l, max, q, Nat.add(Room(), h), m, r1, Gc.Regs.end(r), g, new, old, fs, fe, live1,
    Pi.space.less(y, l, max, Nat.add(Room(), h), Nat.add(Pi.Cost(ds, Pw.V()), Nat.add(Pw.Want(), B0(y, r, c))), room.le(Pi.Cost(ds, Pw.V()), Pw.Want(), Nat.mul(5n, c), h, Room(), {==}), sp),
    K.le.trans(2n+max, kk, q, k1, K.le.trans(kk, 1n+kk, q, L.le.up(1n, kk), L.le.up(Pi.Cost(ds, 1n), 1n+kk)))))
