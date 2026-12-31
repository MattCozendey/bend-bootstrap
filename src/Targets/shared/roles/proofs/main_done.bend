# Rt.done of a main
# =================
#
# LEMMA done: when the program of a main has its last value, the step ends as Flow ends the turn: with the bytes of the result, with a
# request (the message that the pair reads, whose bytes are in the memory, and the function for the answer in Reg.next), or with no result. The
# cells and the words l stay in a step that ends with a request.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../message.bend as Me
import ../main.bend as Ma
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./closed.bend as Cl
import ./main_run.bend as Mr
import ./main_look.bend as Ml
import ../../../../Compiler/Select/proofs/sim_rstart.bend as Rs
import ./main_tell.bend as Mt

# A request
# ---------

# the run r ends the step with the message for the bytes ds
def Asked(+x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +z: Gc.Tree, +ds: S.Bytes(), +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Hp.Ex(Nat, a => Gc.And({r == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{Ro.Tell.bytes(Ml.Ask.tell(Db.eight(a), By.len(ds)))} : Maybe<&2, S.Bytes()>},
    Gc.And({Ml.State.look(Ss.Here.state(k), Db.eight(a), By.len(ds)) == Some{ds} : Maybe<&2, S.Bytes()>}, Gc.And(Ss.Here.live(x, k), Gc.And(Ds.Here.next(k, z), Mr.Kept(h, k, l))))))))

# Numbers
# -------

def cap.less(+k: U32, +a: Nat, +b: Nat, le: Gc.Le(a, b), c: Ft.Cap(k, b)) -> Ft.Cap(k, a):
  K.le.trans(a, b, Nat.mul(U32.to_nat(k), Nt.Page.words()), le, c)

def nine.sum(+t: Nat, +end: Nat, +cap: Nat, +ask: Nat, a: Gc.Le(t, Nat.add(end, end)), +b: Gc.Le(end, cap), c: Gc.Le(9n, ask)) -> Gc.Le(Nat.add(8n, 1n+t), Nat.add(ask, Nat.add(cap, cap))):
  L.lin([t, end, cap, ask], L.P{L.C{9n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{9n}, L.V{3n}}], (a, (b, (b, (c, Unit{})))), {==})

def nine.le(+k: U32, h: {U32.is_le(9, k) == True{} : Bool}) -> Gc.Le(9n, U32.to_nat(k)):
  Nu.lit.le(9, k, h)

# the address after the message has 32 bits
def end.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nat, +two: Gc.Le(t, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r)))) -> {Nt.Nat.fits(Nat.add(8n, 1n+t)) == True{} : Bool}:
  Fr.near.live(y, q, max, r, g, new, old, live, Nat.add(8n, 1n+t),
    nine.sum(t, Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), two, Fr.end.cap(y, q, max, r, g, new, old, live), nine.le(Gc.Ask.most(), {==})))

# a grow to it is in the bounds of q
def room.sum(+w: Nat, +n: Nat, +l: Nat, +a: Nat, +grow: Nat, +cap: Nat, +hw: Gc.Le(w, 1n+n), +hl: Gc.Le(Nat.add(9n, n), l), +hc: Gc.Le(Nat.add(grow, Nat.add(l, a)), cap)) -> Gc.Le(Nat.add(grow, Nat.add(8n, Nat.add(w, a))), cap):
  L.lin([w, n, l, a, grow, cap], L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.V{0n}, L.V{3n}}}}, L.V{5n}, [L.F{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.F{L.P{L.C{9n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{4n}, L.P{L.V{2n}, L.V{3n}}}, L.V{5n}}], (hw, (hl, (hc, Unit{}))), {==})

def end.room(+y: Rt.Layout, +fine: Gc.Layout.fine(y), q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +n: Nat, +need: Dg.Need(q, Nat.add(9n, n))) ->
  Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(8n, 1n+P.To(n, a))), Nat.mul(max, Nt.Page.words()))):
  match q:
    case Gc.Lim.none{}:
      Inl{{==}}
    case Gc.Lim.most{+l, +k}:
      +w = Nt.Byte.words(1n+n)
      +grow = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      +cap = Nat.mul(max, Nt.Page.words())
      Inr{(%Equal.sym(Nat, 1n+P.To(n, a), Nat.add(w, a), Db.place.next(n, a)) : Gc.Le(Nat.add(grow, Nat.add(8n, _)), cap);
        room.sum(w, n, l, a, grow, cap, Dg.words.le(1n+n), need, (%free : Gc.Le(Nat.add(grow, Nat.add(l, _)), cap); Hp.free.le(y, fine, l, k, max, r, g, new, old, live))))}

def few.no(+p: Nat, +s: Nat, +r0: Nt.Res, +e1: Nt.Res, a: Gc.Le(Nat.add(5n, s), p), b: Gc.Lt(p, 1n+s)) -> {r0 == e1 : Nt.Res}:
  K.ff({r0 == e1 : Nt.Res}, L.lin([p, s], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{5n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}], (a, (K.lt.le(p, 1n+s, b), Unit{})), {==}))

# The run
# -------

def Six(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +c: Nat) -> List<&2, Nt.Wd>:
  Mt.Locals(w, a, n, st1, w4, c)

# after Rt.ensure, which gave v
def After(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), Ma.Ret.memory(), Mt.Tell(b))

def ask.run(+b: Nat, +gs: Cl.Funs(), +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +h: Ss.Here, +v: Nt.Wd, +t: Nt.State, +z: Nt.Res, +fit: {Nt.Nat.fits(Nat.add(8n, 1n+P.To(n, a))) == True{} : Bool},
  run: {Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Nat.add(8n, 1n+P.To(n, a))}], Ss.Here.state(h), gs) == Nt.Res.ret{v, t} : Nt.Res}, d: Do.Does(After(b), p, List.append(&2, Nt.Wd, Six(w, a, n, st1, w4, 1n+P.To(n, a)), [v]), t, gs, z)) -> {Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, n, st1, w4), h) == z : Nt.Res}:
  +to = P.To(n, a)
  +c = {1n+to : Nat}
  +e = Nat.add(8n, c)
  +fc = Sg.fits.less(c, e, L.le.up(8n, c), fit)
  +ft = Sg.fits.less(to, e, L.le.up(9n, to), fit)
  +l5 = Dz.Args(w, a, n, st1, w4)
  +l6 = Six(w, a, n, st1, w4, c)
  +at = {Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)} : Nt.Exp}
  Do.does.ok(Mt.Ask(b), p, l5, Ss.Here.state(h), gs, z, (Nt.Wd.adr{c},
    (Rk.exp.op(h, Nt.Op.plus{}, at, Rt.N(1n), l5, Nt.Wd.adr{to}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{c}}, Rk.exp.op(h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), l5, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{to}}, Rk.exp.loc(h, 1n, l5, Nt.Wd.adr{a}, {==}), Rk.exp.loc(h, 2n, l5, Nt.Wd.num{n}, {==}), Dg.at.op(a, n, ft)), Rk.exp.imm(h, Nt.Wd.num{1n}, l5), O.plus(to, 1n, fc)),
      ([Nt.Wd.adr{e}], (v, (t, (Rk.exps.con(h, Rt.Plus(Rt.L(5n), Rt.N(8n)), Nil{}, l6, Nt.Wd.adr{e}, Nil{}, Rk.exp.op(h, Nt.Op.plus{}, Rt.L(5n), Rt.N(8n), l6, Nt.Wd.adr{c}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{e}}, Rk.exp.loc(h, 5n, l6, Nt.Wd.adr{c}, {==}), Rk.exp.imm(h, Nt.Wd.num{8n}, l6), O.plus(c, 8n, fit)), Rk.exps.nil(h, l6)),
        (run, d))))))))

# no memory
def ask.full(+b: Nat, +gs: Cl.Funs(), +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +c: Nat, +k: Ss.Here) -> Do.Does(After(b), p, List.append(&2, Nt.Wd, Six(w, a, n, st1, w4, c), [Nt.Wd.none{}]), Ss.Here.state(k), gs, Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)}):
  +l7 = List.append(&2, Nt.Wd, Six(w, a, n, st1, w4, c), [Nt.Wd.none{}])
  Inl{(Rk.test.one(k, Nt.Test.none{}, Rt.L(6n), l7, Nt.Wd.none{}, True{}, Rk.exp.loc(k, 6n, l7, Nt.Wd.none{}, {==}), {==}), (Nt.Status.memory(), (Rk.exp.imm(k, Nt.Status.memory(), l7), {==})))}

# The heap with the message
# -------------------------

def under.up(l: Mr.Lw, +a: Nat, +c: Nat, un: Mr.Under(l, a), le: Gc.Le(a, c)) -> Mr.Under(l, c):
  match l:
    case Mr.Lw{+b, +k}:
      K.le.trans(Nat.add(k, b), a, c, un, le)

# the run r0 ends as r1, which the code gives
def ask.eq(+b: Nat, +gs: Cl.Funs(), +p: Nat, +w: Nt.Wd, +a: Nat, +ds: S.Bytes(), +st1: Nt.Wd, +w4: Nt.Wd, +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +z: Gc.Tree, +t: Nt.State, +fit: {Nt.Nat.fits(Nat.add(8n, 1n+P.To(By.len(ds), a))) == True{} : Bool},
  run: {Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Nat.add(8n, 1n+P.To(By.len(ds), a))}], Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, e: Hp.Ex(Nt.Res, r1 => Gc.And(Do.Does(After(b), p, List.append(&2, Nt.Wd, Six(w, a, By.len(ds), st1, w4, 1n+P.To(By.len(ds), a)), [Nt.Wd.num{0n}]), t, gs, r1), Asked(x, h, l, z, ds, r1)))) ->
  Asked(x, h, l, z, ds, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), h)):
  match e:
    case Tuple{+r1, Tuple{does, asked}}:
      %Equal.sym(Nt.Res, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), h), r1, ask.run(b, gs, p, w, a, By.len(ds), st1, w4, h, Nt.Wd.num{0n}, t, r1, fit, run, does)) : Asked(x, h, l, z, ds, _)
      asked

def grown.run(+p: Nat, +max: Nat, +r0: Nt.Res, +r1: Nt.Res, +e1: Nt.Res, e: {r0 == r1 : Nt.Res}, +steps: Gc.Le(Nat.add(5n, Gc.Steps(max)), p), g: Dg.Grown(max, p, r1, e1)) -> {r0 == e1 : Nt.Res}:
  match g:
    case Inl{same}:
      Equal.trans(Nt.Res, r0, r1, e1, e, same)
    case Inr{Tuple{_, lt}}:
      few.no(p, Gc.Steps(max), r0, e1, steps, lt)

# r2, g2: after Rt.ensure. The memory has 8 words after the address c
def ask.ok(+b: Nat, +gs: Cl.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +steps: Gc.Le(5n, p), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +end: Nat, +g2: Hp.Eng, +live2: Hp.Live(y, q, max, Hp.Regs.ended(r, end), g2, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +ds: S.Bytes(), +ws: By.words(ds, m, a), +fn: {Nt.Nat.fits(By.len(ds)) == True{} : Bool}, +le: Gc.Le(Nat.add(8n, 1n+P.To(By.len(ds), a)), Gc.Regs.end(Hp.Regs.ended(r, end))),
  +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +un: Mr.Under(l, a), +z: Gc.Tree, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, Some{z}), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Nt.Res, r1 => Gc.And(Do.Does(After(b), p, List.append(&2, Nt.Wd, Six(w, a, By.len(ds), st1, w4, 1n+P.To(By.len(ds), a)), [Nt.Wd.num{0n}]), Hp.State.of(m, Hp.Regs.ended(r, end), g2), gs, r1), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, r1))):
  +n = By.len(ds)
  +c = {1n+P.To(n, a) : Nat}
  +r2 = Hp.Regs.ended(r, end)
  +e2 = Gc.Regs.end(r2)
  +b0 = Db.eight(a)
  +es = Rb.End(Ml.Ask.nums(b0, n), Nil{})
  +sw = {Nt.Wd.slot{c, By.len(es)} : Nt.Wd}
  +m1 = S.Mem.with(es, m, c)
  +m2 = Mt.Told(es, m, c, sw)
  +fit = Wr.live.fit(y, q, max, r2, g2, new, old, live2)
  +pages = Gr.live.pages(y, q, max, r2, g2, new, old, live2)
  +ac = {K.le.trans(a, P.To(n, a), c, Db.place.low(n, a), L.le.up(1n, P.To(n, a))) : Gc.Le(a, c)}
  +fr = {(%Equal.sym(Nat, Hp.Regs.free(y, r2), a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free)) : Gc.Le(_, a); K.le.refl(a)) : Gc.Le(Hp.Regs.free(y, r2), a)}
  +from = K.le.trans(Hp.Regs.free(y, r2), a, c, fr, ac)
  +a4 = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r2, new, old, fit, a, 1n, fr)) : Gc.Le(4n, a)}
  +c4 = K.le.trans(4n, a, c, a4, ac)
  +ce = {K.le.trans(1n+c, Nat.add(8n, c), e2, L.le.right(1n, 8n, c, {==}), le) : Gc.Le(1n+c, e2)}
  +ae = {K.le.trans(1n+a, 1n+c, e2, ac, ce) : Gc.Le(1n+a, e2)}
  +short = Ml.tell.short(b0, n)
  +size = {K.le.trans(Nat.add(Nt.Byte.words(By.len(es)), c), Nat.add(8n, c), e2, L.le.right(Nt.Byte.words(By.len(es)), 8n, c, Ml.byte.words.few(By.len(es), short)), le) : Gc.Le(Nat.add(Nt.Byte.words(By.len(es)), c), e2)}
  +c2 = K.le.trans(2n, 4n, c, {==}, c4)
  +cap = cap.less(Gc.Pages.most(), e2, Nat.mul(Hp.Eng.max(g2), Nt.Page.words()), Fr.end.cap(y, q, max, r2, g2, new, old, live2), Fr.cap(y, q, max, r2, g2, new, old, live2))
  +f8c = P.to.eight(y, q, max, r2, g2, new, old, live2, c, ce)
  +f8a = P.to.eight(y, q, max, r2, g2, new, old, live2, a, ae)
  +fa = Ft.below(a, e2, cap, K.le.trans(a, 1n+a, e2, L.le.up(1n, a), ae))
  +fl = Sg.fits.less(By.len(es), 13n, short, {==})
  +put = Hp.store(y, q, max, m1, r2, g2, new, old, live2, 0n, sw, M.lt.of(0n, e2, K.le.trans(1n, 1n+c, e2, K.le.of_zero(c), ce)), {==})
  +l7 = List.append(&2, Nt.Wd, Six(w, a, n, st1, w4, c), [Nt.Wd.num{0n}])
  +k1 = {Ss.Here{m, r2, g2, new, old} : Ss.Here}
  +k = {Ss.Here{m2, r2, g2, new, old} : Ss.Here}
  +keep = Mt.told.keeps(y, fine, r2, new, old, fit, es, m, c, sw, from)
  +dc = {(%Equal.sym(Nat, c, Nat.add(Nt.Byte.words(1n+n), a), Db.place.next(n, a)) : Gc.Le(Nat.add(Nt.Byte.words(n), a), _); L.le.right(Nt.Byte.words(n), Nt.Byte.words(1n+n), a, Gb.words.mono(n, 1n+n, L.le.up(1n, n)))) : Gc.Le(Nat.add(Nt.Byte.words(n), a), c)}
  +wd = {Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Nt.Byte.words(n), m2, a), Hp.Mem.words(Nt.Byte.words(n), m, a), Nt.Bytes.words(ds), Mt.told.other(Nt.Byte.words(n), a, es, m, c, sw, K.le.trans(1n, 4n, a, {==}, a4), dc), ws) : By.words(ds, m2, a)}
  (Nt.Res.ret{Nt.Status.more(), Hp.State.of(m2, r2, g2)}, (Inr{(Rk.test.one(k1, Nt.Test.none{}, Rt.L(6n), l7, Nt.Wd.num{0n}, False{}, Rk.exp.loc(k1, 6n, l7, Nt.Wd.num{0n}, {==}), {==}),
      Mt.tell.does(b, gs, fw, p, steps, w, a, n, st1, w4, c, m, r2, g2, new, old, fa, f8a, fn, e2, (pages, (cap, (c2, size))), f8c, fl, put))},
    (k, (a, ({==}, ((%Ml.ask.bytes(b0, n, f8a, fn) : {Nt.State.read(Ss.Here.state(k)) == Some{_} : Maybe<&2, S.Bytes()>}; Db.read.all(m2, Hp.Eng.pages(g2), e2, c, es, pages, M.get.same(m1, 0n, sw), f8c, size, Mt.told.words(es, m, c, sw, K.le.trans(1n, 4n, c, {==}, c4)))),
      (Ml.look.is(m2, r2, g2, e2, a, ds, pages, K.le.trans(Nat.add(Nt.Byte.words(n), a), c, e2, dc, K.le.trans(c, 1n+c, e2, L.le.up(1n, c), ce)), wd),
        (Sh.live.in(y, q, max, st, ps, m2, r2, g2, new, old, live2, Mt.told.flats(es, m, c, sw, max, c4, flats)), (Dl.next.keep(Some{z}, m, r, g, new, old, m2, end, g2, keep, next), (keep, Mt.told.stay(l, es, m, r, g, r2, g2, new, old, c, sw, lo, under.up(l, a, c, un, ac))))))))))))

def ask.grown(ok: Bool, +b: Nat, +gs: Cl.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +steps: Gc.Le(5n, p), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +end: Nat, +g2: Hp.Eng, +live2: Hp.Live(y, q, max, Hp.Regs.ended(r, end), g2, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +ds: S.Bytes(), +ws: By.words(ds, m, a), +fn: {Nt.Nat.fits(By.len(ds)) == True{} : Bool},
  +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +un: Mr.Under(l, a), +z: Gc.Tree, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, Some{z}), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +fit: {Nt.Nat.fits(Nat.add(8n, 1n+P.To(By.len(ds), a))) == True{} : Bool},
  alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(Nat.add(8n, 1n+P.To(By.len(ds), a)), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool})),
  run: {Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Nat.add(8n, 1n+P.To(By.len(ds), a))}], Hp.State.of(m, r, g), gs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), g2)} : Nt.Res}) ->
  Gc.Alt(Ds.Ends.full(Ss.Fix{y, q, max, st, ps}, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old})), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old}))):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      +n = By.len(ds)
      +c = {1n+P.To(n, a) : Nat}
      +r0 = Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, n, st1, w4), Ss.Here{m, r, g, new, old})
      +r2 = Hp.Regs.ended(r, end)
      +s2 = Hp.State.of(m, r2, g2)
      Inr{ask.eq(b, gs, p, w, a, ds, st1, w4, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, s2, fit, run, ask.ok(b, gs, fw, p, steps, y, fine, q, max, st, ps, m, r, g, new, old, flats, end, g2, live2, a, free, ds, ws, fn, (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(Nat.add(8n, c), _); le), l, lo, un, z, next, w, st1, w4))}
    case True{} Inr{Tuple{e, _}}:
      +n = By.len(ds)
      +c = {1n+P.To(n, a) : Nat}
      +r0 = Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, n, st1, w4), Ss.Here{m, r, g, new, old})
      +r2 = Hp.Regs.ended(r, end)
      +s2 = Hp.State.of(m, r2, g2)
      K.ft(Gc.Alt(Ds.Ends.full(Ss.Fix{y, q, max, st, ps}, r0), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, r0)), e)
    case False{} Inl{Tuple{e, _}}:
      +n = By.len(ds)
      +c = {1n+P.To(n, a) : Nat}
      +r0 = Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, n, st1, w4), Ss.Here{m, r, g, new, old})
      +r2 = Hp.Regs.ended(r, end)
      +s2 = Hp.State.of(m, r2, g2)
      K.ff(Gc.Alt(Ds.Ends.full(Ss.Fix{y, q, max, st, ps}, r0), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, r0)), e)
    case False{} Inr{Tuple{_, none}}:
      +n = By.len(ds)
      +c = {1n+P.To(n, a) : Nat}
      +r0 = Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, n, st1, w4), Ss.Here{m, r, g, new, old})
      +r2 = Hp.Regs.ended(r, end)
      +s2 = Hp.State.of(m, r2, g2)
      Inl{((s2, ask.run(b, gs, p, w, a, n, st1, w4, Ss.Here{m, r, g, new, old}, Nt.Wd.none{}, s2, Nt.Res.ret{Nt.Status.memory(), s2}, fit, run, ask.full(b, gs, p, w, a, n, st1, w4, c, Ss.Here{m, r2, g2, new, old}))), none)}

def ask.split(+b: Nat, +gs: Cl.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Mr.Same.funs(gs, Ss.Fix{y, q, max, st, ps}), +steps: Gc.Le(Nat.add(5n, Gc.Steps(max)), p), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +ds: S.Bytes(), +ws: By.words(ds, m, a), +fn: {Nt.Nat.fits(By.len(ds)) == True{} : Bool},
  +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +un: Mr.Under(l, a), +z: Gc.Tree, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, Some{z}), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +fit: {Nt.Nat.fits(Nat.add(8n, 1n+P.To(By.len(ds), a))) == True{} : Bool}, s: Dg.Grows(y, q, max, m, r, g, new, old, Nat.add(8n, 1n+P.To(By.len(ds), a)), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) ->
  Gc.Alt(Ds.Ends.full(Ss.Fix{y, q, max, st, ps}, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old})), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old}))):
  match s:
    case Tuple{+g2, Tuple{+ok, Tuple{+end, Tuple{Tuple{+live2, alt}, runs}}}}:
      +e = Nat.add(8n, 1n+P.To(By.len(ds), a))
      +fs = Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})
      +e1 = {Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), g2)} : Nt.Res}
      ask.grown(ok, b, gs, fw, p, K.le.trans(5n, Nat.add(5n, Gc.Steps(max)), p, K.le.add(5n, Gc.Steps(max)), steps), y, fine, q, max, st, ps, m, r, g, new, old, flats, end, g2, live2, a, free, ds, ws, fn, l, lo, un, z, next, w, st1, w4, fit, alt,
        grown.run(p, max, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), gs), En.Ensure(p, e, m, r, g, fs), e1, Mr.helper(gs, Ss.Fix{y, q, max, st, ps}, ag, p, Rt.Rt.ensure(), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), {==}), steps,
          Dg.ensure.any(p, y, fs, Rs.linked(y, q, max, st, ps), max, e, m, r, g, e1, runs)))

# LEMMA: a request
def ask.goes(+b: Nat, +gs: Cl.Funs(), +fw: Mf.Writes(Ma.Code.codec(b), gs), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Mr.Same.funs(gs, Ss.Fix{y, q, max, st, ps}), +steps: Gc.Le(Nat.add(5n, Gc.Steps(max)), p), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +ds: S.Bytes(), +ws: By.words(ds, m, a), +bound: Dl.Bound(ds, a, Gc.Regs.end(r)), +need: Dg.Need(q, Nat.add(9n, By.len(ds))),
  +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +un: Mr.Under(l, a), +z: Gc.Tree, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, Some{z}), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Gc.Alt(Ds.Ends.full(Ss.Fix{y, q, max, st, ps}, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old})), Asked(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, l, z, ds, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), Ss.Here{m, r, g, new, old}))):
  +n = By.len(ds)
  +e = Nat.add(8n, 1n+P.To(n, a))
  +fs = Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})
  +two = P.to.near(ds, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fit = end.fits(y, fine, q, max, st, ps, m, r, g, new, old, live, P.To(n, a), two)
  +fit0 = Wr.live.fit(y, q, max, r, g, new, old, live)
  +a4 = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit0, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
  +fn = Dz.len.fits(ds, y, q, max, r, g, new, old, live, a, K.le.trans(1n, 4n, a, {==}, a4), bound)
  ask.split(b, gs, fw, p, y, fine, q, max, st, ps, ag, steps, m, r, g, new, old, flats, a, free, ds, ws, fn, l, lo, un, z, next, w, st1, w4, fit,
    Dg.ensure.grows(y, fine, fs, Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, e, end.room(y, fine, q, max, r, g, new, old, live, a, free, n, need)))
