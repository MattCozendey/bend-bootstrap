# selection: Rt.fields for Rt.strict
# ==================================
#
# As rt_fields.bend, with three differences. The fields go to fixed words of the memory (Place),
# so no new cell stays. The pairs of Rt.split come from hp on, and hp goes back at the end. A
# pair of the quantity Q2 is no constructor. And some words past the cells stay as they are:
# there Rt.done puts its bytes.

import Base
import ../../../Shared/shared.bend as Sd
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
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_seen.bend as Sk
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_links.bend as Rl
import ./rt_split.bend as Rs
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ../../../Shared/proofs/split.bend as By
import ./join_env.bend as Je
import ./good_list.bend as Gl
import ../../../Shared/proofs/arith.bend as A1
import ./sim_env.bend as Ssim_en
import ./sim_call.bend as Ssim_ca
import ./terms.bend as Te

# The heap of a call
# ------------------

# the heap h of a call of Rt.strict, and the k words at the address a, which stay
type Given is Data:
  Given{h: Ss.Here, a: Nat, k: Nat}

# where the fields go
def Place() -> Nat:
  Rt.Strict.fields()

def put.length(v: Nt.Wd, m: List<&2, Nt.Wd>, vs: Fl.Val) -> List<&2, Nt.Wd>:
  Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place()))


# h, whose memory is m now and whose next free address is e
def At(h: Given, +m: List<&2, Nt.Wd>, +e: Nat) -> Ss.Here:
  match h:
    case Given{Ss.Here{_, +r, g, new, old}, _, _}:
      Ss.Here{m, Hp.Regs.at(r, e), g, new, old}

# where the pairs of Rt.split go
def Here.top(h: Given) -> Nat:
  match h:
    case Given{Ss.Here{_, r, _, _, _}, _, _}:
      Gc.Regs.hp(r)

# Rt.split has its words, and the words at a are past them
def Ok(+x: Ss.Fix, h: Given) -> Data:
  match h:
    case Given{+h0, +a, _}:
      Gc.And(Ss.Here.live(x, h0), Gc.And(Ds.Here.spare(x, h0), Ds.Here.past(h0, a)))

# what the cells of h hold in the memory m, they hold in the memory n, and the words at a stay
def Same(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match h:
    case Given{Ss.Here{_, _, _, +new, +old}, +a, +k}:
      Gc.And(Ah.Keeps(m, new, old, n, new, old), {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>})

# the words from Place on hold the fields vs; the rest of h is as it was
def Filled(+x: Ss.Fix, +h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k}:
      Gc.And(Ss.Here.live(x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Same(h, m0, m), Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Place())))

def same.trans(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, one: Same(h, m, n), two: Same(h, n, o)) -> Same(h, m, o):
  match h one two:
    case Given{Ss.Here{_, _, _, +new, +old}, +a, +k} Tuple{ka, wa} Tuple{kb, wb}:
      (Ah.keeps.trans(m, new, old, n, new, old, o, new, old, ka, kb), (%wa : {Hp.Mem.words(k, o, a) == _ : List<&2, Nt.Wd>}; wb))

# the word v goes to the next place, and holds the field u there
def Fill(+x: Ss.Fix, +h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +b = Nat.add(Fl.Val.length(vs), Place())
  +n = Nt.Mem.put([v], m, b)
  Gc.And({Nt.State.store(Ss.Here.state(At(h, m, e)), b, v) == Some{Ss.Here.state(At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(x, h, n, e, Fl.Val.snoc(vs, u)), Same(h, m, n)))

# the sums: the places are below 24, where the cells start
def place.low(+l: Nat, +few: Gc.Le(1n+l, 15n)) -> Gc.Le(1n+Nat.add(l, Place()), 24n):
  L.le([l], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.C{8n}}}, L.C{24n}, (few, {==}))

def place.four(+l: Nat) -> Gc.Le(Nat.add(2n, Rt.Bottom.frame()), Nat.add(l, Place())):
  L.le([l], Nil{}, L.C{4n}, L.P{L.V{0n}, L.C{8n}}, {==})

def past.of(+hp: Nat, +a: Nat, h: Gc.Le(Nat.add(32n, hp), a)) -> Gc.Le(hp, a):
  L.le([hp, a], [L.F{L.P{L.C{32n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (h, {==}))

# the cells start at 24 or later, and so does hp
def start.low(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(24n, Rt.Layout.start(y)):
  (low, _) = fine
  K.le.trans(24n, 32n, Rt.Layout.start(y), {==}, low)

def cells.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(1n+b, 24n), fit: Gc.Regs.fit(y, r, new, old)) -> Hp.And.apart(new, b, old):
  match r fit:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 24n, start, le, start.low(y, layout))
      (Hp.apart.below(new, start, hp, fn, b, 1n, low), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 24n, start, le, start.low(y, layout))
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, b, 1n); Unit{} : Hp.Spots.apart(new, b, 1n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))

def hp.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(24n, Gc.Regs.hp(r)):
  match r fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      K.le.trans(24n, Rt.Layout.start(y), hp, start.low(y, layout), Wr.fit.le(new, Rt.Layout.start(y), hp, fn))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      +start = Rt.Layout.start(y)
      K.le.trans(24n, start, hp, start.low(y, layout), K.le.trans(start, Rt.Layout.old(y), hp, K.le.add(start, Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo)))

# the end of the memory is past the places
def end.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +spare: Gc.Le(Gc.add.hp(r), Hp.Regs.most(y, r))) -> Gc.Le(24n, Gc.Regs.end(r)):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Gc.Regs.end(r)
  +hp = Gc.Regs.hp(r)
  K.le.trans(24n, hp, end, hp.low(y, layout, r, new, old, fit), K.le.trans(hp, Hp.Regs.most(y, r), end, past.of(hp, Hp.Regs.most(y, r), spare), K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, fit))))

# LAW: the next field goes to its place
def fill(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), v), fl: Filled(x, h, m, e, vs)) -> Fill(x, h, m, e, vs, u, v):
  match x fine h live0 fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k} Tuple{+lv, Tuple{+spare, +far}} Tuple{+live, Tuple{+same, hl}}:
      +t3 = Hp.Regs.at(r, e)
      +t2 = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, lv)
      +t1 = Sh.live.out(y, q, max, st, ps, m, t3, g, new, old, live)
      +h2 = {Given{Ss.Here{m0, r, g, new, old}, a, k} : Given}
      +l = Fl.Val.length(vs)
      +b = Nat.add(l, Place())
      +r1 = t3
      +n = Nt.Mem.put([v], m, b)
      +xs = Re.Val.tree(vs, True{})
      +fit = Wr.live.fit(y, q, max, r, g, new, old, t2)
      +low = place.low(l, few)
      +ap = cells.low(y, layout, r, new, old, b, low, fit)
      +own = Ah.put(m, new, old, [v], b, place.four(l), K.p2.fst(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n), ap), K.p2.snd(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n), ap))
      +hp1 = K.le.trans(24n, Gc.Regs.hp(r), a, hp.low(y, layout, r, new, old, fit), past.of(Gc.Regs.hp(r), a, far))
      +own2 = {(own, M.put.high([v], k, m, b, a, K.le.trans(1n+b, 24n, a, low, hp1))) : Same(h2, m, n)}
      +same2 = M.put.low([v], Gc.Tree.count(xs), m, b, Place(), (%Equal.sym(Nat, Gc.Tree.count(xs), l, Gl.tree.count(vs, good)) : Gc.Le(Nat.add(_, Place()), b); K.le.refl(b)))
      (Hp.store(y, q, max, m, r1, g, new, old, t1, b, v, M.lt.of(b, Gc.Regs.end(r1), K.le.trans(1n+b, 24n, Gc.Regs.end(r1), low, (%Equal.sym(Nat, Gc.Regs.end(t3), Hp.mul.words(g), Gr.live.pages(y, q, max, t3, g, new, old, t1)) : Gc.Le(24n, _); %Gr.live.pages(y, q, max, r, g, new, old, t2) : Gc.Le(24n, _); end.low(y, layout, q, max, r, g, new, old, t2, spare)))), Rk.not.flat(b, place.four(l))), ((Sh.live.in(y, q, max, st, ps, n, r1, g, new, old, t1, Ah.flats.put([v], m, b, max, place.four(l), Sh.live.flats(y, q, max, st, ps, m, t3, g, new, old, live))), (same.trans(h2, m0, m, n, same, own2), Gl.list.snoc(vs, u, n, new, old, Place(), good, Ah.keep.list(xs, m, new, old, n, new, old, own, Place(), same2, hl), (%Equal.sym(Nt.Wd, Nt.Mem.get(n, b), v, M.get.same(m, b, v)) : Ah.Holds(Re.Tree.of(u), n, new, old, _); Ah.keep(Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own2))

def num.fits(-x: Ss.Fix, -fine: Ss.Fix.fine(x), -h: Given, -live0: Ok(x, h), -room: Gc.Le(24n, Here.top(h)), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> K.Yes(Nt.Nat.fits(Nat.add(l, Place()))):
  Ft.fits.le(Nat.add(l, Place()), 24, K.le.trans(Nat.add(l, Place()), 1n+Nat.add(l, Place()), 24n, K.le.succ(Nat.add(l, Place()), Nat.add(l, Place()), K.le.refl(Nat.add(l, Place()))), place.low(l, few)))

# The code of Rt.fields
# ---------------------

# the words of a call: the rest t, the place a of the cell, i fields so far, the label k; d: the
# fields so far are Data
def Args(+t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> List<&2, Nt.Wd>:
  [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}]

def Fields(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.fields(), Args(t, a, i, k, d), c)

def Fields.Place(x: Ss.Fix, n: Nat, t: Nt.Wd, +vs: Fl.Val, k: List<&2, Word(8n)>, h: Given, m: List<&2, Nt.Wd>, e: Nat) -> Nt.Res:
  Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))


def Fields.word(x: Ss.Fix, n: Nat, v: Fl.Val, a: Sv.Ad, +vs: Fl.Val, k: List<&2, Word(8n)>, +h: Given, m: List<&2, Nt.Wd>) -> Nt.Res:
  Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))


def fields.start(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Fields(x, n, t, a, i, k, d, c) == Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.fn.run(n, Nt.Fn.rt{Rt.Rt.fields()}, 6n, Rf.Fields.code(), Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rf.fields.found(x), {==})

# a test of the rest t, and one whether two locals are the same number
def rest.if(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Ins, +f: Nt.Ins, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h: {Nt.Test.run(o, t, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, n, Rt.If1(o, Rt.L(0n), e, f), Args(t, a, i, k, d), c) == Rf.Runs(x, n, Sr.Pick(b, e, f), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), e, f, Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, o, Rt.L(0n), Args(t, a, i, k, d), t, b, Rk.exp.loc(c, 0n, Args(t, a, i, k, d), t, {==}), h))

def odd.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Rf.Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.ret(n, Rt.Op1(Nt.Op.odd{}, Rt.L(3n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.odd{k}, Rk.exp.op(c, Nt.Op.odd{}, Rt.L(3n), Sl.Exp.any(), ls, Nt.Wd.lab{k}, Nt.Wd.none{}, Some{Nt.Wd.odd{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Ssim_en.exp.imm(c, Nt.Wd.none{}, ls), {==}))

def fields.last(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: K.Yes(Nt.Nat.fits8(a)), h1: {Rf.run.lab(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Rf.Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  +t2 = Rf.Fields.end()
  +t1: Nt.Exp = Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}
  %By.nat(i, i2 => @+few2: Gc.Le(i2, 15n) -> {Rf.Runs(x, n, t2, Args(t, a, i2, k, d), c) == Nt.Res.ret{Rf.Pack.word(i2, k, d, a), Ss.Here.state(c)} : Nt.Res}, +few2 => (+ls = Args(t, a, 0n, k, d); (%Sr.run.ret(n, t1, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{k}, Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.N(0n), ls, Nt.Wd.lab{k}, Nt.Wd.num{0n}, Some{Nt.Wd.ctor{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Ssim_en.exp.imm(c, Nt.Wd.num{0n}, ls), {==})) : {Rf.Runs(x, n, t2, ls, c) == _ : Nt.Res}; Rf.num.if(x, n, True{}, 2n, 0n, 0n, Nt.Ins.ret{t1}, Rf.Fields.last(), ls, c, {==}, {==}))), +p => few2 => (+ls = Args(t, a, 1n+p, k, d); +q = {Nt.Cell.ctor{k, 1n+p} : Nt.Cell}; +new = {Nt.Wd.ptr{q, False{}, a, False{}} : Nt.Wd}; +e = Te.eq.L(); +made = Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.L(2n), ls, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}, Some{Nt.Wd.ptr{q, False{}, 0n, False{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rf.build.fits(k, p, few2)); (%Rf.data.end(x, n, d, q, a, c, t, Nt.Wd.adr{a}, Nt.Wd.num{1n+p}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, fits) : {Rf.Runs(x, n, t2, ls, c) == _ : Nt.Res}; %Sr.run.let(n, Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, e, ls, Ss.Here.state(c), Ss.Fix.fs(x), new, Rk.exp.op(c, Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n), ls, Nt.Wd.ptr{q, False{}, 0n, False{}}, Nt.Wd.adr{a}, Some{new}, made, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), O.move(q, False{}, 0n, False{}, a, fits))) : {Rf.Runs(x, n, t2, ls, c) == _ : Nt.Res}; Rf.num.if(x, n, False{}, 2n, 1n+p, 0n, Nt.Ins.ret{t1}, Rf.Fields.last(), ls, c, {==}, {==}))))(few) : {Fields(x, n, t, a, i, k, d, c) == _ : Nt.Res}
  %rest.if(x, n, True{}, Nt.Test.lab{Rf.Unit.name()}, t2, Rf.Fields.more(), t, a, i, k, d, c, h1) : {Fields(x, n, t, a, i, k, d, c) == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

# the ways through the tests
def fields.full(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Rf.run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.Yes(Nat.is_eq(i, 15n))) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %odd.run(x, n, t, a, i, k, d, c) : {t1 == _ : Nt.Res}
  %Rf.num.if(x, n, True{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.one(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Rf.run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.none(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Rf.run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{False{}} : Maybe<&2, Bool>}, h4: {Te.run.Q2(t) == Some{False{}} : Maybe<&2, Bool>}, h5: {Te.run.is_ctor(t) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %odd.run(x, n, t, a, i, k, d, c) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rf.eq.L(), Rf.Fields.split(), t, a, i, k, d, c, h4) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

# a pair of the quantity Q2 is no constructor for Rt.strict
def fields.two(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Rf.run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{False{}} : Maybe<&2, Bool>},
  h4: {Te.run.Q2(t) == Some{True{}} : Maybe<&2, Bool>}, h5: {Te.run.is_ctor(t) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  +ls = Args(t, a, i, k, d)
  +e = {Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}
  +call = {Rf.Fields.open() : Nt.Ins}
  %odd.run(x, n, t, a, i, k, d, c) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.is_ctor{}, call, Rt.Ins.odd(), t, a, i, k, d, c, h5) : {t1 == _ : Nt.Res}
  %Rf.num.if(x, n, False{}, 5n, 1n, 0n, Rf.Fields.take(), Rf.Fields.split(), ls, c, {==}, {==}) : {t1 == _ : Nt.Res}
  %rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rf.eq.L(), Rf.Fields.split(), t, a, i, k, d, c, h4) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), ls, c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

# A field
# -------

# the word v of the field goes to its place
def take.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +c2: Ss.Here, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, a, i, k, d)) == Some{v} : Maybe<&2, Nt.Wd>}, +fits: K.Yes(Nt.Nat.fits(Nat.add(i, a))),
  hs: {Nt.State.store(Ss.Here.state(c), Nat.add(i, a), v) == Some{Ss.Here.state(c2)} : Maybe<&2, Nt.State>}) -> {Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c) == Rf.Runs(x, n, Rf.Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v], c2) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  +ls7 = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}
  +to = Rt.Plus(Rt.L(1n), Rt.L(2n))
  +sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(1n), Rt.L(2n), ls7, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, Rk.exp.loc(c, 1n, ls7, Nt.Wd.adr{a}, {==}), Rk.exp.loc(c, 2n, ls7, Nt.Wd.num{i}, {==}), O.plus(a, i, fits))
  %Sr.run.store(n, to, 0n, Rt.L(6n), Rf.Fields.jump(), ls7, Ss.Here.state(c), Ss.Fix.fs(x), Nat.add(i, a), v, Ss.Here.state(c2),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Ss.exp.state(c, to, ls7), Some{Nt.Wd.adr{Nat.add(i, a)}}, sum) : {Nt.Wd.plus(_, 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Ss.exp.state(c, to, ls7), 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}),
      Rk.exp.loc(c, 6n, ls7, v, {==}), hs) : {Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c) == _ : Nt.Res}
  Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{to, 0n, Rt.L(6n), Rf.Fields.jump()}, ls, Ss.Here.state(c), Ss.Fix.fs(x), v, e)

# What the loop gives
# -------------------

def Pack.says(+x: Ss.Fix, +h: Given, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(x, h, m, e, vs), Gc.And(K.Yes(Re.is_good.fields(vs)), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(x, h, m, e, Fl.Val.nil{})

# r, a run of n steps, makes the constructor k of the fields c in the place that h has for it;
# or n is less than b
def Packed(+x: Ss.Fix, +h: Given, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Rf.Pack.of(c, k, Place()), Ss.Here.state(At(h, m, e))} : Nt.Res}, Pack.says(x, h, c, m, e)))))

def Packed.Total(+x: Ss.Fix, +h: Given, +k: List<&2, Word(8n)>, +vs: Fl.Val, +rest: Fl.Val, +p: Nat, +n: Nat, t: Nt.Wd, m: List<&2, Nt.Wd>, e: Nat) -> Data:
  Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Fields.Place(x, n, t, vs, k, h, m, e))


def packed.step(-x: Ss.Fix, -h: Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+m, (+e1, (g1, s)))}:
      Inr{(m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Rf.Pack.of(c, k, Place()), Ss.Here.state(At(h, m, e1))}, e, g1), s)))}

def packed.more(-x: Ss.Fix, -h: Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(x, h, k, c, a, n, r)) -> Packed(x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{_}:
      g

# the loop goes on with the rest t2, and gives c in b steps; or there is no step left
def round.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Place()), v) == Some{Ss.Here.state(At(h, put.length(v, m, vs), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, put.length(v, m, vs), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields.Place(x, n, t, vs, k, h, m, e) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Te.go.snoc(vs, u), At(h, put.length(v, m, vs), e)))) -> Packed(x, h, k, c, 1n+b, n, Fields.Place(x, n, t, vs, k, h, m, e)):
  match n way:
    case 0n w0:
      +t1 = Fl.Val.is_data.go(vs, True{})
      Inl{(Equal.trans(Nt.Res, Fields(x, 0n, t, Place(), Fl.Val.length(vs), k, t1, At(h, m, e)), Rf.Runs(x, 0n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, t1), At(h, m, e)), Nt.Res.more{}, w0, take.run(x, 0n, t, Place(), Fl.Val.length(vs), k, t1, At(h, m, e), v, At(h, put.length(v, m, vs), e), ld, num.fits(x, fine, h, live0, room, Fl.Val.length(vs), few), st)), {==})}
    case 1n+(+p) w1:
      +t6 = Fl.Val.is_data.go(vs, True{})
      +t5: Nt.Wd = Nt.Wd.adr{Place()}
      +t4 = Fl.Val.is_data(u)
      +t3 = Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, t6, At(h, m, e))
      packed.step(x, h, k, c, b, p, t3, Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Te.go.snoc(vs, u), At(h, put.length(v, m, vs), e)), (+l = Fl.Val.length(vs); +d = t6; +c2 = At(h, put.length(v, m, vs), e); %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Je.len.snoc(vs, u)) : {t3 == Fields(x, p, t2, Place(), _, k, Te.go.snoc(vs, u), c2) : Nt.Res}; %Equal.sym(Bool, Te.go.snoc(vs, u), Bool.and(d, t4), Gl.snoc.data(vs, u, good)) : {t3 == Fields(x, p, t2, Place(), 1n+l, k, _, c2) : Nt.Res}; (%Equal.trans(Nt.Res, Rf.Runs(x, 1n+p, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, t6), At(h, m, e)), Rf.Runs(x, 1n+p, Rf.Fields.jump(), [t, t5, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}, v], c2), Fields(x, p, t2, Place(), 1n+l, k, Bool.and(d, t4), c2), take.run(x, 1n+p, t, Place(), l, k, d, At(h, m, e), v, c2, ld, num.fits(x, fine, h, live0, room, l, few), st), (+ls = {[t, t5, Nt.Wd.num{l}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}; +f = {Nt.Wd.num{Rf.Flag(Bool.and(d, t4))} : Nt.Wd}; +dat = Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c2), Te.if.data(), ls), Nt.State.exp(Ss.Here.state(c2), Bool.pick(Nt.Exp, t4, Rt.L(4n), Rt.N(0n)), ls), Some{f}, Rk.exp.pick(c2, t4, Nt.Test.data{}, Rt.L(6n), Rt.L(4n), Rt.N(0n), ls, Rk.test.one(c2, Nt.Test.data{}, Rt.L(6n), ls, v, t4, Rk.exp.loc(c2, 6n, ls, v, {==}), ht)), Rf.flag.exp(t4, d, c2, t, t5, Nt.Wd.num{l}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, v)); +sum = Rk.exp.op(c2, Nt.Op.add{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{l}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+l}}, Rk.exp.loc(c2, 2n, ls, Nt.Wd.num{l}, {==}), Ssim_en.exp.imm(c2, Nt.Wd.num{1n}, ls), O.add(l, 1n, Ft.fits.le(1n+l, 15, few))); +e6 = Rk.exps.con(c2, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, Rk.exp.loc(c2, 5n, ls, Nt.Wd.num{1n}, {==}), Ssim_ca.exps.nil(c2, ls)); +e5 = Rk.exps.con(c2, Te.if.data(), [Rt.L(5n)], ls, f, [Nt.Wd.num{1n}], dat, e6); +e4 = Rk.exps.con(c2, Rt.L(3n), [Te.if.data(), Rt.L(5n)], ls, Nt.Wd.lab{k}, [f, Nt.Wd.num{1n}], Rk.exp.loc(c2, 3n, ls, Nt.Wd.lab{k}, {==}), e5); +e3 = Rk.exps.con(c2, Te.op.add(), [Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, Nt.Wd.num{1n+l}, [Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], sum, e4); +e2 = Rk.exps.con(c2, Rt.L(1n), [Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, t5, [Nt.Wd.num{1n+l}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], Rk.exp.loc(c2, 1n, ls, t5, {==}), e3); Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.fields()}, [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, Ss.Here.state(c2), Ss.Fix.fs(x), Args(t2, Place(), 1n+l, k, Bool.and(d, t4)), Rk.exps.con(c2, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(1n), Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, t2, [t5, Nt.Wd.num{1n+l}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], ld2, e2)))) : {t3 == _ : Nt.Res}; w1)), ih(p))

# Pairs from Rt.split
# -------------------

def LinksAt(h: Given, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat) -> Data:
  match h:
    case Given{Ss.Here{_, _, _, +new, +old}, _, _}:
      Rl.Links(v, t, m, new, old, lo, hi)

# the end of the memory
def End(h: Given) -> Nat:
  match h:
    case Given{Ss.Here{_, _, +g, _, _}, _, _}:
      Hp.mul.words(g)

# the first pair of the chain t, and the rest wb after it
def Open(+h: Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Te.ptr.pair(d, j) : Nt.Wd},
    Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), LinksAt(h, v2, wb, m, lo, hi)))))))))

def links.open(h: Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat, ln: LinksAt(h, Te.tup.Q1(u, v2), t, m, lo, hi)) -> Open(h, u, v2, t, m, e, lo, hi):
  match h ln:
    case Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{d, Tuple{j, Tuple{wa, Tuple{wb, Tuple{et, Tuple{w, Tuple{range, Tuple{ha, more}}}}}}}}:
      (d, (j, (wa, (wb, (et, (w, (range, (ha, more))))))))

# the fields end, and the word of the constructor is made
def end.run(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Rf.run.lab(t) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(x, h, k, Rf.Total(vs, Some{Fl.Val.nil{}}), b, n, Fields.Place(x, n, t, vs, k, h, m, e)):
  %Equal.sym(Maybe<&2, Fl.Val>, Rf.Total(vs, Some{Fl.Val.nil{}}), Some{vs}, Rf.total.last(vs, good)) : Packed(x, h, k, _, b, n, Fields.Place(x, n, t, vs, k, h, m, e))
  Inr{(m, (e, (fields.last(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), some, {==}, h1), (fl, (good, some)))))}

# r gives the label, with no fields: they are those of no constructor
def odd.packed(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, e))} : Nt.Res}) -> Packed(x, h, k, None{}, b, n, r):
  Inr{(m, (e, (eq, {\{Given: \{Ss.Here: _ => _ => _ => _ => _ => _ => _ => \{Tuple: a => \{Tuple: b2 => _ => (a, (b2, Unit{})); \{}}; \{}}; \{}}; \{}} : @h2: Given -> @f2: Filled(x, h2, m, e, vs) -> Filled(x, h2, m, e, Fl.Val.nil{})}(h, fl))))}

# LAW: the fields of the pairs go to their places, when there are places for them
def made.run(rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: K.Yes(Re.is_good.fields(rest)), +lo: Nat, +hi: Nat, +low: Gc.Le(24n, lo), +up: Gc.Le(hi, End(h)), +t: Nt.Wd, +ln: LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed.Total(x, h, k, vs, rest, p, n, t, m, e):
  match rest p:
    case Fl.Val.nil{} +p0:
      +et = {\{Given: \{Ss.Here: _ => _ => _ => _ => _ => _ => _ => ln2 => ln2; \{}}; \{}} : @h5: Given -> @ln2: LinksAt(h5, Fl.Val.chain(Fl.Val.nil{}), t, m, lo, hi) -> {t == Nt.Wd.lab{Rf.Unit.name()} : Nt.Wd}}(h, ln)
      %Equal.sym(Bool, Nat.is_le(0n, p0), True{}, K.le.of_zero(p0)) : Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(_, rest)), p0, n, Fields.Place(x, n, t, vs, k, h, m, e))
      end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), p0, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Rf.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))
    case Fl.Val.con{+u, +r2} 0n:
      +t1 = Fl.Val.is_data.go(vs, True{})
      {\{Tuple: d2 => \{Tuple: j2 => \{Tuple: wa2 => \{Tuple: wb2 => \{Tuple: et3 => _ => (%Equal.sym(Nt.Wd, t, Te.ptr.pair(d2, j2), et3) : Packed(x, h, k, None{}, 0n, n, Fields(x, n, _, Place(), Fl.Val.length(vs), k, t1, At(h, m, e))); odd.packed(n, x, fine, h, live0, room, k, m, e, vs, good, fl, 0n, Fields(x, n, Te.ptr.pair(d2, j2), Place(), Fl.Val.length(vs), k, t1, At(h, m, e)), fields.full(x, n, Te.ptr.pair(d2, j2), Place(), Fl.Val.length(vs), k, t1, At(h, m, e), {==}, Rf.full.of(Fl.Val.length(vs), sum)))); \{}}; \{}}; \{}}; \{}}; \{}} : @+o3: Open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi) -> Packed(x, h, k, None{}, 0n, n, Fields.Place(x, n, t, vs, k, h, m, e))}(links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln))
    case Fl.Val.con{+u, +r2} 1n+(+p2):
      +t8 = Fl.Val.is_data.go(vs, True{})
      +t7 = Fl.Val.chain(r2)
      +t4 = Rf.few.of(Fl.Val.length(vs), p2, sum)
      +ok = Nat.is_le(Fl.Val.length(r2), p2)
      -t2 = Rf.Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2))
      %Rf.total.next(ok, vs, u, r2, good) : Packed(x, h, k, _, 1n+p2, n, Fields.Place(x, n, t, vs, k, h, m, e))
      +one = K.and.i(Fl.Val.is_term(u) && Re.is_good.value(u), True{}, K.and.i(Fl.Val.is_term(u), Re.is_good.value(u), Gl.field.term(u, r2, gr), Gl.field.good(u, r2, gr)), {==})
      {\{Tuple: +d => \{Tuple: +j => (+t6 = Te.ptr.pair(d, j); \{Tuple: +wa => (+t5 = put.length(wa, m, vs); \{Tuple: +wb => \{Tuple: et2 => \{Tuple: +w => \{Tuple: +range => \{Tuple: ha => more => (%Equal.sym(Nt.Wd, t, t6, et2) : Packed(x, h, k, t2, 1n+p2, n, Fields(x, n, _, Place(), Fl.Val.length(vs), k, t8, At(h, m, e))); {\{Tuple: st => \{Tuple: fl22 => same => (+t3 = {t6 : Nt.Wd}; +a = Nat.add(Fl.Val.length(vs), Place()); +free = K.le.trans(1n+Nat.add(Fl.Val.length(vs), Place()), 24n, lo, place.low(Fl.Val.length(vs), t4), low); +top = K.le.trans(2n+j, hi, End(h), K.p2.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up); +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, t5, j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, K.p2.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), K.p2.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w); +more2 = {\{Given: \{Ss.Here: _ => _ => _ => new => old => _ => _ => \{Tuple: keeps => _ => ln22 => Rl.links.put(t7, wb, m, new, old, lo, hi, hi, [wa], a, Inr{free}, K.le.refl(hi), keeps, ln22); \{}}; \{}}; \{}} : @h4: Given -> @same2: Same(h4, m, Nt.Mem.put([wa], m, a)) -> @ln22: LinksAt(h4, t7, wb, m, lo, hi) -> LinksAt(h4, t7, wb, Nt.Mem.put([wa], m, a), lo, hi)}(h, same, more); round.go(n, x, fine, h, live0, room, k, m, e, vs, good, t4, u, t3, wa, {\{Given: \{Ss.Here: _ => _ => +g => _ => _ => _ => _ => up2 => Rf.load.yes(m, Hp.Eng.pages(g), j, wa, K.le.trans(1n+j, 2n+j, Hp.mul.words(g), K.succ.refl(j), up2), (%w : {Rf.Wds.first(Hp.Mem.words(2n, m, j)) == Rf.Wds.first(_) : Nt.Wd}; {==})); \{}}; \{}} : @h2: Given -> @+up2: Gc.Le(2n+j, End(h2)) -> {Nt.State.exp(Ss.Here.state(At(h2, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Con{t6, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}]}) == Some{wa} : Maybe<&2, Nt.Wd>}}(h, top), st, wb, Rf.data.word(u, wa, Gl.field.term(u, r2, gr), Gl.field.good(u, r2, gr), Sv.tree.word(Re.Tree.of(u), At(h, m, e), wa, Sp.tree.value(u), ha)), {\{Given: \{Ss.Here: _ => _ => g2 => _ => _ => _ => _ => up3 => Rf.load.yes(t5, Hp.Eng.pages(g2), 1n+j, wb, up3, (%w2 : {Rf.Wds.second(Hp.Mem.words(2n, t5, j)) == Rf.Wds.second(_) : Nt.Wd}; {==})); \{}}; \{}} : @h3: Given -> @+up3: Gc.Le(2n+j, End(h3)) -> {Nt.State.exp(Ss.Here.state(At(h3, t5, e)), Nt.Exp.load{Rt.L(0n), 1n}, Con{t6, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}, wa]}) == Some{wb} : Maybe<&2, Nt.Wd>}}(h, top), p2, t2, fields.one(x, n, t3, Place(), Fl.Val.length(vs), k, t8, At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, t4), {==}), p22 => made.run(r2, p2, p22, x, fine, h, live0, room, k, t5, e, Fl.Val.snoc(vs, u), Gl.snoc.good(vs, u, good, one), fl22, Rf.sum.next(vs, u, good, p2, sum), Gl.field.rest(u, r2, gr), lo, hi, low, up, wb, more2))); \{}}; \{}} : @+fi2: Fill(x, h, m, e, vs, u, wa) -> Packed(x, h, k, t2, 1n+p2, n, Fields(x, n, t6, Place(), Fl.Val.length(vs), k, t8, At(h, m, e)))}(fill(x, fine, h, live0, room, m, e, vs, good, t4, u, wa, ha, fl))); \{}}; \{}}; \{}}; \{}}; \{}}); \{}}); \{}}; \{}} : @+o2: Open(h, u, t7, t, m, e, lo, hi) -> Packed(x, h, k, t2, 1n+p2, n, Fields.Place(x, n, t, vs, k, h, m, e))}(links.open(h, u, t7, t, m, e, lo, hi, ln))
    case Fl.Val.lab{_} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.rfl{} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.opq{} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.tup{_, _, _} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.ctor{_, _} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.nat{_} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.u32{_} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.word{_, _} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.odd{_} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.fun{_, _} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)
    case Fl.Val.exp{_, _} _:
      K.ff(Packed.Total(x, h, k, vs, rest, p, n, t, m, e), gr)

# A constructor in place of pairs
# -------------------------------

# r gives the pairs of the constructor k2 of vs2, past the 16 words; the fields vs stay there
def Gone(+x: Ss.Fix, +h: Given, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(LinksAt(h, Te.tup.lab(k2, vs2), t, m2, Here.top(h), e2), Gc.Le(e2, End(h)))))))))

# A pair
# ------

def filled.live(-x: Ss.Fix, h: Given, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Ss.Here.live(x, At(h, m, e)):
  match h f:
    case Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{a, _}:
      a

def holds.same(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +e: Nat, +z: Gc.Tree, +w: Nt.Wd, same: Same(h, m, n), +hw: Ss.Here.holds(At(h, m, e), z, w)) -> Ss.Here.holds(At(h, n, e), z, w):
  match h same:
    case Given{Ss.Here{_, _, _, +new, +old}, _, _} Tuple{+keeps, _}:
      Ah.keep(z, m, new, old, n, new, old, keeps, w, hw)

# A constructor
# -------------

def back.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +t2: Nt.Wd) -> {Rf.Runs(x, 1n+n, Rf.Fields.back(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, t2], c) == Fields(x, n, t2, a, i, k, d, c) : Nt.Res}:
  +t1: Nt.Wd = Nt.Wd.num{Rf.Flag(d)}
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, t1, Nt.Wd.num{1n}, t2] : List<&2, Nt.Wd>}
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, Con{Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, i, k, d), Rk.exps.con(c, Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}, ls, t2, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{1n}, Nil{}}}}}}, Rk.exp.loc(c, 6n, ls, t2, {==}), Rk.exps.con(c, Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}, ls, Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{1n}, Nil{}}}}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exps.con(c, Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}, ls, Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{1n}, Nil{}}}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exps.con(c, Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}, ls, Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{1n}, Nil{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exps.con(c, Rt.L(4n), Con{Rt.L(5n), Nil{}}, ls, t1, Con{Nt.Wd.num{1n}, Nil{}}, Rk.exp.loc(c, 4n, ls, t1, {==}), Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{1n}, {==}), Ssim_ca.exps.nil(c, ls))))))))

# the rest of the code after a call that gives r
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Nt.Ins.run(n, Rf.Fields.back(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def call.run(+q: Nat, +x: Ss.Fix, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +r: Nt.Res, e: {Rs.Split(x, q, t, c) == r : Nt.Res}) -> {Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, a, i, k, d), c) == After(x, 1n+q, Args(t, a, i, k, d), r) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.call(q, Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back(), ls, Ss.Here.state(c), Ss.Fix.fs(x), [t], r, Rk.exps.con(c, Rt.L(0n), Nil{}, ls, t, Nil{}, Rk.exp.loc(c, 0n, ls, t, {==}), Ssim_ca.exps.nil(c, ls)), e)

# The rest of a list of fields
# ----------------------------

# the fields of a value that is no pair and no label are those of its constructor
def strict.view(p: Nat, v: Fl.Val, label: K.No(Sv.Is.label(v)), other: K.No(Ss.Is.pair(v))) -> {Ds.Strict.fields(p, v) == Ds.Fields.open(Fl.Val.view(v), p) : Maybe<&2, Fl.Val>}:
  match p v:
    case 0n Fl.Val.lab{_}:
      K.ft({Ds.Strict.fields(0n, v) == Ds.Fields.open(Fl.Val.view(v), 0n) : Maybe<&2, Fl.Val>}, label)
    case _ Fl.Val.rfl{}:
      {==}
    case _ Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{_, _, _}:
      K.ft({Ds.Strict.fields(0n, v) == Ds.Fields.open(Fl.Val.view(v), 0n) : Maybe<&2, Fl.Val>}, other)
    case _ Fl.Val.ctor{_, _}:
      {==}
    case _ Fl.Val.nat{_}:
      {==}
    case _ Fl.Val.u32{_}:
      {==}
    case _ Fl.Val.word{_, _}:
      {==}
    case _ Fl.Val.odd{_}:
      {==}
    case _ Fl.Val.fun{_, _}:
      {==}
    case _ Fl.Val.exp{_, _}:
      {==}
    case _ Fl.Val.nil{}:
      {==}
    case _ Fl.Val.con{_, _}:
      {==}
    case 1n+(+p1) Fl.Val.lab{_}:
      K.ft({Ds.Strict.fields(1n+p1, v) == Ds.Fields.open(Fl.Val.view(v), 1n+p1) : Maybe<&2, Fl.Val>}, label)
    case 1n+(+p1) Fl.Val.tup{_, _, _}:
      K.ft({Ds.Strict.fields(1n+p1, v) == Ds.Fields.open(Fl.Val.view(v), 1n+p1) : Maybe<&2, Fl.Val>}, other)
def open.if(+x: Ss.Fix, +n: Nat, +b: Bool, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, known: Sk.Is.known(w), ex: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, n, Rf.Fields.open(), Args(w, a, i, k, d), c) == Rf.Runs(x, n, Sr.Pick(b, Rf.Fields.free(), Rf.Fields.call()), Args(w, a, i, k, d), c) : Nt.Res}:
  +ls = Args(w, a, i, k, d)
  Sr.run.if(n, b, Te.exact.leaf(), Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Rf.Fields.free(), Rf.Fields.call(), ls, Ss.Here.state(c), Ss.Fix.fs(x),
    Rk.test.one(c, Te.exact.leaf(), Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), b, Sk.seen.exp(Sl.Tree.leaf{}, c, Rt.L(0n), ls, w, Rk.exp.loc(c, 0n, ls, w, {==}), known), ex))

def one.no(r: Bool, +w: Nt.Wd, er: {Sk.Wd.is_arr(w) == r : Bool}, +ex: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> K.No(Rs.Is.one(w)):
  match r er:
    case True{} yes:
      {\{Tuple: +a0 => \{Tuple: +s0 => \{Tuple: +k0 => \{Tuple: +u0 => e0 => (+e = {e0 : {w == Nt.Wd.arr{a0, s0, k0, u0} : Nt.Wd}}; %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a0, s0, k0, u0}, e) : K.No(Rs.Is.one(_)); {\{Zero: e2 => K.some.inj(Bool, True{}, False{}, e2); \{Succ: _ => _ => {==}; \{}}} : @k02: Nat -> @ex2: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, Nt.Wd.arr{a0, s0, k02, u0}), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>} -> K.No(Rs.Is.one(Nt.Wd.arr{a0, s0, k02, u0}))}(k0, (%e : {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; ex))); \{}}; \{}}; \{}}; \{}} : @o2: Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => {w == Nt.Wd.arr{a, s, k, u} : Nt.Wd})))) -> K.No(Rs.Is.one(w))}(Rf.arr.no(w, yes))
    case False{} no:
      Rf.not.one(w, no)

# a leaf gives odd{}; Rt.split makes the pairs of any other constructor
def ctor.run(b: Bool, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.is_good.value(v)), +label: K.No(Sv.Is.label(v)), +other: K.No(Ss.Is.pair(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}
  +known: Sk.Is.known(Sv.Val.word(v, a)), +ex: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  way: {Fields.word(x, n, v, a, vs, k, h, m) == Rf.Runs(x, n, Rf.Fields.open(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}) -> Packed(x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Te.ctor.length(k2, vs2, p2))), Rf.Bound(x, 1n+p2), n, Fields.word(x, n, v, a, vs, k, h, m)):
  match b ex:
    case True{} +ex1:
      +t3 = Sv.Val.word(v, a)
      +t1 = At(h, m, Here.top(h))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), Fields(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1), (%odd.run(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1) : {Fields(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1) == _ : Nt.Res}; %Rf.num.if(x, n, False{}, 5n, 1n, 0n, Rf.Fields.arr(), Rt.Ins.odd(), Args(t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b)), t1, {==}, {==}) : {Fields(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1) == _ : Nt.Res}; %open.if(x, n, b, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1, known, ex1) : {Fields(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, b), t1) == _ : Nt.Res}; way))
    case False{} +ex1:
      -t18: Nt.Ins = Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}
      +t12 = At(h, m, Here.top(h))
      -t11 = Rf.Total(vs, Te.ctor.length(k2, vs2, p2))
      +t8 = Fl.Val.is_data.go(vs, True{})
      +t6 = Sv.Val.word(v, a)
      -t17 = Args(t6, Place(), Fl.Val.length(vs), k, t8)
      {\{Zero: w0 => Inl{(w0, {==})}; \{Succ: +q => +w1 => (-t5 = Rf.Runs(x, 1n+q, t18, t17, t12); (+t4 = Fields(x, 1n+q, t6, Place(), Fl.Val.length(vs), k, t8, t12); (+some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Rf.few.of(Fl.Val.length(vs), p2, sum)); {\{Inl: \{Tuple: e => lt => Inl{(Equal.trans(Nt.Res, t4, t5, Nt.Res.more{}, w1, call.run(q, x, t6, Place(), Fl.Val.length(vs), k, t8, t12, Nt.Res.more{}, e)), Rf.steps.more(x, q, 1n+p2, lt))}; \{}}; \{Inr: \{Tuple: +t2 => \{Tuple: +m2 => \{Tuple: +e2 => \{Tuple: e => \{Tuple: fl22 => \{Tuple: links2 => up => (+r3 = {Nt.Res.ret{t2, Ss.Here.state(At(h, m2, e2))} : Nt.Res}; +next = Fields.Place(x, q, t2, vs, k, h, m2, e2); +one2 = {Equal.trans(Nt.Res, t4, t5, next, w1, (%back.run(x, q, t6, Place(), Fl.Val.length(vs), k, t8, At(h, m2, e2), t2) : {t5 == _ : Nt.Res}; call.run(q, x, t6, Place(), Fl.Val.length(vs), k, t8, t12, r3, e))) : {t4 == next : Nt.Res}}; packed.more(x, h, k, t11, 2n+p2, Rf.Bound(x, 1n+p2), Rf.steps.le(x, p2), 1n+q, t4, packed.step(x, h, k, t11, 1n+p2, q, t4, next, one2, made.run(Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl22, sum, (%ev : K.Yes(Sg.Fields.good(_)); Sg.view.good(v, gv)), Here.top(h), e2, room, up, t2, links2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @gone2: Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), q, Rs.Split(x, q, t6, t12)) -> Packed(x, h, k, t11, Rf.Bound(x, 1n+p2), 1n+q, t4)}({\{Ss.Fix: +y => +q2 => +max => +st => +ps => (+t9: Ss.Fix = Ss.Fix{y, q2, max, st, ps}; \{Tuple: +layout => named => \{Given: \{Ss.Here: +m0 => +r => +g => +new => +old => +a0 => +k0 => (+t14: Ss.Here = Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}; (+t7: Given = Given{Ss.Here{m0, r, g, new, old}, a0, k0}; \{Tuple: +lv => (+t13 = Sh.live.out(y, q2, max, st, ps, m0, r, g, new, old, lv); \{Tuple: +spare => far => room2 => \{Tuple: live => \{Tuple: +same => hl => hw2 => (+x1 = {t9 : Ss.Fix}; +h1 = {t14 : Ss.Here}; +t10 = Rs.Split(x1, q, t6, h1); -t16 = Gone(t9, t7, vs, k2, vs2, Rs.Split.steps(t9), q, t10); +one = Rf.says.some(x1, h1, k2, vs2, t6, q, t10, Fl.Val.view(v), ev, one.no(Sk.Wd.is_arr(t6), t6, {==}, ex1), Rs.split.value(v, a, x1, (layout, named), q, h1, live, {\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}} : @r2: Gc.Regs -> @h2: Gc.Le(Gc.add.hp(r2), Hp.Regs.most(y, r2)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.at(r2, Gc.Regs.hp(r2)))), Hp.Regs.most(y, Hp.Regs.at(r2, Gc.Regs.hp(r2))))}(r, spare), term, gv, other, hw2, Inl{one.no(Sk.Wd.is_arr(t6), t6, {==}, ex1)})); %Equal.sym(Nt.Res, Rs.Split(x1, q, t6, At(t7, m, Here.top(t7))), t10, {==}) : Gone(x1, t7, vs, k2, vs2, Rs.Split.steps(x1), q, _); {\{Inl: w1903 => Inl{w1903}; \{Inr: \{Tuple: +t => \{Tuple: c => \{Tuple: e1 => ln1 => {\{Ss.Here: +mc => +rc => +gc => +nc => +oc => e12 => (-t15: Nt.Res = Nt.Res.ret{t, Hp.State.of(mc, rc, gc)}; \{Tuple: lc => \{Tuple: \{Tuple: ka => \{Tuple: eg => \{Tuple: b2 => \{Tuple: er => _ => \{Tuple: \{Tuple: low => nd => \{Tuple: \{Tuple: wr => _ => links => (+h3 = {t7 : Given}; +hp = Gc.Regs.hp(r); +t19 = Rk.at.hp(r, hp); +hc = Gc.Regs.hp(rc); +xs = Re.Val.tree(vs, True{}); +e4 = Rf.hp.last(r, hp, b2, rc, er); +low2 = {(%t19 : Gc.Le(_, hc); low) : Gc.Le(hp, hc)}; +nd2 = {(%t19 : Gc.Le(hc, Nat.add(32n, _)); nd) : Gc.Le(hc, Nat.add(32n, hp))}; +wr2 = {(%t19 : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, hp, hc)}; +most = K.le.trans(hc, Nat.add(32n, hp), Hp.Regs.most(y, r), nd2, spare); +live3 = Hp.up(y, layout, q2, max, r, g, new, old, t13, hc, low2, most); +kn = Rl.keeps.narrow(m, new, old, mc, nc, oc, ka); +fit = Wr.live.fit(y, q2, max, r, g, new, old, t13); +own = {(kn, Rl.wrote.words(m, mc, hp, hc, wr2, a0, k0, Inr{K.le.trans(hc, Nat.add(32n, hp), a0, nd2, far)})) : Same(h3, m, mc)}; +same2 = Rl.wrote.words(m, mc, hp, hc, wr2, Place(), Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Gl.tree.count(vs, good)) : Gc.Le(Nat.add(_, Place()), hp); L.le([Fl.Val.length(vs), hp], [L.F{L.V{0n}, L.C{15n}}, L.F{L.C{24n}, L.V{1n}}], L.P{L.V{0n}, L.C{8n}}, L.V{1n}, (some, (hp.low(y, layout, r, new, old, fit), {==}))))}); +end = K.p2.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, layout, r, new, old, fit)); Inr{(t, (mc, (hc, (Equal.trans(Nt.Res, t10, t15, Nt.Res.ret{t, Hp.State.of(mc, Hp.Regs.at(r, hc), g)}, e12, (%e4 : {t15 == Nt.Res.ret{t, Hp.State.of(mc, _, g)} : Nt.Res}; %eg : {t15 == Nt.Res.ret{t, Hp.State.of(mc, rc, _)} : Nt.Res}; {==})), ((Sh.live.in(y, q2, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, Sh.live.flats(y, q2, max, st, ps, mc, rc, gc, nc, oc, lc)), (same.trans(h3, m0, m, mc, same, own), Ah.keep.list(xs, m, new, old, mc, new, old, kn, Place(), same2, hl))), ((%t19 : Rl.Links(Te.tup.lab(k2, vs2), t, mc, new, old, _, hc); links), (%Gr.live.pages(y, q2, max, r, g, new, old, t13) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Gc.Regs.end(r), most, end))))))))}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @c2: Ss.Here -> @+e12: {t10 == Ss.ret.state(t, c2) : Nt.Res} -> @+ln12: Rl.Linked(t9, 0n, t14, c2, Te.tup.lab(k2, vs2), t) -> t16}(c, e1, ln1); \{}}; \{}}; \{}}; \{}}} : @c12: Rs.Chained(t9, t14, k2, vs2, Rs.Split.steps(t9), q, t10) -> t16}(one)); \{}}; \{}}; \{}}); \{}})); \{}}; \{}}; \{}}); \{}} : @x2: Ss.Fix -> @+fine2: Ss.Fix.fine(x2) -> @h4: Given -> @+live02: Ok(x2, h4) -> @+room2: Gc.Le(24n, Here.top(h4)) -> @+fl2: Filled(x2, h4, m, Here.top(h4), vs) -> @+hw2: Ss.Here.holds(At(h4, m, Here.top(h4)), Re.Tree.of(v), t6) -> Gone(x2, h4, vs, k2, vs2, Rs.Split.steps(x2), q, Rs.Split(x2, q, t6, At(h4, m, Here.top(h4))))}(x, fine, h, live0, room, fl, hw))))); \{}}} : @n2: Nat -> @way2: {Fields.word(x, n2, v, a, vs, k, h, m) == Rf.Runs(x, n2, t18, t17, t12) : Nt.Res} -> Packed(x, h, k, t11, Rf.Bound(x, 1n+p2), n2, Fields.word(x, n2, v, a, vs, k, h, m))}(n, (%open.if(x, n, b, t6, Place(), Fl.Val.length(vs), k, t8, t12, known, ex1) : {Fields.word(x, n, v, a, vs, k, h, m) == _ : Nt.Res}; way))

def open.full(c: Maybe<&2, Fl.View>) -> {None{} == Ds.Fields.open(c, 0n) : Maybe<&2, Fl.Val>}:
  match c:
    case None{}:
      {==}
    case Some{Fl.View{+k2, +vs2}}:
      -t1 = Fl.Fields.ctor(False{}, Fl.Val.con{Fl.Val.lab{k2}, vs2})
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, A1.lt.none(Fl.Val.length(vs2))) : {None{} == Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(c), None{}, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})) : Maybe<&2, Fl.Val>}
      Equal.sym(Maybe<&2, Fl.Val>, Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(c), None{}, t1), None{}, By.bool(Ds.View.leaf(c), b => {Bool.pick(Maybe<&2, Fl.Val>, b, None{}, t1) == None{} : Maybe<&2, Fl.Val>}, {==}, {==}))

def other.at(p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.is_good.value(v)), +label: K.No(Sv.Is.label(v)), +other: K.No(Ss.Is.pair(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(x, h, k, Rf.Total(vs, Ds.Fields.open(c, p)), Rf.Bound(x, p), n, Fields.word(x, n, v, a, vs, k, h, m)):
  match p c:
    case 0n +c1:
      +t1 = Rf.Unit.name()
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{t1}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, t1)}, Some{False{}}, Sv.test.lab(v, t1, a, Nt.Wd.none{}, term), (%Rf.lab.no(v, t1, label) : {Some{Sv.Is.lab(v, t1)} == Some{_} : Maybe<&2, Bool>}; {==}))
      %open.full(c1) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, 0n), n, Fields.word(x, n, v, a, vs, k, h, m))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields.word(x, n, v, a, vs, k, h, m), fields.full(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +t6 = Sv.Val.word(v, a)
      +t5 = Rf.Unit.name()
      +t4 = M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum))
      +t3 = Fields.word(x, n, v, a, vs, k, h, m)
      -t2 = Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, t6), Nt.Wd.none{})
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{t5}, t6, Nt.Wd.none{}), Some{Sv.Is.lab(v, t5)}, Some{False{}}, Sv.test.lab(v, t5, a, Nt.Wd.none{}, term), (%Rf.lab.no(v, t5, label) : {Some{Sv.Is.lab(v, t5)} == Some{_} : Maybe<&2, Bool>}; {==}))
      +h5 = Equal.trans(Maybe<&2, Bool>, Sv.run.is_ctor(v, a), Some{Sv.Is.ctor(v)}, Some{Rf.Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        (%ev : {Some{Sv.Is.ctor(v)} == Some{Rf.Is.some(_)} : Maybe<&2, Bool>}; %Rf.ctor.view(v, term) : {Some{Sv.Is.ctor(v)} == Some{_} : Maybe<&2, Bool>}; {==}))
      {\{None: ev2 => _ => g5 => odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), t3, fields.none(x, n, t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, t4, Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5)); \{Some: \{Fl.View: +k2 => +vs2 => ev2 => ex1 => g5 => (%Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), Rf.lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, Ds.leaf.View(k2, vs2), None{}, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2}))), Rf.Bound(x, 1n+p2), n, t3); ctor.run(Ds.leaf.View(k2, vs2), n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k2, vs2, ev2, Sk.known(v, a, term), ex1, (-t1 = Fields(x, n, t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))); %rest.if(x, n, True{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), g5) : {t1 == _ : Nt.Res}; %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rf.eq.L(), Rf.Fields.split(), t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other)) : {t1 == _ : Nt.Res}; %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other)) : {t1 == _ : Nt.Res}; %Rf.num.if(x, n, False{}, 2n, Fl.Val.length(vs), 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h)), {==}, t4) : {t1 == _ : Nt.Res}; %rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1) : {t1 == _ : Nt.Res}; fields.start(x, n, t6, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))))); \{}}; \{}}} : @c2: Maybe<&2, Fl.View> -> @+ev2: {Fl.Val.view(v) == c2 : Maybe<&2, Fl.View>} -> @+ex2: {t2 == Some{Ds.View.leaf(c2)} : Maybe<&2, Bool>} -> @h52: {Sv.run.is_ctor(v, a) == Some{Rf.Is.some(c2)} : Maybe<&2, Bool>} -> Packed(x, h, k, Rf.Total(vs, Ds.Fields.open(c2, 1n+p2)), Rf.Bound(x, 1n+p2), n, t3)}(c1, ev, (%ev : {t2 == Some{Ds.View.leaf(_)} : Maybe<&2, Bool>}; (%{\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Bool.and(a2, b2) == Bool.and(b2, a2) : Bool}}(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.leaf()), Nat.is_eq(1n, Sv.View.count(Fl.Val.view(v)))) : {t2 == Some{_} : Maybe<&2, Bool>}; Sk.test.exact(v, Sl.Name.leaf(), 1n, a, term))), h5)

# the label at the end of the pairs
def lab.run(b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Rf.Unit.name()) == b : Bool}) -> Packed(x, h, k, Rf.Total(vs, Fl.Fields.end(b)), Rf.Bound(x, p), n, Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), Rf.Bound(x, p0), Nt.Wd.lab{k0}, (%e : {Some{Sd.Name.is_eq(k0, Rf.Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}))
    case False{} 0n:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), (%e : {Some{Sd.Name.is_eq(k0, Rf.Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}), Rf.full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), (%e : {Some{Sd.Name.is_eq(k0, Rf.Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}), M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

# LAW: Rt.fields gives the constructor of the fields vs and of those that the pairs of v hold
def fields.at(p: Nat, +v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.is_good.value(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p, v)), Rf.Bound(x, p), n, Fields.word(x, n, v, a, vs, k, h, m)):
  match p v:
    case 0n Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Rf.Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Rf.Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields.word(x, n, v, a, vs, k, h, m), fields.full(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p1), Fields.word(x, n, v, a, vs, k, h, m), fields.none(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      +t9 = Fl.Val.snoc(vs, a0)
      +t7: Nt.Wd = Nt.Wd.num{Fl.Val.length(vs)}
      +t6 = Rf.few.of(Fl.Val.length(vs), p1, sum)
      +t5 = At(h, m, Here.top(h))
      -t4 = Rf.Total(t9, Ds.Strict.fields(p1, b0))
      +t3 = Sv.Val.word(v, a)
      -t1 = Packed(x, h, k, t4, 1n+Rf.Bound(x, p1), n, Fields.word(x, n, v, a, vs, k, h, m))
      %Rf.total.map(Ds.Strict.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Rf.Bound(x, 1n+p1), n, Fields.word(x, n, v, a, vs, k, h, m))
      +ls = {Con{t3, [Nt.Wd.adr{Place()}, t7, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}]} : List<&2, Nt.Wd>}
      {\{Tuple: +v2 => (+t8 = put.length(v2, m, vs); (+t2 = At(h, t8, Here.top(h)); \{Tuple: ld => +hv => {\{Tuple: st => \{Tuple: fl22 => same => (+ls2 = {Con{t3, [Nt.Wd.adr{Place()}, t7, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}, v2]} : List<&2, Nt.Wd>}; +c2 = t2; {\{Tuple: +t22 => \{Tuple: ld2 => +h22 => round.go(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, t6, a0, t3, v2, ld, st, t22, Rf.data.word(a0, v2, Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv), Sv.tree.word(Re.Tree.of(a0), t5, v2, Sp.tree.value(a0), hv)), ld2, Rf.Bound(x, p1), t4, fields.one(x, n, t3, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), t5, {==}, M.ne.lt(Fl.Val.length(vs), 15n, t6), {==}), +q2 => Rf.by.word(b0, t22, t2, w => Packed(x, h, k, t4, Rf.Bound(x, p1), q2, Fields(x, q2, w, Place(), Fl.Val.length(t9), k, Te.go.snoc(vs, a0), t2)), Sv.tree.word(Re.Tree.of(b0), t2, t22, Sp.tree.value(b0), h22), h22, j => hj => fields.at(p1, b0, j, q2, x, fine, h, live0, room, k, t8, t9, Gl.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.is_good.value(a0), True{}, K.and.i(Fl.Val.is_term(a0), Re.is_good.value(a0), Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv)), {==})), fl22, Rf.sum.next(vs, a0, good, p1, sum), Rf.tup.b(a0, b0, gv), Rf.tup.gb(a0, b0, gv), hj))); \{}}; \{}} : @o2: Hp.Ex(Nt.Wd, y2 => Gc.And({Nt.State.exp(Ss.Here.state(t2), Nt.Exp.load{Rt.L(0n), 1n}, Con{t3, [Nt.Wd.adr{Place()}, t7, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}, v2]}) == Some{y2} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(t2, Re.Tree.of(b0), y2))) -> t1}(Sh.load(x, fine, c2, filled.live(x, h, t8, Here.top(h), t9, fl22), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Te.tup.Q1(a0, b0)), Re.trees.of(a0, b0), t3, holds.same(h, m, t8, Here.top(h), Re.Tree.of(Te.tup.Q1(a0, b0)), t3, same, hw), 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), ls2, Rk.exp.loc(c2, 0n, ls2, t3, {==})))); \{}}; \{}} : @+fi2: Fill(x, h, m, Here.top(h), vs, a0, v2) -> t1}(fill(x, fine, h, live0, room, m, Here.top(h), vs, good, t6, a0, v2, hv, fl)); \{}})); \{}} : @o3: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(t5), Nt.Exp.load{Rt.L(0n), 0n}, Con{t3, [Nt.Wd.adr{Place()}, t7, Nt.Wd.lab{k}, Rf.num.Flag(vs), Nt.Wd.num{1n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(t5, Re.Tree.of(a0), y))) -> t1}(Sh.load(x, fine, t5, filled.live(x, h, m, Here.top(h), vs, fl), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Te.tup.Q1(a0, b0)), Re.trees.of(a0, b0), t3, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), ls, Rk.exp.loc(t5, 0n, ls, t3, {==})))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p1), Fields.word(x, n, v, a, vs, k, h, m), fields.two(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case +p0 Fl.Val.rfl{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.opq{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nat{+n0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.u32{+u0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.word{+n0, +w0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.odd{_}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, v)), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m)), term)
    case +p0 Fl.Val.fun{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, v), Ds.Fields.open(Fl.Val.view(v), p0), strict.view(p0, v, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nil{}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, v)), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m)), term)
    case +p0 Fl.Val.con{_, _}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, v)), Rf.Bound(x, p0), n, Fields.word(x, n, v, a, vs, k, h, m)), term)
