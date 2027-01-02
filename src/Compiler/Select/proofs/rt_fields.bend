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
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ./sim_open.bend as Op
import ./sim_seen.bend as Sk
import ./sim_node.bend as Nd
import ./sim_flat.bend as Sf
import ./rt_kit.bend as Rk
import ./rt_links.bend as Rl
import ./rt_split.bend as Rs
import ../../../Shared/proofs/split.bend as By
import ./join_env.bend as Je
import ./good_list.bend as Gl
import ../../../Shared/proofs/arith.bend as A1
import ./sim_env.bend as Ssim_en
import ./sim_call.bend as Ssim_ca
import ./terms.bend as Te
import ../../Runtime/proofs/terms.bend as Te2

# Lists of fields
# ---------------

# a list is Data when all its values are
# one word more holds one field more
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

def put.length(v: Nt.Wd, m: List<&2, Nt.Wd>, vs: Fl.Val, h: Ss.Here) -> List<&2, Nt.Wd>:
  Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Here.hp(h)))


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
  L.le([l, hp, lim, s], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}], L.p.C(), L.P{L.V{3n}, L.V{2n}}, (few, (room, {==})))

def room.of(r: Gc.Regs, h: Gc.Regs.room(r, 16n)) -> Gc.Le(Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.lim(r)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

# LAW: the next field goes to its place
def fill(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), v), fl: Filled(x, h, m, e, vs)) -> Fill(x, h, m, e, vs, u, v):
  match x fine h fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+live, Tuple{+keeps, hl}}:
      +t1 = Sh.live.out(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live)
      +l = Fl.Val.length(vs)
      +hp = Gc.Regs.hp(r)
      +a = Nat.add(l, hp)
      -t2 = Hp.And.apart(new, a, old)
      +r1 = Hp.Regs.at(r, e)
      +n = Nt.Mem.put([v], m, a)
      +xs = Re.Val.tree(vs, True{})
      +most = {place.le(l, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), few, room.of(r, room)) : Gc.Le(1n+a, Hp.Regs.most(y, r))}
      +top = K.p2.snd(Gc.Le(4n, Gc.Regs.end(r1)), Gc.Le(Hp.Regs.most(y, r1), Gc.Regs.end(r1)), Ce.end.of(y, layout, r1, new, old, Wr.live.fit(y, q, max, r1, g, new, old, t1)))
      +low = K.le.trans(1n+a, Hp.Regs.most(y, r), Gc.Regs.end(r1), most, (%Rl.at.most(y, r, e) : Gc.Le(_, Gc.Regs.end(r1)); top))
      +ap = Hp.apart.hp(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)), a, 1n, L.le.up(l, hp), Inl{most})
      +ap2 = K.p2.snd(Gc.Le(4n, a), t2, ap)
      +own = Ah.put(m, new, old, [v], a, K.p2.fst(Gc.Le(4n, a), t2, ap), K.p2.fst(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2), K.p2.snd(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2))
      +same = M.put.low([v], Gc.Tree.count(xs), m, a, hp, (%Equal.sym(Nat, Gc.Tree.count(xs), l, Gl.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), a); K.le.refl(a)))
      (Hp.store(y, q, max, m, r1, g, new, old, t1, a, v, M.lt.of(a, Gc.Regs.end(r1), low), Rk.not.flat(a, K.p2.fst(Gc.Le(4n, a), t2, ap))), ((Sh.live.in(y, q, max, st, ps, n, r1, g, new, old, t1, Ah.flats.put([v], m, a, max, K.p2.fst(Gc.Le(4n, a), t2, ap), Sh.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live))), (Ah.keeps.trans(m0, new, old, m, new, old, n, new, old, keeps, own), Gl.list.snoc(vs, u, n, new, old, hp, good, Ah.keep.list(xs, m, new, old, n, new, old, own, hp, same, hl), (%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), v, M.get.same(m, a, v)) : Ah.Holds(Re.Tree.of(u), n, new, old, _); Ah.keep(Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own))

# The code of Rt.fields
# ---------------------

def Unit.name() -> List<&2, Word(8n)>:
  Pg.Program.name.unit()

def run.lab(t: Nt.Wd) -> Maybe<&2, Bool>:
  Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{})


def Fields.jump() -> Nt.Ins:
  Rt.Go(Rt.Rt.fields(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)])

def Fields.take() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{Rt.Plus(Rt.L(1n), Rt.L(2n)), 0n, Rt.L(6n), Fields.jump()}}

def Fields.back() -> Nt.Ins:
  Rt.Go(Rt.Rt.fields(), [Rt.L(6n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])

def Fields.call() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Fields.back()}

# the pairs of a flat array of one element, whose word is the local 6
def Fields.pairs() -> Nt.Ins:
  Rt.Two(Rt.L(6n), Rt.Lab(Unit.name()), Rt.Two(Rt.Lab(Sl.Name.leaf()), Rt.L(7n), Rt.Go(Rt.Rt.fields(), [Rt.L(8n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])))

def Fields.back.leaf() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(1n), Rt.N(16n)), Fields.pairs()}

def Fields.leaf.call() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.leaf(), [Rt.L(0n)], Fields.back.leaf()}

def Fields.leaf() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, Fields.leaf.call()}

def Fields.arr() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Fields.leaf(), Fields.call())

def Fields.free() -> Nt.Ins:
  Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.arr(), Rt.Ins.odd())

def Fields.open() -> Nt.Ins:
  Rt.If1(Te.exact.leaf(), Sl.Exp.tree(Rt.L(0n)), Fields.free(), Fields.call())

def Fields.split() -> Nt.Ins:
  Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Fields.open(), Rt.Ins.odd())

def eq.L() -> Nt.Ins:
  Rt.Eq(Rt.L(5n), Rt.N(0n), Fields.take(), Fields.split())


def Fields.q2() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), eq.L(), Fields.split())

def Fields.live() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Fields.take(), Fields.q2())

def Fields.more() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(15n), Rt.Ins.odd(), Fields.live())

def Fields.last() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, Te.eq.L()}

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

def num.Flag(vs: Fl.Val) -> Nt.Wd:
  Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}


# the words of a call: the rest t, the place a of the cell, i fields so far, the label k; d: the
# fields so far are Data
def Args(+t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> List<&2, Nt.Wd>:
  [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}]

def Args.hp(t: Nt.Wd, h: Ss.Here, +vs: Fl.Val, k: List<&2, Word(8n)>) -> List<&2, Nt.Wd>:
  Args(t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))


def Fields(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.fields(), Args(t, a, i, k, d), c)

def Fields.hp(x: Ss.Fix, n: Nat, t: Nt.Wd, +h: Ss.Here, +vs: Fl.Val, k: List<&2, Word(8n)>, m: List<&2, Nt.Wd>, e: Nat) -> Nt.Res:
  Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))


# the run of the code e on these words
def Runs(+x: Ss.Fix, +n: Nat, +e: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> Nt.Res:
  Ss.run.fs(n, e, ls, c, x)

def fields.start(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.code(), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.fn.run(n, Nt.Fn.rt{Rt.Rt.fields()}, 6n, Fields.code(), Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), fields.found(x), {==})

# a test of the rest t, and one whether two locals are the same number
def rest.if(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Ins, +f: Nt.Ins, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h: {Nt.Test.run(o, t, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Runs(x, n, Rt.If1(o, Rt.L(0n), e, f), Args(t, a, i, k, d), c) == Runs(x, n, Sr.Pick(b, e, f), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), e, f, Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, o, Rt.L(0n), Args(t, a, i, k, d), t, b, Rk.exp.loc(c, 0n, Args(t, a, i, k, d), t, {==}), h))

def num.if(+x: Ss.Fix, +n: Nat, +b: Bool, +j: Nat, +u: Nat, +v: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, g: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{u}} : Maybe<&2, Nt.Wd>}, h: {Nat.is_eq(u, v) == b : Bool}) ->
  {Runs(x, n, Rt.Eq(Rt.L(j), Rt.N(v), e, f), ls, c) == Runs(x, n, Sr.Pick(b, e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, b, Nt.Test.eq{}, Rt.L(j), Rt.N(v), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(j), Rt.N(v), ls, Nt.Wd.num{u}, Nt.Wd.num{v}, Some{b}, Rk.exp.loc(c, j, ls, Nt.Wd.num{u}, g), Ssim_en.exp.imm(c, Nt.Wd.num{v}, ls), (%h : {Some{Nat.is_eq(u, v)} == Some{_} : Maybe<&2, Bool>}; {==})))

# The end
# -------

# the word of the constructor k of n fields at a; d: it is Data
def Pack.word(n: Nat, k: List<&2, Word(8n)>, d: Bool, a: Nat) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.ctor{k}
    case 1n+p:
      Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, a, False{}}

def data.end(+x: Ss.Fix, +n: Nat, d: Bool, +t: Nt.Cell, +a: Nat, +c: Ss.Here, +l0: Nt.Wd, +l1: Nt.Wd, +l2: Nt.Wd, +l3: Nt.Wd, +l5: Nt.Wd, +fits: K.Yes(Nt.Nat.fits8(a))) ->
  {Runs(x, n, Te.eq.L(), [l0, l1, l2, l3, Nt.Wd.num{Flag(d)}, l5, Nt.Wd.ptr{t, False{}, a, False{}}], c) == Nt.Res.ret{Nt.Wd.ptr{t, d, a, False{}}, Ss.Here.state(c)} : Nt.Res}:
  match d:
    case True{}:
      +t1: Nt.Wd = Nt.Wd.ptr{t, False{}, a, False{}}
      +ls = {[l0, l1, l2, l3, Nt.Wd.num{1n}, l5, t1] : List<&2, Nt.Wd>}
      %Sr.run.ret(n, Rt.Op1(Nt.Op.data{}, Rt.L(6n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ptr{t, d, a, False{}},
          Rk.exp.op(c, Nt.Op.data{}, Rt.L(6n), Sl.Exp.any(), ls, t1, Nt.Wd.none{}, Some{Nt.Wd.ptr{t, d, a, False{}}}, Rk.exp.loc(c, 6n, ls, t1, {==}), Ssim_en.exp.imm(c, Nt.Wd.none{}, ls), O.fit.yes(Nt.Wd.ptr{t, d, a, False{}}, Nt.Nat.fits8(a), fits))) : {Runs(x, n, Te.eq.L(), ls, c) == _ : Nt.Res}
      num.if(x, n, d, 4n, 1n, 1n, Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}, ls, c, {==}, {==})
    case False{}:
      +ls = {[l0, l1, l2, l3, Nt.Wd.num{0n}, l5, Nt.Wd.ptr{t, d, a, d}] : List<&2, Nt.Wd>}
      %Sr.run.ret(n, Rt.L(6n), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ptr{t, d, a, d}, Rk.exp.loc(c, 6n, ls, Nt.Wd.ptr{t, d, a, d}, {==})) : {Runs(x, n, Te.eq.L(), ls, c) == _ : Nt.Res}
      num.if(x, n, d, 4n, 0n, 1n, Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)}, ls, c, {==}, {==})

def odd.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.ret(n, Rt.Op1(Nt.Op.odd{}, Rt.L(3n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.odd{k}, Rk.exp.op(c, Nt.Op.odd{}, Rt.L(3n), Sl.Exp.any(), ls, Nt.Wd.lab{k}, Nt.Wd.none{}, Some{Nt.Wd.odd{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Ssim_en.exp.imm(c, Nt.Wd.none{}, ls), {==}))

def build.fits(+k: List<&2, Word(8n)>, +p: Nat, +few: Gc.Le(1n+p, 15n)) -> {Nt.Op.run(Nt.Op.build{}, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}} : Maybe<&2, Nt.Wd>}:
  -t1: Nt.Wd = Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}
  %Equal.sym(Bool, Nat.is_lt(p, 15n), True{}, K.le.lt(p, 15n, few)) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(_, t1), w => Nt.Wd.fit(w)) == Some{t1} : Maybe<&2, Nt.Wd>}
  {==}

def fields.last(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: K.Yes(Nt.Nat.fits8(a)), h1: {run.lab(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  +t1: Nt.Exp = Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}
  %By.nat(i, i2 => @+few2: Gc.Le(i2, 15n) -> {Runs(x, n, Fields.end(), Args(t, a, i2, k, d), c) == Nt.Res.ret{Pack.word(i2, k, d, a), Ss.Here.state(c)} : Nt.Res}, +few2 => (+ls = Args(t, a, 0n, k, d); (%Sr.run.ret(n, t1, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{k}, Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.N(0n), ls, Nt.Wd.lab{k}, Nt.Wd.num{0n}, Some{Nt.Wd.ctor{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Ssim_en.exp.imm(c, Nt.Wd.num{0n}, ls), {==})) : {Runs(x, n, Fields.end(), ls, c) == _ : Nt.Res}; num.if(x, n, True{}, 2n, 0n, 0n, Nt.Ins.ret{t1}, Fields.last(), ls, c, {==}, {==}))), +p => few2 => (+ls = Args(t, a, 1n+p, k, d); +q = {Nt.Cell.ctor{k, 1n+p} : Nt.Cell}; +new = {Nt.Wd.ptr{q, False{}, a, False{}} : Nt.Wd}; +e = Te.eq.L(); +made = Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.L(2n), ls, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}, Some{Nt.Wd.ptr{q, False{}, 0n, False{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), build.fits(k, p, few2)); (%data.end(x, n, d, q, a, c, t, Nt.Wd.adr{a}, Nt.Wd.num{1n+p}, Nt.Wd.lab{k}, Nt.Wd.num{0n}, fits) : {Runs(x, n, Fields.end(), ls, c) == _ : Nt.Res}; %Sr.run.let(n, Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, e, ls, Ss.Here.state(c), Ss.Fix.fs(x), new, Rk.exp.op(c, Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n), ls, Nt.Wd.ptr{q, False{}, 0n, False{}}, Nt.Wd.adr{a}, Some{new}, made, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), O.move(q, False{}, 0n, False{}, a, fits))) : {Runs(x, n, Fields.end(), ls, c) == _ : Nt.Res}; num.if(x, n, False{}, 2n, 1n+p, 0n, Nt.Ins.ret{t1}, Fields.last(), ls, c, {==}, {==}))))(few) : {Fields(x, n, t, a, i, k, d, c) == _ : Nt.Res}
  %rest.if(x, n, True{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {Fields(x, n, t, a, i, k, d, c) == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

# the ways through the tests
def fields.full(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.Yes(Nat.is_eq(i, 15n))) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %odd.run(x, n, t, a, i, k, d, c) : {t1 == _ : Nt.Res}
  %num.if(x, n, True{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.one(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.two(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{False{}} : Maybe<&2, Bool>}, h4: {Te.run.Q2(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %num.if(x, n, True{}, 5n, 0n, 0n, Fields.take(), Fields.split(), Args(t, a, i, k, d), c, {==}, {==}) : {t1 == _ : Nt.Res}
  %rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, eq.L(), Fields.split(), t, a, i, k, d, c, h4) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.none(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{False{}} : Maybe<&2, Bool>}, h4: {Te.run.Q2(t) == Some{False{}} : Maybe<&2, Bool>}, h5: {Te.run.is_ctor(t) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %odd.run(x, n, t, a, i, k, d, c) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.is_ctor{}, Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, eq.L(), Fields.split(), t, a, i, k, d, c, h4) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

def fields.ctor(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {run.lab(t) == Some{False{}} : Maybe<&2, Bool>}, h2: K.No(Nat.is_eq(i, 15n)), h3: {Te.run.pair(t) == Some{False{}} : Maybe<&2, Bool>}, h4: {Te.run.Q2(t) == Some{False{}} : Maybe<&2, Bool>}, h5: {Te.run.is_ctor(t) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Runs(x, n, Fields.open(), Args(t, a, i, k, d), c) : Nt.Res}:
  -t1 = Fields(x, n, t, a, i, k, d, c)
  %rest.if(x, n, True{}, Nt.Test.is_ctor{}, Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, eq.L(), Fields.split(), t, a, i, k, d, c, h4) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Fields.take(), Fields.q2(), t, a, i, k, d, c, h3) : {t1 == _ : Nt.Res}
  %num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Fields.live(), Args(t, a, i, k, d), c, {==}, h2) : {t1 == _ : Nt.Res}
  %rest.if(x, n, False{}, Nt.Test.lab{Unit.name()}, Fields.end(), Fields.more(), t, a, i, k, d, c, h1) : {t1 == _ : Nt.Res}
  fields.start(x, n, t, a, i, k, d, c)

# A field
# -------

# the word v of the field goes to its place
def take.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +c2: Ss.Here, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, a, i, k, d)) == Some{v} : Maybe<&2, Nt.Wd>}, +fits: K.Yes(Nt.Nat.fits(Nat.add(i, a))),
  hs: {Nt.State.store(Ss.Here.state(c), Nat.add(i, a), v) == Some{Ss.Here.state(c2)} : Maybe<&2, Nt.State>}) -> {Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) == Runs(x, n, Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v], c2) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  +ls7 = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +to = Rt.Plus(Rt.L(1n), Rt.L(2n))
  +sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(1n), Rt.L(2n), ls7, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, Rk.exp.loc(c, 1n, ls7, Nt.Wd.adr{a}, {==}), Rk.exp.loc(c, 2n, ls7, Nt.Wd.num{i}, {==}), O.plus(a, i, fits))
  %Sr.run.store(n, to, 0n, Rt.L(6n), Fields.jump(), ls7, Ss.Here.state(c), Ss.Fix.fs(x), Nat.add(i, a), v, Ss.Here.state(c2),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Ss.exp.state(c, to, ls7), Some{Nt.Wd.adr{Nat.add(i, a)}}, sum) : {Nt.Wd.plus(_, 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Ss.exp.state(c, to, ls7), 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}),
      Rk.exp.loc(c, 6n, ls7, v, {==}), hs) : {Runs(x, n, Fields.take(), Args(t, a, i, k, d), c) == _ : Nt.Res}
  Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{to, 0n, Rt.L(6n), Fields.jump()}, ls, Ss.Here.state(c), Ss.Fix.fs(x), v, e)

# whether the fields so far are Data
def flag.exp(b: Bool, d: Bool, +c: Ss.Here, +l0: Nt.Wd, +l1: Nt.Wd, +l2: Nt.Wd, +l3: Nt.Wd, +l5: Nt.Wd, +l6: Nt.Wd) ->
  {Nt.State.exp(Ss.Here.state(c), Bool.pick(Nt.Exp, b, Rt.L(4n), Rt.N(0n)), [l0, l1, l2, l3, Nt.Wd.num{Flag(d)}, l5, l6]) == Some{Nt.Wd.num{Flag(Bool.and(d, b))}} : Maybe<&2, Nt.Wd>}:
  match b d:
    case True{} True{}:
      Rk.exp.loc(c, 4n, [l0, l1, l2, l3, Nt.Wd.num{1n}, l5, l6], Nt.Wd.num{1n}, {==})
    case True{} False{}:
      Rk.exp.loc(c, 4n, [l0, l1, l2, l3, Nt.Wd.num{0n}, l5, l6], Nt.Wd.num{0n}, {==})
    case False{} True{}:
      Ssim_en.exp.imm(c, Nt.Wd.num{0n}, [l0, l1, l2, l3, Nt.Wd.num{1n}, l5, l6])
    case False{} False{}:
      Ssim_en.exp.imm(c, Nt.Wd.num{0n}, [l0, l1, l2, l3, Nt.Wd.num{0n}, l5, l6])

# What the loop gives
# -------------------

# the fields vs, then those of m
def Total(+vs: Fl.Val, m: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match m:
    case Some{more}:
      Some{Fl.Val.append(vs, more)}
    case None{}:
      m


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
      Gc.And(Filled(x, h, m, e, vs), Gc.And(K.Yes(Re.is_good.fields(vs)), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(x, h, m, e, Fl.Val.nil{})

# the heap k has the cells of h, and more; the place is free in it too
def Over(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.room(k, 16n), Gc.And(Ss.Here.after(0n, h, k), {Here.hp(k) == Here.hp(h) : Nat})))

def over.refl(+x: Ss.Fix, +h: Ss.Here, live: Ss.Here.live(x, h), room: Ss.Here.room(h, 16n)) -> Over(x, h, h):
  (live, (room, (Sh.after.refl(h), {==})))

# r, a run of n steps, makes the constructor k of the fields c in the place that h has for it;
# or n is less than b. Before the place there can be new cells
def Packed(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Ss.Here, +i => Gc.And(Over(x, h, i), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Pack.of(c, k, Here.hp(h)), Ss.Here.state(At(i, m, e))} : Nt.Res}, Pack.says(x, i, c, m, e)))))))

def Packed.Total(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +rest: Fl.Val, +p: Nat, +n: Nat, t: Nt.Wd, m: List<&2, Nt.Wd>, e: Nat) -> Data:
  Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))


def packed.over(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, over: Over(x, h, i), +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res, g: Packed(x, i, k, c, b, n, r)) -> Packed(x, h, k, c, b, n, r):
  match over g:
    case _ Inl{_}:
      g
    case Tuple{_, Tuple{_, Tuple{a1, e0}}} Inr{Tuple{+j, Tuple{Tuple{live, Tuple{room, Tuple{a2, e2}}}, Tuple{+m, Tuple{+e, Tuple{er, says}}}}}}:
      +e1 = {e0 : {Here.hp(i) == Here.hp(h) : Nat}}
      Inr{(j, ((live, (room, (Rk.after.join(0n, 0n, h, i, j, a1, a2), (%e1 : {Here.hp(j) == _ : Nat}; e2)))),
        (m, (e, ((%e1 : {r == Nt.Res.ret{Pack.of(c, k, _), Ss.Here.state(At(j, m, e))} : Nt.Res}; er), says)))))}

def packed.step(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+i, (over, (+m, (+e1, (g1, s)))))}:
      Inr{(i, (over, (m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Pack.of(c, k, Here.hp(h)), Ss.Here.state(At(i, m, e1))}, e, g1), s)))))}

def packed.eq(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Packed(x, h, k, c, b, n, _)
  g

def packed.more(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(x, h, k, c, a, n, r)) -> Packed(x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{_}:
      g

# One round
# ---------

def num.fits(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> K.Yes(Nt.Nat.fits(Nat.add(l, Here.hp(h)))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Gc.Regs.end(r)
      +a = Nat.add(l, Gc.Regs.hp(r))
      +top = K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))
      Ft.below(a, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, Hp.Regs.most(y, r), end, place.le(l, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), few, room.of(r, room)), top)))

# the word of a field says whether the field is Data
def data.word(+u: Fl.Val, +v: Nt.Wd, +tu: K.Yes(Fl.Val.is_term(u)), +gu: K.Yes(Re.is_good.value(u)), e: Hp.Ex(Sv.Ad, j => {v == Sv.word.of(u, j) : Nt.Wd})) -> {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>}:
  (+j, ev) = e
  %Equal.sym(Nt.Wd, v, Sv.word.of(u, j), ev) : {Nt.Test.run(Nt.Test.data{}, _, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>}
  Sv.test.data(u, j, tu, gu)

# the loop goes on with the rest t2, and gives c in b steps; or there is no step left
def round.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args.hp(t, h, vs, k)) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Here.hp(h)), v) == Some{Ss.Here.state(At(h, put.length(v, m, vs, h), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, put.length(v, m, vs, h), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields.hp(x, n, t, h, vs, k, m, e) == Runs(x, n, Fields.take(), Args.hp(t, h, vs, k), At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Te.go.snoc(vs, u), At(h, put.length(v, m, vs, h), e)))) -> Packed(x, h, k, c, 1n+b, n, Fields.hp(x, n, t, h, vs, k, m, e)):
  match n way:
    case 0n w0:
      Inl{(Equal.trans(Nt.Res, Fields(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Runs(x, 0n, Fields.take(), Args.hp(t, h, vs, k), At(h, m, e)), Nt.Res.more{}, w0, take.run(x, 0n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), v, At(h, put.length(v, m, vs, h), e), ld, num.fits(x, fine, h, live0, room, Fl.Val.length(vs), few), st)), {==})}
    case 1n+(+p) w1:
      +t4: Nt.Wd = Nt.Wd.adr{Here.hp(h)}
      +t3 = Fl.Val.is_data(u)
      +t1 = Fields(x, 1n+p, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))
      packed.step(x, h, k, c, b, p, t1, Fields(x, p, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Te.go.snoc(vs, u), At(h, put.length(v, m, vs, h), e)), (+l = Fl.Val.length(vs); +d = Fl.Val.is_data.go(vs, True{}); +c2 = At(h, put.length(v, m, vs, h), e); %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Je.len.snoc(vs, u)) : {t1 == Fields(x, p, t2, Here.hp(h), _, k, Te.go.snoc(vs, u), c2) : Nt.Res}; %Equal.sym(Bool, Te.go.snoc(vs, u), Bool.and(d, t3), Gl.snoc.data(vs, u, good)) : {t1 == Fields(x, p, t2, Here.hp(h), 1n+l, k, _, c2) : Nt.Res}; (%Equal.trans(Nt.Res, Runs(x, 1n+p, Fields.take(), Args.hp(t, h, vs, k), At(h, m, e)), Runs(x, 1n+p, Fields.jump(), [t, t4, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}, v], c2), Fields(x, p, t2, Here.hp(h), 1n+l, k, Bool.and(d, t3), c2), take.run(x, 1n+p, t, Here.hp(h), l, k, d, At(h, m, e), v, c2, ld, num.fits(x, fine, h, live0, room, l, few), st), (+ls = {[t, t4, Nt.Wd.num{l}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}; +f = {Nt.Wd.num{Flag(Bool.and(d, t3))} : Nt.Wd}; +dat = Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c2), Te.if.data(), ls), Nt.State.exp(Ss.Here.state(c2), Bool.pick(Nt.Exp, t3, Rt.L(4n), Rt.N(0n)), ls), Some{f}, Rk.exp.pick(c2, t3, Nt.Test.data{}, Rt.L(6n), Rt.L(4n), Rt.N(0n), ls, Rk.test.one(c2, Nt.Test.data{}, Rt.L(6n), ls, v, t3, Rk.exp.loc(c2, 6n, ls, v, {==}), ht)), flag.exp(t3, d, c2, t, t4, Nt.Wd.num{l}, Nt.Wd.lab{k}, Nt.Wd.num{0n}, v)); +sum = Rk.exp.op(c2, Nt.Op.add{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{l}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+l}}, Rk.exp.loc(c2, 2n, ls, Nt.Wd.num{l}, {==}), Ssim_en.exp.imm(c2, Nt.Wd.num{1n}, ls), O.add(l, 1n, Ft.fits.le(1n+l, 15, few))); +e6 = Rk.exps.con(c2, Rt.L(5n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Rk.exp.loc(c2, 5n, ls, Nt.Wd.num{0n}, {==}), Ssim_ca.exps.nil(c2, ls)); +e5 = Rk.exps.con(c2, Te.if.data(), [Rt.L(5n)], ls, f, [Nt.Wd.num{0n}], dat, e6); +e4 = Rk.exps.con(c2, Rt.L(3n), [Te.if.data(), Rt.L(5n)], ls, Nt.Wd.lab{k}, [f, Nt.Wd.num{0n}], Rk.exp.loc(c2, 3n, ls, Nt.Wd.lab{k}, {==}), e5); +e3 = Rk.exps.con(c2, Te.op.add(), [Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, Nt.Wd.num{1n+l}, [Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], sum, e4); +e2 = Rk.exps.con(c2, Rt.L(1n), [Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, t4, [Nt.Wd.num{1n+l}, Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], Rk.exp.loc(c2, 1n, ls, t4, {==}), e3); Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.fields()}, [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, Ss.Here.state(c2), Ss.Fix.fs(x), Args(t2, Here.hp(h), 1n+l, k, Bool.and(d, t3)), Rk.exps.con(c2, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(1n), Te.op.add(), Rt.L(3n), Te.if.data(), Rt.L(5n)], ls, t2, [t4, Nt.Wd.num{1n+l}, Nt.Wd.lab{k}, f, Nt.Wd.num{0n}], ld2, e2)))) : {t1 == _ : Nt.Res}; w1)), ih(p))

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
      Hp.mul.words(g)

def load.yes(+m: List<&2, Nt.Wd>, +pages: Nat, +b: Nat, +v: Nt.Wd, lt: Gc.Le(1n+b, Te2.mul.of2(pages)), g: {Nt.Mem.get(m, b) == v : Nt.Wd}) -> {Nt.Mem.load.if(Nt.Mem.has(b, pages), m, b) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(b, pages), True{}, M.lt.of(b, Te2.mul.of2(pages), lt)) : {Nt.Mem.load.if(_, m, b) == Some{v} : Maybe<&2, Nt.Wd>}
  %g : {Some{Nt.Mem.get(m, b)} == Some{_} : Maybe<&2, Nt.Wd>}
  {==}

def Wds.first(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match ws:
    case Con{w, _}:
      w
    case Nil{}:
      Nt.Wd.none{}

def Wds.second(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  match ws:
    case Con{_, Con{w, _}}:
      w
    case _:
      Nt.Wd.none{}

# the first pair of the chain t, and the rest wb after it
def Open(+h: Ss.Here, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Te.ptr.pair(d, j) : Nt.Wd},
    Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), LinksAt(h, v2, wb, m, lo, hi)))))))))

def links.open(h: Ss.Here, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat, ln: LinksAt(h, Te.tup.Q1(u, v2), t, m, lo, hi)) -> Open(h, u, v2, t, m, e, lo, hi):
  match h ln:
    case Ss.Here{_, _, _, _, _} Tuple{d, Tuple{j, Tuple{wa, Tuple{wb, Tuple{et, Tuple{w, Tuple{range, Tuple{ha, more}}}}}}}}:
      (d, (j, (wa, (wb, (et, (w, (range, (ha, more))))))))

def few.of(+l: Nat, +p: Nat, +sum: {Nat.add(l, 1n+p) == 15n : Nat}) -> Gc.Le(1n+l, 15n):
  L.le([l, p], [L.F{L.p.P(), L.C{15n}}], L.P{L.C{1n}, L.V{0n}}, L.C{15n}, (L.eq.le(Nat.add(l, 1n+p), 15n, sum), {==}))

def all.of(+l: Nat, +p: Nat, +sum: {Nat.add(l, p) == 15n : Nat}) -> Gc.Le(l, 15n):
  L.le([l, p], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{15n}}], L.V{0n}, L.C{15n}, (L.eq.le(Nat.add(l, p), 15n, sum), {==}))

def full.of(+l: Nat, +sum: {Nat.add(l, 0n) == 15n : Nat}) -> K.Yes(Nat.is_eq(l, 15n)):
  %Equal.sym(Nat, l, 15n, (%K.add.zero(l) : {_ == 15n : Nat}; sum)) : K.Yes(Nat.is_eq(_, 15n))
  {==}

# with the field u at its place there is one place less
def sum.next(+vs: Fl.Val, +u: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +p: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p) == 15n : Nat}) -> {Nat.add(Fl.Val.length(Fl.Val.snoc(vs, u)), p) == 15n : Nat}:
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+Fl.Val.length(vs), Je.len.snoc(vs, u)) : {Nat.add(_, p) == 15n : Nat}
  %K.add.succ(Fl.Val.length(vs), p) : {_ == 15n : Nat}
  sum

def total.next(ok: Bool, +vs: Fl.Val, +u: Fl.Val, +rest: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> {Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, rest)) == Total(vs, Fl.Fields.ctor(ok, Fl.Val.con{u, rest})) : Maybe<&2, Fl.Val>}:
  match ok:
    case True{}:
      %Je.app.snoc(vs, u, rest) : {Some{Fl.Val.append(Fl.Val.snoc(vs, u), rest)} == Some{_} : Maybe<&2, Fl.Val>}
      {==}
    case False{}:
      {==}

def total.last(+vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> {Total(vs, Some{Fl.Val.nil{}}) == Some{vs} : Maybe<&2, Fl.Val>}:
  %Gl.append.nil(vs, Gl.held.of(vs, good)) : {Some{Fl.Val.append(vs, Fl.Val.nil{})} == Some{_} : Maybe<&2, Fl.Val>}
  {==}

# the fields end, and the word of the constructor is made
def end.run(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(x, h, k, Total(vs, Some{Fl.Val.nil{}}), b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Total(vs, Some{Fl.Val.nil{}}), Some{vs}, total.last(vs, good)) : Packed(x, h, k, _, b, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  Inr{(h, (over.refl(x, h, live0, room), (m, (e, (fields.last(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), some, {\{Ss.Fix: +y => +q => +max => st => ps => \{Tuple: layout => _ => \{Ss.Here: m0 => +r => +g => +new => +old => live02 => room2 => (+live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live02); +end = Gc.Regs.end(r); +top = K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))); Ft.eight(Gc.Regs.hp(r), end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)), K.le.trans(1n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, place.le(0n, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), {==}, room.of(r, room2)), top))); \{}}; \{}}; \{}} : @x2: Ss.Fix -> @+fine2: Ss.Fix.fine(x2) -> @h2: Ss.Here -> @+live02: Ss.Here.live(x2, h2) -> @+room2: Ss.Here.room(h2, 16n) -> K.Yes(Nt.Nat.fits8(Here.hp(h2)))}(x, fine, h, live0, room), h1), (fl, (good, some)))))))}

# r gives the label, with no fields: they are those of no constructor
def odd.packed(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, e))} : Nt.Res}) -> Packed(x, h, k, None{}, b, n, r):
  Inr{(h, (over.refl(x, h, live0, room), (m, (e, (eq, {\{Ss.Here: _ => _ => _ => _ => _ => \{Tuple: a => \{Tuple: b2 => _ => (a, (b2, Unit{})); \{}}; \{}}; \{}} : @h2: Ss.Here -> @f2: Filled(x, h2, m, e, vs) -> Filled(x, h2, m, e, Fl.Val.nil{})}(h, fl))))))}

# LAW: the fields of the pairs go to their places, when there are places for them
def made.run(rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: K.Yes(Re.is_good.fields(rest)), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(16n, Here.hp(h)), lo), +up: Gc.Le(hi, End(h)), +t: Nt.Wd, +ln: LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed.Total(x, h, k, vs, rest, p, n, t, m, e):
  match rest p:
    case Fl.Val.nil{} +p0:
      +et = {\{Ss.Here: _ => _ => _ => _ => _ => ln2 => ln2; \{}} : @h5: Ss.Here -> @ln2: LinksAt(h5, Fl.Val.chain(Fl.Val.nil{}), t, m, lo, hi) -> {t == Nt.Wd.lab{Unit.name()} : Nt.Wd}}(h, ln)
      %Equal.sym(Bool, Nat.is_le(0n, p0), True{}, K.le.of_zero(p0)) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, rest)), p0, n, Fields.hp(x, n, t, h, vs, k, m, e))
      end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, all.of(Fl.Val.length(vs), p0, sum), p0, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))
    case Fl.Val.con{+u, +r2} 0n:
      +t1 = Fl.Val.is_data.go(vs, True{})
      {\{Tuple: d2 => \{Tuple: j2 => \{Tuple: wa2 => \{Tuple: wb2 => \{Tuple: et3 => _ => (%Equal.sym(Nt.Wd, t, Te.ptr.pair(d2, j2), et3) : Packed(x, h, k, None{}, 0n, n, Fields(x, n, _, Here.hp(h), Fl.Val.length(vs), k, t1, At(h, m, e))); odd.packed(n, x, fine, h, live0, room, k, m, e, vs, good, fl, 0n, Fields(x, n, Te.ptr.pair(d2, j2), Here.hp(h), Fl.Val.length(vs), k, t1, At(h, m, e)), fields.full(x, n, Te.ptr.pair(d2, j2), Here.hp(h), Fl.Val.length(vs), k, t1, At(h, m, e), {==}, full.of(Fl.Val.length(vs), sum)))); \{}}; \{}}; \{}}; \{}}; \{}} : @+o3: Open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi) -> Packed(x, h, k, None{}, 0n, n, Fields.hp(x, n, t, h, vs, k, m, e))}(links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln))
    case Fl.Val.con{+u, +r2} 1n+(+p2):
      +t8 = Fl.Val.is_data.go(vs, True{})
      +t7 = Fl.Val.chain(r2)
      +t4 = few.of(Fl.Val.length(vs), p2, sum)
      +ok = Nat.is_le(Fl.Val.length(r2), p2)
      -t2 = Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2))
      %total.next(ok, vs, u, r2, good) : Packed(x, h, k, _, 1n+p2, n, Fields.hp(x, n, t, h, vs, k, m, e))
      +one = K.and.i(Fl.Val.is_term(u) && Re.is_good.value(u), True{}, K.and.i(Fl.Val.is_term(u), Re.is_good.value(u), Gl.field.term(u, r2, gr), Gl.field.good(u, r2, gr)), {==})
      {\{Tuple: +d => \{Tuple: +j => (+t6 = Te.ptr.pair(d, j); \{Tuple: +wa => (+t5 = put.length(wa, m, vs, h); \{Tuple: +wb => \{Tuple: et2 => \{Tuple: +w => \{Tuple: +range => \{Tuple: ha => more => (%Equal.sym(Nt.Wd, t, t6, et2) : Packed(x, h, k, t2, 1n+p2, n, Fields(x, n, _, Here.hp(h), Fl.Val.length(vs), k, t8, At(h, m, e))); {\{Tuple: st => \{Tuple: fl22 => same => (+t3 = {t6 : Nt.Wd}; +a = Nat.add(Fl.Val.length(vs), Here.hp(h)); +free = L.le([Fl.Val.length(vs), Here.hp(h), lo], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}], L.p.C(), L.V{2n}, (t4, (low, {==}))); +top = K.le.trans(2n+j, hi, End(h), K.p2.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up); +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, t5, j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, K.p2.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), K.p2.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w); +more2 = {\{Ss.Here: _ => _ => _ => new => old => same2 => ln22 => Rl.links.put(t7, wb, m, new, old, lo, hi, hi, [wa], a, Inr{free}, K.le.refl(hi), same2, ln22); \{}} : @h4: Ss.Here -> @+same2: Same(h4, m, Nt.Mem.put([wa], m, a)) -> @ln22: LinksAt(h4, t7, wb, m, lo, hi) -> LinksAt(h4, t7, wb, Nt.Mem.put([wa], m, a), lo, hi)}(h, same, more); round.go(n, x, fine, h, live0, room, k, m, e, vs, good, t4, u, t3, wa, {\{Ss.Here: _ => _ => +g => _ => _ => up2 => load.yes(m, Hp.Eng.pages(g), j, wa, K.le.trans(1n+j, 2n+j, Hp.mul.words(g), K.succ.refl(j), up2), (%w : {Wds.first(Hp.Mem.words(2n, m, j)) == Wds.first(_) : Nt.Wd}; {==})); \{}} : @h2: Ss.Here -> @+up2: Gc.Le(2n+j, End(h2)) -> {Nt.State.exp(Ss.Here.state(At(h2, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Con{t6, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}]}) == Some{wa} : Maybe<&2, Nt.Wd>}}(h, top), st, wb, data.word(u, wa, Gl.field.term(u, r2, gr), Gl.field.good(u, r2, gr), Sv.tree.word(Re.Tree.of(u), At(h, m, e), wa, Sp.tree.value(u), ha)), {\{Ss.Here: _ => _ => g2 => _ => _ => up3 => load.yes(t5, Hp.Eng.pages(g2), 1n+j, wb, up3, (%w2 : {Wds.second(Hp.Mem.words(2n, t5, j)) == Wds.second(_) : Nt.Wd}; {==})); \{}} : @h3: Ss.Here -> @+up3: Gc.Le(2n+j, End(h3)) -> {Nt.State.exp(Ss.Here.state(At(h3, t5, e)), Nt.Exp.load{Rt.L(0n), 1n}, Con{t6, [Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}, wa]}) == Some{wb} : Maybe<&2, Nt.Wd>}}(h, top), p2, t2, fields.one(x, n, t3, Here.hp(h), Fl.Val.length(vs), k, t8, At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, t4), {==}), p22 => made.run(r2, p2, p22, x, fine, h, live0, room, k, t5, e, Fl.Val.snoc(vs, u), Gl.snoc.good(vs, u, good, one), fl22, sum.next(vs, u, good, p2, sum), Gl.field.rest(u, r2, gr), lo, hi, low, up, wb, more2))); \{}}; \{}} : @+fi2: Fill(x, h, m, e, vs, u, wa) -> Packed(x, h, k, t2, 1n+p2, n, Fields(x, n, t6, Here.hp(h), Fl.Val.length(vs), k, t8, At(h, m, e)))}(fill(x, fine, h, live0, room, m, e, vs, good, t4, u, wa, ha, fl))); \{}}; \{}}; \{}}; \{}}; \{}}); \{}}); \{}}; \{}} : @+o2: Open(h, u, t7, t, m, e, lo, hi) -> Packed(x, h, k, t2, 1n+p2, n, Fields.hp(x, n, t, h, vs, k, m, e))}(links.open(h, u, t7, t, m, e, lo, hi, ln))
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

def words.less(l: Nat, b: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, le: Gc.Le(l, b), +e: {Hp.Mem.words(b, n, a) == Hp.Mem.words(b, m, a) : List<&2, Nt.Wd>}) -> {Hp.Mem.words(l, n, a) == Hp.Mem.words(l, m, a) : List<&2, Nt.Wd>}:
  match l b:
    case 0n _:
      {==}
    case 1n+(+l1) 0n:
      K.ff({Hp.Mem.words(1n+l1, n, a) == Hp.Mem.words(1n+l1, m, a) : List<&2, Nt.Wd>}, le)
    case 1n+(+l1) 1n+(+b1):
      +rest = words.less(l1, b1, m, n, 1n+a, le, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => {\{Con: _ => r => r; \{Nil: Nil{}; \{}}} : @ws2: List<&2, Nt.Wd> -> List<&2, Nt.Wd>}(ws), Hp.Mem.words(1n+b1, n, a), Hp.Mem.words(1n+b1, m, a), e))
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), (%e : {Wds.first(Hp.Mem.words(1n+b1, n, a)) == Wds.first(_) : Nt.Wd}; {==})) : {Con{_, Hp.Mem.words(l1, n, 1n+a)} == Hp.Mem.words(1n+l1, m, a) : List<&2, Nt.Wd>}
      %rest : {Con{Nt.Mem.get(m, a), Hp.Mem.words(l1, n, 1n+a)} == Con{Nt.Mem.get(m, a), _} : List<&2, Nt.Wd>}
      {==}

# the steps that p fields more can take, with one call of Rt.split
def Bound(+x: Ss.Fix, +p: Nat) -> Nat:
  Nat.add(17n, Nat.add(p, Ss.Far(x)))

def add.keeps(small: Bool, +p: Gc.Spot, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) -> Ah.Keeps(m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old)):
  match small:
    case True{}:
      ((Hk.same.refl(new, m), (Hk.same.refl(old, m), (([p], {==}), (Hk.more.refl(old), {==})))), Ah.grows.refl(m))
    case False{}:
      ((Hk.same.refl(new, m), (Hk.same.refl(old, m), (Hk.more.refl(new), (([p], {==}), {==})))), Ah.grows.refl(m))

def Here.top(h: Ss.Here) -> Nat:
  Nat.add(16n, Here.hp(h))

def Fields.word(x: Ss.Fix, n: Nat, v: Fl.Val, a: Sv.Ad, +h: Ss.Here, +vs: Fl.Val, k: List<&2, Word(8n)>, m: List<&2, Nt.Wd>) -> Nt.Res:
  Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))


# r gives the pairs of the constructor k2 of vs2, past the 16 words; the fields vs stay there
def Gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(LinksAt(h, Te.tup.lab(k2, vs2), t, m2, Here.top(h), e2), Gc.Le(e2, End(h)))))))))

def top.le(+hp: Nat, +lim: Nat, +s: Nat, +room: Gc.Le(Nat.add(16n, hp), lim)) -> Gc.Le(Nat.add(16n, hp), Nat.add(s, lim)):
  L.le([hp, lim, s], [L.F{L.P{L.C{16n}, L.V{0n}}, L.V{1n}}], L.P{L.C{16n}, L.V{0n}}, L.P{L.V{2n}, L.V{1n}}, (room, {==}))

def spare.of(+y: Rt.Layout, layout: Gc.Layout.fine(y)) -> Gc.Le(32n, Rt.Layout.spare(y)):
  (_, (h, _)) = layout
  h

def State.mem(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{m, _, _, _, _}:
      m

# where the next free address is after Rt.split
def hp.last(+r: Gc.Regs, +a: Nat, +b: Nat, +rc: Gc.Regs, er: {rc == Hp.Regs.at(Hp.Regs.at(r, a), b) : Gc.Regs}) -> {rc == Hp.Regs.at(r, Gc.Regs.hp(rc)) : Gc.Regs}:
  -t1 = Hp.Regs.at(Hp.Regs.at(r, a), b)
  %Equal.sym(Gc.Regs, rc, t1, er) : {_ == Hp.Regs.at(r, Gc.Regs.hp(_)) : Gc.Regs}
  %Equal.sym(Nat, Gc.Regs.hp(t1), b, Rk.at.hp(Hp.Regs.at(r, a), b)) : {t1 == Hp.Regs.at(r, _) : Gc.Regs}
  Rk.at.twice(r, a, b)

# what a chain of pairs past the place leaves
def Linked.gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +c: Ss.Here, +t: Nt.Wd) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({Ss.Here.state(c) == Ss.Here.state(At(h, m2, e2)) : Nt.State},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(LinksAt(h, Rs.Paired(k2, vs2), t, m2, Here.top(h), e2), Gc.Le(e2, End(h)))))))

def gone.linked(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Here.top(h), vs), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +need: Nat, c: Ss.Here, +t: Nt.Wd,
  ln: Rl.Linked(x, need, At(h, m, Here.top(h)), c, Rs.Paired(k2, vs2), t)) -> Linked.gone(x, h, vs, k2, vs2, c, t):
  match x fine h fl c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, +bl}}}}, Tuple{Tuple{+low, _}, Tuple{Tuple{+wr, _}, links}}}}:
      +l1 = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +top = Nat.add(16n, Gc.Regs.hp(r))
      +t1 = Rk.at.hp(r, top)
      +xs = Re.Val.tree(vs, True{})
      +e4 = hp.last(r, top, b, rc, er)
      +low2 = {(%t1 : Gc.Le(_, hc); low) : Gc.Le(top, hc)}
      +eb = {Equal.trans(Nat, hc, Gc.Regs.hp(Hp.Regs.at(Hp.Regs.at(r, top), b)), b, (%er : {Gc.Regs.hp(rc) == Gc.Regs.hp(_) : Nat}; {==}), Rk.at.hp(Hp.Regs.at(r, top), b)) : {hc == b : Nat}}
      +nd2 = {(%Equal.sym(Nat, hc, b, eb) : Gc.Le(_, Nat.add(32n, top)); %t1 : Gc.Le(b, Nat.add(32n, _)); bl) : Gc.Le(hc, Nat.add(32n, top))}
      +wr2 = {(%t1 : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, top, hc)}
      +most = {L.le([hc, hp, Hp.Regs.lim(r), Rt.Layout.spare(y)], [L.F{L.V{0n}, L.P{L.C{32n}, L.P{L.C{16n}, L.V{1n}}}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}, L.F{L.C{32n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{2n}}, (nd2, (room.of(r, room), (spare.of(y, layout), {==})))) : Gc.Le(hc, Hp.Regs.most(y, r))}
      +live3 = Hp.up(y, layout, q, max, r, g, new, old, l1, hc, K.le.trans(hp, top, hc, L.le.up(16n, hp), low2), most)
      +kn = Rl.keeps.narrow(m, new, old, mc, nc, oc, ka)
      +same = Rl.wrote.words(m, mc, top, hc, wr2, hp, Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Gl.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), top); L.le.right(Fl.Val.length(vs), 16n, hp, K.le.succ(Fl.Val.length(vs), 15n, few)))})
      +end = K.p2.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, l1)))
      (mc, (hc, ((%e4 : {Hp.State.of(mc, rc, gc) == Hp.State.of(mc, _, g) : Nt.State}; %eg : {Hp.State.of(mc, rc, gc) == Hp.State.of(mc, rc, _) : Nt.State}; {==}),
        ((Sh.live.in(y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, Sh.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (Ah.keeps.trans(m0, new, old, m, new, old, mc, new, old, keeps0, kn), Ah.keep.list(xs, m, new, old, mc, new, old, kn, hp, same, hl))),
          ((%t1 : Rl.Links(Rs.Paired(k2, vs2), t, mc, new, old, _, hc); links), (%Gr.live.pages(y, q, max, r, g, new, old, l1) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Gc.Regs.end(r), most, end)))))))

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

def pair.step(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: K.Yes(Fl.Val.is_term(u)), +gu: K.Yes(Re.is_good.value(u)), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.take(), Args.hp(t, h, vs, k), At(h, m, Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Te.go.snoc(vs, u), At(h, m2, Here.top(h))))) ->
  Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  +t6: Nt.Wd = Nt.Wd.adr{Here.hp(h)}
  +t5: Nt.Wd = Nt.Wd.num{Fl.Val.length(vs)}
  +t4 = At(h, m, Here.top(h))
  -t1 = Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), t4))
  +ls = {Con{t, [t6, t5, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}]} : List<&2, Nt.Wd>}
  {\{Tuple: +v => (+t3 = put.length(v, m, vs, h); +t7 = At(h, t3, Here.top(h)); \{Tuple: ld => +hv => {\{Tuple: st => \{Tuple: fl2 => same => (+ls2 = {Con{t, [t6, t5, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}, v]} : List<&2, Nt.Wd>}; +c2 = t7; {\{Tuple: +t22 => \{Tuple: ld2 => h2 => round.go(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, few, u, t, v, ld, st, t22, data.word(u, v, tu, gu, Sv.tree.word(Re.Tree.of(u), t4, v, Sp.tree.value(u), hv)), ld2, bd, c, way, q2 => ih(q2, t3, t22, h2, fl2)); \{}}; \{}} : @o2: Hp.Ex(Nt.Wd, y2 => Gc.And({Nt.State.exp(Ss.Here.state(t7), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [t6, t5, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}, v]}) == Some{y2} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(t7, Re.Tree.of(b), y2))) -> t1}(Sh.load(x, fine, c2, filled.live(x, h, t3, Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.trees.of(u, b), t, holds.same(h, m, t3, Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls2, Rk.exp.loc(c2, 0n, ls2, t, {==})))); \{}}; \{}} : @+fi2: Fill(x, h, m, Here.top(h), vs, u, v) -> t1}(fill(x, fine, h, live0, room, m, Here.top(h), vs, good, few, u, v, hv, fl)); \{}}); \{}} : @o3: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(t4), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [t6, t5, Nt.Wd.lab{k}, num.Flag(vs), Nt.Wd.num{0n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(t4, Re.Tree.of(u), y))) -> t1}(Sh.load(x, fine, t4, filled.live(x, h, m, Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.trees.of(u, b), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, Rk.exp.loc(t4, 0n, ls, t, {==})))

# A constructor
# -------------

def back.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +t2: Nt.Wd) -> {Runs(x, 1n+n, Fields.back(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(d)}, Nt.Wd.num{0n}, t2], c) == Fields(x, n, t2, a, i, k, d, c) : Nt.Res}:
  +t1: Nt.Wd = Nt.Wd.num{Flag(d)}
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, t1, Nt.Wd.num{0n}, t2] : List<&2, Nt.Wd>}
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, Con{Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, i, k, d), Rk.exps.con(c, Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}, ls, t2, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{0n}, Nil{}}}}}}, Rk.exp.loc(c, 6n, ls, t2, {==}), Rk.exps.con(c, Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}, ls, Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{0n}, Nil{}}}}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exps.con(c, Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}, ls, Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{0n}, Nil{}}}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exps.con(c, Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}, ls, Nt.Wd.lab{k}, Con{t1, Con{Nt.Wd.num{0n}, Nil{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exps.con(c, Rt.L(4n), Con{Rt.L(5n), Nil{}}, ls, t1, Con{Nt.Wd.num{0n}, Nil{}}, Rk.exp.loc(c, 4n, ls, t1, {==}), Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{0n}, {==}), Ssim_ca.exps.nil(c, ls))))))))

# the rest of the code after a call that gives r
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Nt.Ins.run(n, Fields.back(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def call.run(+q: Nat, +x: Ss.Fix, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +r: Nt.Res, e: {Rs.Split(x, q, t, c) == r : Nt.Res}) -> {Runs(x, 1n+q, Fields.call(), Args(t, a, i, k, d), c) == After(x, 1n+q, Args(t, a, i, k, d), r) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.call(q, Sl.Rt.split(), [Rt.L(0n)], Fields.back(), ls, Ss.Here.state(c), Ss.Fix.fs(x), [t], r, Rk.exps.con(c, Rt.L(0n), Nil{}, ls, t, Nil{}, Rk.exp.loc(c, 0n, ls, t, {==}), Ssim_ca.exps.nil(c, ls)), e)

# the sums for the steps
def steps.more(+x: Ss.Fix, +q: Nat, +p: Nat, lt: Gc.Lt(q, Rs.Split.steps(x))) -> Gc.Lt(1n+q, Bound(x, p)):
  K.lt.le.lt(1n+q, 1n+Rs.Split.steps(x), Bound(x, p), lt, K.le.mono(17n, Ss.Far(x), Nat.add(p, Ss.Far(x)), L.le.up(p, Ss.Far(x))))

def steps.le(+x: Ss.Fix, +p: Nat) -> Gc.Le(2n+p, Bound(x, 1n+p)):
  K.le.mono(2n, p, Nat.add(16n, Nat.add(p, Ss.Far(x))), K.le.trans(p, Nat.add(p, Ss.Far(x)), Nat.add(16n, Nat.add(p, Ss.Far(x))), K.le.add(p, Ss.Far(x)), L.le.up(16n, Nat.add(p, Ss.Far(x)))))

# a value that is no pair has no quantity
def quan.no(+v: Fl.Val, +q: Bk.Quan, +a: Sv.Ad, term: K.Yes(Fl.Val.is_term(v)), other: K.No(Ss.Is.pair(v))) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      K.ft({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, other)
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.tree.is_data(n, k, v, vs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, +n1 => Sv.either(w => {Nt.Test.run(Nt.Test.pair{q}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, n1), a, Sv.ptr.ctor(k, n1, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.tree.fun(n2, f, vs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.tree.exp(n3, f, vs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.pair{q}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, term)

def Is.some(c: Maybe<&2, Fl.View>) -> Bool:
  match c:
    case Some{_}:
      True{}
    case None{}:
      False{}

# a constructor has a view, and no other term has one
def ctor.view(v: Fl.Val, term: K.Yes(Fl.Val.is_term(v))) -> {Sv.Is.ctor(v) == Is.some(Fl.Val.view(v)) : Bool}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Sv.Is.ctor(v) == Is.some(Fl.Val.view(v)) : Bool}, term)
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      K.ff({Sv.Is.ctor(v) == Is.some(Fl.Val.view(v)) : Bool}, term)
    case Fl.Val.con{_, _}:
      K.ff({Sv.Is.ctor(v) == Is.some(Fl.Val.view(v)) : Bool}, term)

# the fields of a value that is no pair and no label are those of its constructor
def fields.view(p: Nat, v: Fl.Val, label: K.No(Sv.Is.label(v)), other: K.No(Ss.Is.pair(v))) -> {Fl.Val.fields(p, v) == Fl.Fields.view(Fl.Val.view(v), p) : Maybe<&2, Fl.Val>}:
  match p v:
    case 0n Fl.Val.lab{_}:
      K.ft({Fl.Val.fields(0n, v) == Fl.Fields.view(Fl.Val.view(v), 0n) : Maybe<&2, Fl.Val>}, label)
    case _ Fl.Val.rfl{}:
      {==}
    case _ Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{_, _, _}:
      K.ft({Fl.Val.fields(0n, v) == Fl.Fields.view(Fl.Val.view(v), 0n) : Maybe<&2, Fl.Val>}, other)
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
      K.ft({Fl.Val.fields(1n+p1, v) == Fl.Fields.view(Fl.Val.view(v), 1n+p1) : Maybe<&2, Fl.Val>}, label)
    case 1n+(+p1) Fl.Val.tup{_, _, _}:
      K.ft({Fl.Val.fields(1n+p1, v) == Fl.Fields.view(Fl.Val.view(v), 1n+p1) : Maybe<&2, Fl.Val>}, other)
def lt.is(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Nat.is_le(1n+a, b) : Bool}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+(+b1):
      Equal.sym(Bool, Nat.is_le(0n, b1), True{}, K.le.of_zero(b1))
    case 1n+(+a1) 1n+(+b1):
      lt.is(a1, b1)

def says.some(+x: Ss.Fix, +h: Ss.Here, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +w: Nt.Wd, +n: Nat, +r: Nt.Res, +c: Maybe<&2, Fl.View>, ev: {c == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: K.No(Rs.Is.one(w)), s: Rs.Says(x, h, c, w, n, r)) -> Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r):
  -t1 = Rs.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r)
  {\{Inl: c2 => c2; \{Inr: \{Tuple: yes => _ => K.ff(t1, (%no : {_ == True{} : Bool}; yes)); \{}}; \{}}} : @s2: Rs.Halved(x, h, k2, vs2, w, n, r) -> t1}((%ev : Rs.Says(x, h, _, w, n, r); s))

def split.fits(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>) -> Rl.Split.fits(x, At(h, m, Here.top(h))):
  match x fine h:
    case Ss.Fix{+y, _, _, _, _} Tuple{+layout, _} Ss.Here{_, +r, _, _, _}:
      match r:
        case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
          L.le([hp, lim, Rt.Layout.spare(y)], [L.F{L.P{L.C{16n}, L.V{0n}}, L.V{1n}}, L.F{L.C{32n}, L.V{2n}}], L.P{L.C{32n}, L.P{L.C{16n}, L.V{0n}}}, L.P{L.V{2n}, L.V{1n}}, (room, (spare.of(y, layout), {==})))

# A flat array of one element
# ---------------------------

# h is a heap with 8 words more below its next free address, which no cell has
def Base(+x: Ss.Fix, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Hp.Ex(Nat, j => Gc.And({Gc.Regs.hp(r) == 8n+j : Nat}, Gc.And(Ss.Here.live(x, Ss.Here{m, Hp.Regs.at(r, j), g, new, old}), Ss.Here.room(Ss.Here{m, Hp.Regs.at(r, j), g, new, old}, 24n))))

# the same in the memory m
def Low(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nat, j => Gc.And({Here.hp(h) == 8n+j : Nat}, Gc.And(Ss.Here.live(x, At(h, m, j)), Ss.Here.room(At(h, m, j), 24n))))

def low.of(x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +vs: Fl.Val, fl: Filled(x, h, m, Here.top(h), vs), base: Base(x, h)) -> Low(x, h, m):
  match x h fl base:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old} Tuple{l1, _} Tuple{+j, Tuple{e, Tuple{l0, rm}}}:
      (j, (e, (Sh.live.in(y, q, max, st, ps, m, Hp.Regs.at(r, j), g, new, old, Sh.live.out(y, q, max, st, ps, m0, Hp.Regs.at(r, j), g, new, old, l0), Sh.live.flats(y, q, max, st, ps, m, Hp.at.hp(r), g, new, old, l1)), rm)))

# an address up to the end of the place is a number that fits
def top.fits(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +a: Nat, +le: Gc.Le(a, Here.top(h))) -> K.Yes(Nt.Nat.fits(a)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Gc.Regs.end(r)
      +top = K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))
      Ft.below(a, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), Gr.live.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(a, Hp.Regs.most(y, r), end, K.le.trans(a, Nat.add(16n, Gc.Regs.hp(r)), Hp.Regs.most(y, r), le, top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), room.of(r, room))), top))

# the heap i, with new cells before the place, where the fields vs are, and a word v of the tree z
def Lifted(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +z: Gc.Tree, +v: Nt.Wd, +s: Nt.State, +i: Ss.Here) -> Data:
  Gc.And(Over(x, h, i), Hp.Ex(List<&2, Nt.Wd>, n => Gc.And(Filled(x, i, n, Here.top(i), vs), Gc.And({Nt.State.set(s, Nt.Reg.hp(), Nt.Wd.adr{Here.top(h)}) == Ss.Here.state(At(i, n, Here.top(i))) : Nt.State}, Ss.Here.holds(At(i, n, Here.top(i)), z, v)))))

def lift(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Here.top(h), vs), +j: Nat, +ej: {Here.hp(h) == 8n+j : Nat}, k: Ss.Here, +live: Ss.Here.live(x, k), +after: Ss.Here.after(8n, At(h, m, j), k), +z: Gc.Tree, +v: Nt.Wd, +hv: Ss.Here.holds(k, z, v),
  +stays: Nd.Stays(At(h, m, j), Ss.ret.state(v, k))) -> Hp.Ex(Ss.Here, i => Lifted(x, h, vs, z, v, Ss.Here.state(k), i)):
  match x fine h fl k after:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{+keeps, Tuple{+asked, Tuple{+b, Tuple{+es, +le}}}}:
      +t2 = Sh.live.flats(y, q, max, st, ps, n, s, i, new2, old2, live)
      {\{Gc.Regs: +hp => +lim => from => to => topp => full => end => next => +room2 => hl2 => +ej2 => +es2 => (+r1 = {Gc.Regs{hp, lim, from, to, topp, full, end, next} : Gc.Regs}; -t1 = Hp.Regs.at(r1, Nat.add(16n, hp)); +low = {(%Equal.sym(Nat, hp, 8n+j, ej2) : Gc.Le(b, _); (%Rk.at.hp(r, j) : Gc.Le(b, Nat.add(8n, _)); le)) : Gc.Le(b, hp)}; +l1 = {(%es2 : Hp.Live(y, q, max, _, i, new2, old2); Sh.live.out(y, q, max, st, ps, n, s, i, new2, old2, live)) : Hp.Live(y, q, max, Hp.Regs.at(r1, b), i, new2, old2)}; +most = {top.le(hp, lim, Rt.Layout.spare(y), room2) : Gc.Le(Nat.add(16n, hp), Hp.Regs.most(y, r1))}; +l2 = {Hp.up(y, layout, q, max, Hp.Regs.at(r1, b), i, new2, old2, l1, hp, low, K.le.trans(hp, Nat.add(16n, hp), Hp.Regs.most(y, r1), L.le.up(16n, hp), most)) : Hp.Live(y, q, max, r1, i, new2, old2)}; +l3 = {Hp.up(y, layout, q, max, r1, i, new2, old2, l2, Nat.add(16n, hp), L.le.up(16n, hp), most) : Hp.Live(y, q, max, t1, i, new2, old2)}; +xs = Re.Val.tree(vs, True{}); +w16 = {(%Equal.sym(Nat, hp, 8n+j, ej2) : {Hp.Mem.words(16n, n, _) == Hp.Mem.words(16n, m, _) : List<&2, Nt.Wd>}; (%{\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => \{Hp.Eng: _ => _ => _ => {==}; \{}}; \{}} : @r2: Gc.Regs -> @g2: Hp.Eng -> {State.mem(Hp.State.of(n, r2, g2)) == n : List<&2, Nt.Wd>}}(s, i) : {Hp.Mem.words(16n, _, 8n+j) == Hp.Mem.words(16n, m, 8n+j) : List<&2, Nt.Wd>}; %Rk.at.hp(r, j) : {Hp.Mem.words(16n, State.mem(Hp.State.of(n, s, i)), Nat.add(8n, _)) == Hp.Mem.words(16n, m, Nat.add(8n, _)) : List<&2, Nt.Wd>}; stays)) : {Hp.Mem.words(16n, n, hp) == Hp.Mem.words(16n, m, hp) : List<&2, Nt.Wd>}}; +same = {(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Gl.tree.count(vs, good)) : {Hp.Mem.words(_, n, hp) == Hp.Mem.words(_, m, hp) : List<&2, Nt.Wd>}; words.less(Fl.Val.length(vs), 16n, m, n, hp, K.le.succ(Fl.Val.length(vs), 15n, few), w16)) : {Hp.words.count(xs, n, hp) == Hp.words.count(xs, m, hp) : List<&2, Nt.Wd>}}; (Ss.Here{n, r1, i, new2, old2}, ((Sh.live.in(y, q, max, st, ps, n, r1, i, new2, old2, l2, t2), (room2, ((Ah.keeps.trans(m0, new, old, m, new, old, n, new2, old2, keeps0, keeps), (asked, (hp, ({==}, K.le.refl(hp))))), {==}))), (n, ((Sh.live.in(y, q, max, st, ps, n, t1, i, new2, old2, l3, t2), (Ah.keeps.refl(n, new2, old2), Ah.keep.list(xs, m, new, old, n, new2, old2, keeps, hp, same, hl2))), ((%Equal.sym(Gc.Regs, s, Hp.Regs.at(r1, b), es2) : {Nt.State.set(Hp.State.of(n, _, i), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(16n, hp)}) == Hp.State.of(n, t1, i) : Nt.State}; {==}), hv)))))); \{}} : @r3: Gc.Regs -> @+room2: Gc.Regs.room(r3, 16n) -> @+hl2: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r3)) -> @+ej2: {Gc.Regs.hp(r3) == 8n+j : Nat} -> @+es2: {s == Hp.Regs.at(r3, b) : Gc.Regs} -> Hp.Ex(Ss.Here, k3 => Lifted(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r3, g, new, old}, vs, z, v, Hp.State.of(n, s, i), k3))}(r, room, hl, ej, (%Rk.at.twice(r, j, b) : {s == _ : Gc.Regs}; es))

# the rest of the code after Rt.leaf, which gives r
def Leaf.after(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Nt.Ins.run(n, Fields.back.leaf(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def mem.at(h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat) -> {m == Sf.Here.mem(At(h, m, e)) : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def lab.no(v: Fl.Val, -j: List<&2, Word(8n)>, label: K.No(Sv.Is.label(v))) -> K.No(Sv.Is.lab(v, j)):
  match v:
    case Fl.Val.lab{_}:
      K.ft(K.No(Sv.Is.lab(v, j)), label)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# the word w goes to Rt.split, or it is a flat array of one element
def Way(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Data:
  -t1 = Args(w, a, i, k, d)
  Gc.Alt(Gc.And(K.No(Rs.Is.one(w)), {Runs(x, n, Fields.open(), t1, c) == Runs(x, n, Fields.call(), t1, c) : Nt.Res}),
    Gc.And(K.Yes(Rs.Is.one(w)), {Runs(x, n, Fields.open(), t1, c) == Runs(x, n, Fields.leaf(), t1, c) : Nt.Res}))

def exact.if(+x: Ss.Fix, +n: Nat, +b: Bool, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, known: Sk.Is.known(w), ex: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Runs(x, n, Fields.open(), Args(w, a, i, k, d), c) == Runs(x, n, Sr.Pick(b, Fields.free(), Fields.call()), Args(w, a, i, k, d), c) : Nt.Res}:
  +ls = Args(w, a, i, k, d)
  Sr.run.if(n, b, Te.exact.leaf(), Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Fields.free(), Fields.call(), ls, Ss.Here.state(c), Ss.Fix.fs(x),
    Rk.test.one(c, Te.exact.leaf(), Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), b, Sk.seen.exp(Sl.Tree.leaf{}, c, Rt.L(0n), ls, w, Rk.exp.loc(c, 0n, ls, w, {==}), known), ex))

def free.if(+x: Ss.Fix, +n: Nat, +b: Bool, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, ar: {Te.run.arr(w) == Some{b} : Maybe<&2, Bool>}) ->
  {Runs(x, n, Fields.free(), Args(w, a, i, k, d), c) == Runs(x, n, Sr.Pick(b, Fields.leaf(), Fields.call()), Args(w, a, i, k, d), c) : Nt.Res}:
  +ls = Args(w, a, i, k, d)
  %rest.if(x, n, b, Nt.Test.arr{}, Fields.leaf(), Fields.call(), w, a, i, k, d, c, ar) : {Runs(x, n, Fields.free(), ls, c) == _ : Nt.Res}
  num.if(x, n, True{}, 5n, 0n, 0n, Fields.arr(), Rt.Ins.odd(), ls, c, {==}, {==})

def not.one(w: Nt.Wd, no: K.No(Sk.Wd.is_arr(w))) -> K.No(Rs.Is.one(w)):
  match w:
    case Nt.Wd.arr{_, _, _, _}:
      K.ft(K.No(Rs.Is.one(w)), no)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

# the number of a flat array
def arr.no(w: Nt.Wd, yes: K.Yes(Sk.Wd.is_arr(w))) -> Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => {w == Nt.Wd.arr{a, s, k, u} : Nt.Wd})))):
  match w:
    case Nt.Wd.arr{+a, +s, +k, +uw1752}:
      (a, (s, (k, (uw1752, {==}))))
    case Nt.Wd.ptr{_, _, _, _}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.ctor{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.odd{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.lab{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.rfl{}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.opq{}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.nil{}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.nat{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.word{+n, +w}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {Nt.Wd.word{n, w} == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.u32{+w}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {Nt.Wd.u32{w} == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.fun{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.exp{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.none{}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.hdr{_, _}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.fwd{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.adr{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.num{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.flat{_, _}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.slot{_, _}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)
    case Nt.Wd.raw{_}:
      K.ff(Hp.Ex(Nat, a1 => Hp.Ex(Nat, s1 => Hp.Ex(Nat, k1 => Hp.Ex(Bool, u1 => {w == Nt.Wd.arr{a1, s1, k1, u1} : Nt.Wd})))), yes)

def open.way(+w: Nt.Wd, +b: Bool, +x: Ss.Fix, +n: Nat, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +known: Sk.Is.known(w), +ex: {Nt.Test.run(Te.exact.leaf(), Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> Way(x, n, w, a, i, k, d, c):
  -t1 = Runs(x, n, Fields.open(), Args(w, a, i, k, d), c)
  {\{True: yes => {\{Tuple: +a0 => \{Tuple: +s0 => \{Tuple: +k0 => \{Tuple: +u0 => e => (%Equal.sym(Nt.Wd, w, Nt.Wd.arr{a0, s0, k0, u0}, e) : Way(x, n, _, a, i, k, d, c); By.nat(k0, k02 => Way(x, n, Nt.Wd.arr{a0, s0, k02, u0}, a, i, k, d, c), (+w2 = {Nt.Wd.arr{a0, s0, 0n, u0} : Nt.Wd}; Inr{({==}, (%free.if(x, n, True{}, w2, a, i, k, d, c, {==}) : {Runs(x, n, Fields.open(), Args(w2, a, i, k, d), c) == _ : Nt.Res}; exact.if(x, n, True{}, w2, a, i, k, d, c, {==}, {==})))}), p => Inl{({==}, exact.if(x, n, False{}, Nt.Wd.arr{a0, s0, 1n+p, u0}, a, i, k, d, c, {==}, {==}))})); \{}}; \{}}; \{}}; \{}} : @o2: Hp.Ex(Nat, a2 => Hp.Ex(Nat, s => Hp.Ex(Nat, k2 => Hp.Ex(Bool, u => {w == Nt.Wd.arr{a2, s, k2, u} : Nt.Wd})))) -> Way(x, n, w, a, i, k, d, c)}(arr.no(w, yes)); \{False: +no => Inl{(not.one(w, no), {\{True: ar0 => e0 => (%free.if(x, n, False{}, w, a, i, k, d, c, ar0) : {t1 == _ : Nt.Res}; e0); \{False: _ => e0 => e0; \{}}} : @b2: Bool -> @ar2: {Te.run.arr(w) == Some{False{}} : Maybe<&2, Bool>} -> @e2: {t1 == Runs(x, n, Sr.Pick(b2, Fields.free(), Fields.call()), Args(w, a, i, k, d), c) : Nt.Res} -> {t1 == Runs(x, n, Fields.call(), Args(w, a, i, k, d), c) : Nt.Res}}(b, (%no : {Te.run.arr(w) == Some{_} : Maybe<&2, Bool>}; known), exact.if(x, n, b, w, a, i, k, d, c, known, ex)))}; \{}}} : @r2: Bool -> @er2: {Sk.Wd.is_arr(w) == r2 : Bool} -> Way(x, n, w, a, i, k, d, c)}(Sk.Wd.is_arr(w), {==})

# The value of a flat array of one element
# ----------------------------------------

def Leafy(+v: Fl.Val, +w: Nt.Wd, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Bool, d => Gc.And({Fl.Val.view(v) == Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}} : Maybe<&2, Fl.View>}, Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, m, w))))

def Leafy.word(+v: Fl.Val, a: Sv.Ad, h: Ss.Here) -> Data:
  Leafy(v, Sv.Val.word(v, a), Sf.Here.mem(h))


def leafy.con(+h: Ss.Here, +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: K.Yes(Re.is_good.fields(us)), +d: Bool, +w: Nt.Wd, +one: K.Yes(Rs.Is.one(w)), o: Rs.Con.open(h, Nt.Cell.ctor{k0, Fl.Val.length(us)}, d, Re.Val.tree(us, True{}), w)) -> Leafy(Fl.Val.ctor{k0, us}, w, Sf.Here.mem(h)):
  match o:
    case Inl{Tuple{+ds, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, Tuple{+dir, r}}}}}}}}:
      -t1 = Sf.Here.mem(h)
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Leafy(Fl.Val.ctor{k0, us}, _, t1)
      {\{Zero: +r0 => one3 => (+t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}; +e3 = Ah.arr.kind(ds, a, s, 0n, t, d, Re.Val.tree(us, True{}), r0); {\{Tuple: +u2 => e0 => (+e2 = {e0 : {us == Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}}; +one2 = {Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}; (u2, (d, (Equal.trans(Maybe<&2, Fl.View>, Some{Fl.View{k0, us}}, Some{Fl.View{Sl.Name.leaf(), us}}, Some{Fl.View{Sl.Name.leaf(), one2}}, (%e3 : {Some{Fl.View{k0, us}} == Some{Fl.View{Rs.Cell.label(_), us}} : Maybe<&2, Fl.View>}; {==}), Equal.cong(Fl.Val, Maybe<&2, Fl.View>, y2 => Some{Fl.View{Sl.Name.leaf(), y2}}, us, one2, e2)), (%e3 : Ah.Flat(Gc.Tree.cell{Nt.Cell.ctor{Rs.Cell.label(_), 1n}, d, Re.Val.tree(one2, True{})}, t1, Nt.Wd.arr{a, s, 0n, u}); %e2 : Ah.Flat(Gc.Tree.cell{Nt.Cell.ctor{k0, Fl.Val.length(_)}, d, Re.Val.tree(_, True{})}, t1, Nt.Wd.arr{a, s, 0n, u}); (ds, (a, (s, (0n, (u, ({==}, ((%Rs.mem.same(h) : Ah.Dir.of(_, ds); dir), r0)))))))))))); \{}} : @o2: Hp.Ex(Fl.Val, u3 => {us == Fl.Val.con{u3, Fl.Val.nil{}} : Fl.Val}) -> Leafy(Fl.Val.ctor{k0, us}, Nt.Wd.arr{a, s, 0n, u}, t1)}(Op.one.field(us, good, (%e3 : {Rs.Cell.count(t) == Rs.Cell.count(_) : Nat}; {==})))); \{Succ: p => _ => one3 => K.ff(Leafy(Fl.Val.ctor{k0, us}, Nt.Wd.arr{a, s, 1n+p, u}, t1), one3); \{}}} : @k2: Nat -> @+r2: Rs.Fields.arr(ds, a, s, k2, k0, us, d) -> @one3: K.Yes(Nat.is_eq(k2, 0n)) -> Leafy(Fl.Val.ctor{k0, us}, Nt.Wd.arr{a, s, k2, u}, t1)}(k, r, (%e : K.Yes(Rs.Is.one(_)); one))
    case Inr{Tuple{_, Tuple{_, e}}}:
      K.ff(Leafy(Fl.Val.ctor{k0, us}, w, Sf.Here.mem(h)), (%e : K.Yes(Rs.Is.one(_)); one))

def held.one(n: Nat, +w: Nt.Wd, t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad, no: K.No(Rs.Is.one(w)), cell: K.No(Rs.Is.one(Sv.Cell.word(t, False{}, a)))) -> K.No(Rs.Is.one(Sv.Tree.word(Re.Held.tree(n, w, t, f, xs), a))):
  match n:
    case 0n:
      no
    case 1n+_:
      cell

def leafy.no(+v: Fl.Val, +w: Nt.Wd, +m: List<&2, Nt.Wd>, no: K.No(Rs.Is.one(w)), one: K.Yes(Rs.Is.one(w))) -> Leafy(v, w, m):
  K.ff(Leafy(v, w, m), (%no : {_ == True{} : Bool}; one))

def leafy(v: Fl.Val, +a: Sv.Ad, +h: Ss.Here, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), other: K.No(Ss.Is.pair(v)), +hw: Sv.holds.of(h, v, a), +one: K.Yes(Rs.Is.one(Sv.Val.word(v, a)))) -> Leafy.word(v, a, h):
  match v:
    case Fl.Val.lab{+k0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.rfl{}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.opq{}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.fun{+f0, +vs0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), held.one(Fl.Val.length(vs0), Nt.Wd.fun{f0}, Nt.Cell.fun{}, f0, Re.Val.tree(vs0, True{}), a, {==}, {==}), one)
    case Fl.Val.exp{+f0, +vs0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), held.one(Fl.Val.length(vs0), Nt.Wd.exp{f0}, Nt.Cell.exp{}, f0, Re.Val.tree(vs0, True{}), a, {==}, {==}), one)
    case Fl.Val.tup{_, _, _}:
      K.ft(Leafy.word(v, a, h), other)
    case Fl.Val.nat{+n0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.u32{U32{+u0}}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.word{+n0, +w0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.odd{+k0}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.nil{}:
      K.ff(Leafy.word(v, a, h), term)
    case Fl.Val.con{_, _}:
      K.ff(Leafy.word(v, a, h), term)
    case Fl.Val.ctor{+k0, Fl.Val.nil{}}:
      leafy.no(v, Sv.Val.word(v, a), Sf.Here.mem(h), {==}, one)
    case Fl.Val.ctor{+k0, Fl.Val.con{+c0, +d0}}:
      leafy.con(h, k0, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), Fl.Val.is_data(v), Sv.Val.word(v, a), one,
        Rs.con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(v), Re.tree.con(c0, d0), Sv.Val.word(v, a), hw))
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Leafy.word(v, a, h), good)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Leafy.word(v, a, h), good)

def ctor.leaf(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.Val.is_good(v, Re.Place.value{})), +label: K.No(Sv.Is.label(v)), +other: K.No(Ss.Is.pair(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +way: {Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Runs(x, n, Fields.leaf(), Args(Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}, l: Leafy(v, Sv.Val.word(v, a), Sf.Here.mem(At(h, m, Here.top(h))))) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (+u, (+d, (+ve, +f))) = l
  +w = Sv.Val.word(v, a)
  +some = {K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), few.of(Fl.Val.length(vs), p2, sum)) : Gc.Le(Fl.Val.length(vs), 15n)}
  +g2 = {(%ve : K.Yes(Sg.Fields.good(_)); Sg.view.good(v, gv)) : K.Yes(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))}
  +eq = {Equal.cong(Maybe<&2, Fl.View>, Fl.Val, y => {\{Some: \{Fl.View: k3 => vs3 => Fl.Val.con{Fl.Val.lab{k3}, vs3}; \{}}; \{None: Fl.Val.nil{}; \{}}} : @c7: Maybe<&2, Fl.View> -> Fl.Val}(y), Some{Fl.View{k2, vs2}}, Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.trans(Maybe<&2, Fl.View>, Some{Fl.View{k2, vs2}}, Fl.Val.view(v), Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(v), Some{Fl.View{k2, vs2}}, ev), ve)) : {Fl.Val.con{Fl.Val.lab{k2}, vs2} == Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}} : Fl.Val}}
  %Equal.sym(Fl.Val, Fl.Val.con{Fl.Val.lab{k2}, vs2}, Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, eq) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(_), 1n+p2), _)), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
  packed.eq(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Runs(x, n, Fields.leaf(), Args(Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), way,
    {\{Tuple: +j => \{Tuple: +ej => \{Tuple: +live => rm => (+c = At(h, m, Here.top(h)); +ls = Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})); +fs = Ss.Fix.fs(x); packed.eq(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), n, Runs(x, n, Fields.leaf(), ls, c), Nt.Ins.run(n, Fields.leaf.call(), ls, Ss.Here.state(At(h, m, j)), fs), Equal.trans(Nt.Res, Runs(x, n, Fields.leaf(), ls, c), Nt.Ins.run(n, Fields.leaf.call(), ls, Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{j}), fs), Nt.Ins.run(n, Fields.leaf.call(), ls, Ss.Here.state(At(h, m, j)), fs), Sr.run.set(n, Nt.Reg.hp(), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, Fields.leaf.call(), ls, Ss.Here.state(c), fs, Nt.Wd.adr{j}, Rk.exp.op(c, Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most()), ls, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}, Some{Nt.Wd.adr{j}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{Here.hp(h)}, {==}), Ssim_en.exp.imm(c, Nt.Wd.num{Sl.Row.most()}, ls), (%K.sub.zero(j) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nat, Here.hp(h), 8n+j, ej) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{_}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{Nat.sub(j, 0n)}} : Maybe<&2, Nt.Wd>}; O.minus(8n+j, 8n, K.le.of_zero(j), (%Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : K.Yes(Nt.Nat.fits(_)); top.fits(x, fine, h, live0, room, j, (%Equal.sym(Nat, Here.hp(h), 8n+j, ej) : Gc.Le(j, Nat.add(16n, _)); L.le.up(24n, j)))))))), Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, Fields.leaf.call(), ls, s, fs), Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{j}), Ss.Here.state(At(h, m, j)), {\{Ss.Here: _ => \{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @h2: Ss.Here -> {Nt.State.set(Ss.Here.state(At(h2, m, Here.top(h))), Nt.Reg.hp(), Nt.Wd.adr{j}) == Ss.Here.state(At(h2, m, j)) : Nt.State}}(h))), By.nat(n, n2 => Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), n2, Nt.Ins.run(n2, Fields.leaf.call(), Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Ss.Here.state(At(h, m, j)), Ss.Fix.fs(x))), Inl{({==}, {==})}, +q => (+hj = At(h, m, j); +ls2 = Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})); +r = Ss.Helper.run(x, q, Sl.Rt.leaf(), [w], hj); packed.eq(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), 1n+q, Nt.Ins.run(1n+q, Fields.leaf.call(), ls2, Ss.Here.state(hj), Ss.Fix.fs(x)), Leaf.after(x, 1n+q, ls2, r), Sr.run.call(q, Sl.Rt.leaf(), [Rt.L(0n)], Fields.back.leaf(), ls2, Ss.Here.state(hj), Ss.Fix.fs(x), [w], r, Rk.exps.con(hj, Rt.L(0n), Nil{}, ls2, w, Nil{}, Rk.exp.loc(hj, 0n, ls2, w, {==}), Ssim_ca.exps.nil(hj, ls2)), {==}), {\{Inl: \{Tuple: e => lt => (%Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), 1n+q, Leaf.after(x, 1n+q, Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _)); Inl{({==}, K.lt.le.lt(1n+q, 1n+Nd.Leaf.steps(x), Bound(x, 1n+p2), lt, L.le([Ss.Far(x), (1n+p2)], Nil{}, L.P{L.C{12n}, L.V{0n}}, L.P{L.C{17n}, L.P{L.V{1n}, L.V{0n}}}, {==})))}); \{}}; \{Inr: \{Tuple: \{Tuple: +v2 => \{Tuple: +c6 => \{Tuple: +e => \{Tuple: +live3 => \{Tuple: +after => hv => stays => (+st2 = {(%e : Nd.Stays(At(h, m, j), _); stays) : Nd.Stays(At(h, m, j), Nt.Res.ret{v2, Ss.Here.state(c6)})}; %Equal.sym(Nt.Res, r, Nt.Res.ret{v2, Ss.Here.state(c6)}, e) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), 1n+q, Leaf.after(x, 1n+q, Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _)); +run = Nt.Ins.run(1n+q, Fields.back.leaf(), [w, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2], Ss.Here.state(c6), Ss.Fix.fs(x)); +C = Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})); packed.more(x, h, k, C, 2n+p2, Bound(x, 1n+p2), steps.le(x, p2), 1n+q, run, packed.step(x, h, k, C, 1n+p2, q, run, run, {==}, {\{Tuple: +i => \{Tuple: \{Tuple: +live2 => \{Tuple: +rm2 => \{Tuple: +after2 => eh0 => \{Tuple: +n3 => \{Tuple: +fl2 => \{Tuple: +es => hv2 => (+eh = {eh0 : {Here.hp(i) == Here.hp(h) : Nat}}; +over = {(live2, (rm2, (after2, eh))) : Over(x, h, i)}; +fs3 = Ss.Fix.fs(x); +C = Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})); +ls4 = {[w, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2] : List<&2, Nt.Wd>}; +s1 = Nt.State.set(Ss.Here.state(c6), Nt.Reg.hp(), Nt.Wd.adr{Here.top(h)}); packed.eq(x, h, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Fields.back.leaf(), ls4, Ss.Here.state(c6), fs3), Nt.Ins.run(1n+q, Fields.pairs(), ls4, Ss.Here.state(At(i, n3, Here.top(i))), fs3), Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Fields.back.leaf(), ls4, Ss.Here.state(c6), fs3), Nt.Ins.run(1n+q, Fields.pairs(), ls4, s1, fs3), Nt.Ins.run(1n+q, Fields.pairs(), ls4, Ss.Here.state(At(i, n3, Here.top(i))), fs3), Sr.run.set(1n+q, Nt.Reg.hp(), Rt.Plus(Rt.L(1n), Rt.N(16n)), Fields.pairs(), ls4, Ss.Here.state(c6), fs3, Nt.Wd.adr{Here.top(h)}, Rk.exp.op(c6, Nt.Op.plus{}, Rt.L(1n), Rt.N(16n), ls4, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{16n}, Some{Nt.Wd.adr{Here.top(h)}}, Rk.exp.loc(c6, 1n, ls4, Nt.Wd.adr{Here.hp(h)}, {==}), Ssim_en.exp.imm(c6, Nt.Wd.num{16n}, ls4), O.plus(Here.hp(h), 16n, top.fits(x, fine, h, live0, room, Here.top(h), K.le.refl(Here.top(h)))))), Equal.cong(Nt.State, Nt.Res, s3 => Nt.Ins.run(1n+q, Fields.pairs(), ls4, s3, fs3), s1, Ss.Here.state(At(i, n3, Here.top(i))), es)), packed.over(x, h, i, over, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Fields.pairs(), ls4, Ss.Here.state(At(i, n3, Here.top(i))), fs3), (%eh : Packed(x, i, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Fields.pairs(), [w, Nt.Wd.adr{_}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2], Ss.Here.state(At(i, n3, Here.top(i))), fs3)); (+c5 = At(i, n3, Here.top(i)); +lv = filled.live(x, i, n3, Here.top(i), vs, fl2); {\{Tuple: +t1 => \{Tuple: +c1 => \{Tuple: +e1 => ln1 => (+c4 = At(i, n3, Here.top(i)); {\{Tuple: +t2 => \{Tuple: +c22 => \{Tuple: +e2 => ln2 => (+c3 = At(i, n3, Here.top(i)); +fs2 = Ss.Fix.fs(x); +ls3 = {[w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2] : List<&2, Nt.Wd>}; +l1 = {[w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2, t1] : List<&2, Nt.Wd>}; +l2 = {[w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2, t1, t2] : List<&2, Nt.Wd>}; +go = Rt.Go(Rt.Rt.fields(), [Rt.L(8n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)]); +i2 = Rt.Two(Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go); +C = Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})); packed.eq(x, i, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Fields.pairs(), ls3, Ss.Here.state(c3), fs2), Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c22), Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Fields.pairs(), ls3, Ss.Here.state(c3), fs2), Nt.Ins.run(1n+q, i2, l1, Ss.Here.state(c1), fs2), Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c22), Rs.two.run(x, 1n+q, Rt.L(6n), Rt.Lab(Unit.name()), i2, ls3, c3, v2, Nt.Wd.lab{Unit.name()}, t1, c1, Rk.exp.loc(c3, 6n, ls3, v2, {==}), Ssim_en.exp.imm(c3, Nt.Wd.lab{Unit.name()}, ls3), e1), Equal.trans(Nt.Res, Nt.Ins.run(1n+q, i2, l1, Ss.Here.state(c1), fs2), Nt.Ins.run(1n+q, go, l2, Ss.Here.state(c22), fs2), Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c22), Rs.two.run(x, 1n+q, Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go, l1, c1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, c22, Ssim_en.exp.imm(c1, Nt.Wd.lab{Sl.Name.leaf()}, l1), Rk.exp.loc(c1, 7n, l1, t1, {==}), e2), (+ls22 = {[w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2, t1, t2] : List<&2, Nt.Wd>}; Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.fields()}, [Rt.L(8n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)], ls22, Ss.Here.state(c22), Ss.Fix.fs(x), [t2, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], Rk.exps.con(c22, Rt.L(8n), [Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)], ls22, t2, [Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], Rk.exp.loc(c22, 8n, ls22, t2, {==}), Rk.exps.con(c22, Rt.L(1n), [Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)], ls22, Nt.Wd.adr{Here.hp(i)}, [Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], Rk.exp.loc(c22, 1n, ls22, Nt.Wd.adr{Here.hp(i)}, {==}), Rk.exps.con(c22, Rt.L(2n), [Rt.L(3n), Rt.L(4n), Rt.L(5n)], ls22, Nt.Wd.num{Fl.Val.length(vs)}, [Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], Rk.exp.loc(c22, 2n, ls22, Nt.Wd.num{Fl.Val.length(vs)}, {==}), Rk.exps.con(c22, Rt.L(3n), [Rt.L(4n), Rt.L(5n)], ls22, Nt.Wd.lab{k}, [Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], Rk.exp.loc(c22, 3n, ls22, Nt.Wd.lab{k}, {==}), Rk.exps.con(c22, Rt.L(4n), [Rt.L(5n)], ls22, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, [Nt.Wd.num{0n}], Rk.exp.loc(c22, 4n, ls22, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, {==}), Rk.exps.con(c22, Rt.L(5n), Nil{}, ls22, Nt.Wd.num{0n}, Nil{}, Rk.exp.loc(c22, 5n, ls22, Nt.Wd.num{0n}, {==}), Ssim_ca.exps.nil(c22, ls22))))))))))), {\{Tuple: +m22 => \{Tuple: +e22 => \{Tuple: es2 => \{Tuple: fl22 => \{Tuple: links => up => (+C = Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})); packed.eq(x, i, k, C, 1n+p2, q, Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c22), Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(i, m22, e22)), Equal.cong(Nt.State, Nt.Res, s2 => Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.fields()}, Args(t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), s2, Ss.Fix.fs(x)), Ss.Here.state(c22), Ss.Here.state(At(i, m22, e22)), es2), made.run(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, 1n+p2, q, x, fine, i, live2, rm2, k, m22, e22, vs, good, fl22, sum, K.and.i(True{}, Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}), {==}, g2), Here.top(i), e22, K.le.refl(Here.top(i)), up, t2, links))); \{}}; \{}}; \{}}; \{}}; \{}} : @g22: Linked.gone(x, i, vs, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, c22, t2) -> Packed(x, i, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Fields(x, q, t2, Here.hp(i), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c22))}(gone.linked(x, fine, i, live2, rm2, n3, vs, good, some, fl2, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, 28n, c22, t2, ln2)))); \{}}; \{}}; \{}} : @two2: Rl.Link.made(x, 28n, At(i, n3, Here.top(i)), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1) -> Packed(x, i, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Fields.pairs(), [w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2], Ss.Here.state(At(i, n3, Here.top(i))), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, 28n, c4, filled.live(x, i, n3, Here.top(i), vs, fl2), split.fits(x, fine, i, live2, rm2, n3), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1, ln1, {\{Ss.Here: _ => +r2 => +g => +new => +old => \{Ss.Here: +m2 => _ => _ => _ => _ => Sp.flat.holds(Fl.Val.lab{Sl.Name.leaf()}, Ss.Here{m2, r2, g, new, old}, {==}); \{}}; \{}} : @h22: Ss.Here -> @c2: Ss.Here -> Rl.Old.holds(h22, c2, Re.Tree.of(Fl.Val.lab{Sl.Name.leaf()}), Nt.Wd.lab{Sl.Name.leaf()})}(c4, c1), {==}, {==}, Sg.chain.term(Fl.Val.con{u, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u, Fl.Val.nil{}}, g2)))); \{}}; \{}}; \{}} : @one2: Rl.Link.made(x, 30n, At(i, n3, Here.top(i)), At(i, n3, Here.top(i)), u, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()}) -> Packed(x, i, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Fields.pairs(), [w, Nt.Wd.adr{Here.hp(i)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2], Ss.Here.state(At(i, n3, Here.top(i))), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, 30n, c5, lv, split.fits(x, fine, i, live2, rm2, n3), c5, u, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, c5, lv), Rs.old.self(c5, Re.Tree.of(u), v2, hv2), Gl.field.term(u, Fl.Val.nil{}, g2), Gl.field.good(u, Fl.Val.nil{}, g2), {==}, {==}))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @l3: Hp.Ex(Ss.Here, i3 => Lifted(x, h, vs, Re.Tree.of(u), v2, Ss.Here.state(c6), i3)) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Fields.back.leaf(), [w, Nt.Wd.adr{Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v2], Ss.Here.state(c6), Ss.Fix.fs(x)))}(lift(x, fine, h, live0, room, m, vs, good, some, fl, j, ej, c6, live3, after, Re.Tree.of(u), v2, hv, st2))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @o2: Gc.Alt(Ss.Ends.more(Nd.Leaf.steps(x), q, r), Nd.Clear(x, At(h, m, j), Re.Tree.of(u), r)) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), 1n+q, Leaf.after(x, 1n+q, Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r))}(Nd.leaf.clear(x, fine, hj, live, Sh.room.less(hj, 8n, 16n, rm), d, Re.Tree.of(u), w, (%mem.at(h, m, j) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); (%Equal.sym(List<&2, Nt.Wd>, m, Sf.Here.mem(At(h, m, Here.top(h))), mem.at(h, m, Here.top(h))) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); f)), q))))))); \{}}; \{}}; \{}} : @low2: Low(x, h, m) -> Packed(x, h, k, Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Bound(x, 1n+p2), n, Runs(x, n, Fields.leaf(), Args(w, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))))}(low.of(x, h, m, vs, fl, base)))

def other.at(p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.is_good.value(v)), +label: K.No(Sv.Is.label(v)), +other: K.No(Ss.Is.pair(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(x, h, k, Total(vs, Fl.Fields.view(c, p)), Bound(x, p), n, Fields.word(x, n, v, a, h, vs, k, m)):
  match p c:
    case 0n Some{Fl.View{+k2, +vs2}}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), (%lab.no(v, Unit.name(), label) : {Some{Sv.Is.lab(v, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}))
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, A1.lt.none(Fl.Val.length(vs2))) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Bound(x, 0n), n, Fields.word(x, n, v, a, h, vs, k, m))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields.word(x, n, v, a, h, vs, k, m), fields.full(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, full.of(Fl.Val.length(vs), sum)))
    case 0n None{}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), (%lab.no(v, Unit.name(), label) : {Some{Sv.Is.lab(v, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields.word(x, n, v, a, h, vs, k, m), fields.full(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +t11 = M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p2, sum))
      +t7 = Fields.word(x, n, v, a, h, vs, k, m)
      +t5 = At(h, m, Here.top(h))
      +t4 = Sv.Val.word(v, a)
      +t3 = Fl.Val.is_data.go(vs, True{})
      -t13 = Args(t4, Here.hp(h), Fl.Val.length(vs), k, t3)
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Unit.name()}, t4, Nt.Wd.none{}), Some{Sv.Is.lab(v, Unit.name())}, Some{False{}}, Sv.test.lab(v, Unit.name(), a, Nt.Wd.none{}, term), (%lab.no(v, Unit.name(), label) : {Some{Sv.Is.lab(v, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}))
      +h5 = Equal.trans(Maybe<&2, Bool>, Sv.run.is_ctor(v, a), Some{Sv.Is.ctor(v)}, Some{Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        (%ev : {Some{Sv.Is.ctor(v)} == Some{Is.some(_)} : Maybe<&2, Bool>}; %ctor.view(v, term) : {Some{Sv.Is.ctor(v)} == Some{_} : Maybe<&2, Bool>}; {==}))
      {\{None: ev2 => g5 => odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p2), t7, fields.none(x, n, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5, h1, t11, quan.no(v, Bk.Quan.Q1{}, a, term, other), quan.no(v, Bk.Quan.Q2{}, a, term, other), g5)); \{Some: \{Fl.View: +k22 => +vs22 => +ev2 => +g5 => (-t9 = Total(vs, Te.ctor.length(k22, vs22, p2)); (+t6 = fields.ctor(x, n, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5, h1, t11, quan.no(v, Bk.Quan.Q1{}, a, term, other), quan.no(v, Bk.Quan.Q2{}, a, term, other), g5); (%Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs22), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs22), 1n+p2), lt.is(Fl.Val.length(vs22), 1n+p2)) : Packed(x, h, k, Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k22}, vs22})), Bound(x, 1n+p2), n, t7); {\{Inl: \{Tuple: +no => e => {\{Zero: w0 => Inl{(w0, {==})}; \{Succ: +q => +w1 => (-t8 = Runs(x, 1n+q, Fields.call(), t13, t5); (+t1 = Fields(x, 1n+q, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5); (+some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), few.of(Fl.Val.length(vs), p2, sum)); {\{Inl: \{Tuple: e4 => lt => Inl{(Equal.trans(Nt.Res, t1, t8, Nt.Res.more{}, w1, call.run(q, x, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5, Nt.Res.more{}, e4)), steps.more(x, q, 1n+p2, lt))}; \{}}; \{Inr: \{Tuple: +t2 => \{Tuple: +m2 => \{Tuple: +e2 => \{Tuple: e4 => \{Tuple: fl2 => \{Tuple: links => up => (+r = {Nt.Res.ret{t2, Ss.Here.state(At(h, m2, e2))} : Nt.Res}; +next = Fields.hp(x, q, t2, h, vs, k, m2, e2); +one2 = {Equal.trans(Nt.Res, t1, t8, next, w1, (%back.run(x, q, t4, Here.hp(h), Fl.Val.length(vs), k, t3, At(h, m2, e2), t2) : {t8 == _ : Nt.Res}; call.run(q, x, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5, r, e4))) : {t1 == next : Nt.Res}}; packed.more(x, h, k, t9, 2n+p2, Bound(x, 1n+p2), steps.le(x, p2), 1n+q, t1, packed.step(x, h, k, t9, 1n+p2, q, t1, next, one2, made.run(Fl.Val.con{Fl.Val.lab{k22}, vs22}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, (%ev2 : K.Yes(Sg.Fields.good(_)); Sg.view.good(v, gv)), Here.top(h), e2, K.le.refl(Here.top(h)), up, t2, links)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @gone2: Gone(x, h, vs, k22, vs22, Rs.Split.steps(x), q, Rs.Split(x, q, t4, t5)) -> Packed(x, h, k, t9, Bound(x, 1n+p2), 1n+q, t1)}((+c3 = t5; +t10 = Rs.Split(x, q, t4, c3); -t12 = Gone(x, h, vs, k22, vs22, Rs.Split.steps(x), q, t10); {\{Inl: w2109 => Inl{w2109}; \{Inr: \{Tuple: +t => \{Tuple: +c2 => \{Tuple: e3 => ln => {\{Tuple: +m22 => \{Tuple: +e22 => \{Tuple: es => rest => Inr{(t, (m22, (e22, (Equal.trans(Nt.Res, t10, Ss.ret.state(t, c2), Nt.Res.ret{t, Ss.Here.state(At(h, m22, e22))}, e3, (%es : {Ss.ret.state(t, c2) == Nt.Res.ret{t, _} : Nt.Res}; {==})), rest))))}; \{}}; \{}}; \{}} : @g2: Linked.gone(x, h, vs, k22, vs22, c2, t) -> t12}(gone.linked(x, fine, h, live0, room, m, vs, good, some, fl, k22, vs22, 0n, c2, t, ln)); \{}}; \{}}; \{}}; \{}}} : @s3: Rs.Chained(x, t5, k22, vs22, Rs.Split.steps(x), q, t10) -> t12}(says.some(x, c3, k22, vs22, t4, q, t10, Fl.Val.view(v), ev2, no, Rs.split.value(v, a, x, fine, q, c3, filled.live(x, h, m, Here.top(h), vs, fl), split.fits(x, fine, h, live0, room, m), term, gv, other, hw, Inl{no})))))))); \{}}} : @n2: Nat -> @way2: {Fields.word(x, n2, v, a, h, vs, k, m) == Runs(x, n2, Fields.call(), t13, t5) : Nt.Res} -> Packed(x, h, k, t9, Bound(x, 1n+p2), n2, Fields.word(x, n2, v, a, h, vs, k, m))}(n, (%e : {t7 == _ : Nt.Res}; t6)); \{}}; \{Inr: \{Tuple: one => e => ctor.leaf(n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k22, vs22, ev2, (%e : {t7 == _ : Nt.Res}; t6), leafy(v, a, t5, term, gv, other, hw, one)); \{}}; \{}}} : @o2: Way(x, n, t4, Here.hp(h), Fl.Val.length(vs), k, t3, t5) -> Packed(x, h, k, t9, Bound(x, 1n+p2), n, t7)}(open.way(t4, (+w = {Fl.Val.view(v) : Maybe<&2, Fl.View>}; Bool.and(Nt.Label.is(Sv.View.label(w), Sl.Name.leaf()), Nat.is_eq(1n, Sv.View.count(w)))), x, n, Here.hp(h), Fl.Val.length(vs), k, t3, t5, Sk.known(v, a, term), Sk.test.exact(v, Sl.Name.leaf(), 1n, a, term)))))); \{}}; \{}}} : @c4: Maybe<&2, Fl.View> -> @+ev2: {Fl.Val.view(v) == c4 : Maybe<&2, Fl.View>} -> @h52: {Sv.run.is_ctor(v, a) == Some{Is.some(c4)} : Maybe<&2, Bool>} -> Packed(x, h, k, Total(vs, Fl.Fields.view(c4, 1n+p2)), Bound(x, 1n+p2), n, t7)}(c1, ev, h5)

# the label at the end of the pairs
def lab.run(b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Unit.name()) == b : Bool}) -> Packed(x, h, k, Total(vs, Fl.Fields.end(b)), Bound(x, p), n, Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, all.of(Fl.Val.length(vs), p0, sum), Bound(x, p0), Nt.Wd.lab{k0}, (%e : {Some{Sd.Name.is_eq(k0, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}))
    case False{} 0n:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), (%e : {Some{Sd.Name.is_eq(k0, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}), full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p2), Fields(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Nt.Wd.lab{k0}, Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), (%e : {Some{Sd.Name.is_eq(k0, Unit.name())} == Some{_} : Maybe<&2, Bool>}; {==}), M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

def total.map(m: Maybe<&2, Fl.Val>, +vs: Fl.Val, +u: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> {Total(Fl.Val.snoc(vs, u), m) == Total(vs, Maybe.map(&2, Fl.Val, Fl.Val, l => Fl.Val.con{u, l}, m)) : Maybe<&2, Fl.Val>}:
  match m:
    case Some{+l}:
      %Je.app.snoc(vs, u, l) : {Some{Fl.Val.append(Fl.Val.snoc(vs, u), l)} == Some{_} : Maybe<&2, Fl.Val>}
      {==}
    case None{}:
      {==}

# the parts of a good pair
def tup.a(+a: Fl.Val, +b: Fl.Val, h: K.Yes(Re.Val.is_good(Te.tup.Q1(a, b), Re.Place.value{}))) -> K.Yes(Fl.Val.is_term(a)):
  K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.is_good.value(a), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a), Re.is_good.value(b), h)))

def tup.b(+a: Fl.Val, +b: Fl.Val, h: K.Yes(Re.Val.is_good(Te.tup.Q1(a, b), Re.Place.value{}))) -> K.Yes(Fl.Val.is_term(b)):
  K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.is_good.value(a), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a), Re.is_good.value(b), h)))

def tup.ga(+a: Fl.Val, +b: Fl.Val, h: K.Yes(Re.Val.is_good(Te.tup.Q1(a, b), Re.Place.value{}))) -> K.Yes(Re.is_good.value(a)):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.is_good.value(a), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a), Re.is_good.value(b), h))

def tup.gb(+a: Fl.Val, +b: Fl.Val, h: K.Yes(Re.Val.is_good(Te.tup.Q1(a, b), Re.Place.value{}))) -> K.Yes(Re.is_good.value(b)):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a), Re.is_good.value(b), h)

# a word that holds the value v is the word of v at some address
def by.word(+v: Fl.Val, +t: Nt.Wd, +c: Ss.Here, -G: @-w: Nt.Wd -> Data, +e: Hp.Ex(Sv.Ad, j => {t == Sv.word.of(v, j) : Nt.Wd}), +hw: Ss.holds.of(c, v, t), f: @+j: Sv.Ad -> @+hj: Sv.holds.of(c, v, j) -> G(Sv.Val.word(v, j))) -> G(t):
  (j, et) = e
  %Equal.sym(Nt.Wd, t, Sv.Val.word(v, j), et) : G(_)
  f(j, (%et : Ss.Here.holds(c, Re.Tree.of(v), _); hw))

# LAW: Rt.fields gives the constructor of the fields vs and of those that the pairs of v hold
def fields.at(p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, 16n), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs)), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: K.Yes(Fl.Val.is_term(v)), +gv: K.Yes(Re.is_good.value(v)), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(x, h, k, Total(vs, Fl.Val.fields(p, v)), Bound(x, p), n, Fields.word(x, n, v, a, h, vs, k, m)):
  match p v:
    case 0n Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 0n), Fields.word(x, n, v, a, h, vs, k, m), fields.full(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Bound(x, 1n+p1), Fields.word(x, n, v, a, h, vs, k, m), fields.none(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      +t1 = Fl.Val.snoc(vs, a0)
      %total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Bound(x, 1n+p1), n, Fields.word(x, n, v, a, h, vs, k, m))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, tup.a(a0, b0, gv), tup.ga(a0, b0, gv), Sv.Val.word(v, a), hw, Bound(x, p1), Total(t1, Fl.Val.fields(p1, b0)),
        fields.one(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => fl2 => (+t3 = At(h, m2, Here.top(h)); by.word(b0, t2, t3, w => Packed(x, h, k, Total(t1, Fl.Val.fields(p1, b0)), Bound(x, p1), q, Fields(x, q, w, Here.hp(h), Fl.Val.length(t1), k, Te.go.snoc(vs, a0), t3)), Sv.tree.word(Re.Tree.of(b0), t3, t2, Sp.tree.value(b0), h2), h2,
          j => hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, base, k, m2, t1, Gl.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.is_good.value(a0), True{}, K.and.i(Fl.Val.is_term(a0), Re.is_good.value(a0), tup.a(a0, b0, gv), tup.ga(a0, b0, gv)), {==})), fl2, sum.next(vs, a0, good, p1, sum), tup.b(a0, b0, gv), tup.gb(a0, b0, gv), hj))))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      +t4 = Fl.Val.snoc(vs, a0)
      %total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Bound(x, 1n+p1), n, Fields.word(x, n, v, a, h, vs, k, m))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q2{}, a0, b0, tup.a(a0, b0, gv), tup.ga(a0, b0, gv), Sv.Val.word(v, a), hw, Bound(x, p1), Total(t4, Fl.Val.fields(p1, b0)),
        fields.two(x, n, Sv.Val.word(v, a), Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}),
        +q => +m2 => +t2 => +h2 => fl2 => (+t5 = At(h, m2, Here.top(h)); by.word(b0, t2, t5, w => Packed(x, h, k, Total(t4, Fl.Val.fields(p1, b0)), Bound(x, p1), q, Fields(x, q, w, Here.hp(h), Fl.Val.length(t4), k, Te.go.snoc(vs, a0), t5)), Sv.tree.word(Re.Tree.of(b0), t5, t2, Sp.tree.value(b0), h2), h2,
          j => hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, base, k, m2, t4, Gl.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.is_good.value(a0), True{}, K.and.i(Fl.Val.is_term(a0), Re.is_good.value(a0), tup.a(a0, b0, gv), tup.ga(a0, b0, gv)), {==})), fl2, sum.next(vs, a0, good, p1, sum), tup.b(a0, b0, gv), tup.gb(a0, b0, gv), hj))))
    case +p0 Fl.Val.rfl{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.opq{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nat{+n0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.u32{+u0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.word{+n0, +w0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.odd{_}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, v)), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m)), term)
    case +p0 Fl.Val.fun{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v), Fl.Fields.view(Fl.Val.view(v), p0), fields.view(p0, v, {==}, {==})) : Packed(x, h, k, Total(vs, _), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m))
      other.at(p0, Fl.Val.view(v), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nil{}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, v)), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m)), term)
    case +p0 Fl.Val.con{_, _}:
      K.ff(Packed(x, h, k, Total(vs, Fl.Val.fields(p0, v)), Bound(x, p0), n, Fields.word(x, n, v, a, h, vs, k, m)), term)

def tree.count(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(b, True{})), Fl.Val.length(b), tree.count(b, Rk.field.rest(a, b, good)))
    case Fl.Val.lab{_}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.rfl{}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.opq{}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.nat{_}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.u32{_}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.word{_, _}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.odd{_}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}, good)
