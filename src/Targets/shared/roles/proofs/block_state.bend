# roles: the state of the code that writes a block
# ================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_put.bend as Pu
import ./block_step.bend as St
import ./block_leaf.bend as Lf

# What stays
# ----------

# k: the most words of the row. i: what the entries mean. u: all of them can go over
type Ctx is Data:
  Ctx{fs: List<&2, Nt.Fun>, b: Nat, ns: Nm.Names, o: Nt.Ins, linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), fine: Ns.Names.fine(ns), us: List<&2, B.Func>, kids: B.Vals(), y: Rt.Layout, fit: Gc.Layout.fine(y), l: Gc.Lim, max: Nat, m0: List<&2, Nt.Wd>, r: Gc.Regs, g: Hp.Eng, new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>, live: Hp.Live(y, l, max, r, g, new, old), a: Nat, z: Nat, k: Nat, low: Gc.Le(Nat.add(k, a), z), free: I.Free(a, Nat.add(Nat.double(k), z), new, old, Gc.Regs.end(r)), i: Me.Got(), u: Bool}

def C.fs(c: Ctx) -> List<&2, Nt.Fun>:
  match c:
    case Ctx{fs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fs

def C.b(c: Ctx) -> Nat:
  match c:
    case Ctx{_, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: b

def C.ns(c: Ctx) -> Nm.Names:
  match c:
    case Ctx{_, _, ns, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: ns

def C.o(c: Ctx) -> Nt.Ins:
  match c:
    case Ctx{_, _, _, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: o

def C.linked(c: Ctx) -> Gc.Funs.in(Bl.Block.funs(C.b(c), C.ns(c), C.o(c)), C.fs(c)):
  match c:
    case Ctx{_, _, _, _, linked, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: linked

def C.fine(c: Ctx) -> Ns.Names.fine(C.ns(c)):
  match c:
    case Ctx{_, _, _, _, _, fine, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fine

def C.us(c: Ctx) -> List<&2, B.Func>:
  match c:
    case Ctx{_, _, _, _, _, _, us, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: us

def C.kids(c: Ctx) -> B.Vals():
  match c:
    case Ctx{_, _, _, _, _, _, _, kids, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: kids

def C.y(c: Ctx) -> Rt.Layout:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: y

def C.fit(c: Ctx) -> Gc.Layout.fine(C.y(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, fit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fit

def C.l(c: Ctx) -> Gc.Lim:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: l

def C.max(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, max, _, _, _, _, _, _, _, _, _, _, _, _, _}: max

def C.m0(c: Ctx) -> List<&2, Nt.Wd>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, m0, _, _, _, _, _, _, _, _, _, _, _, _}: m0

def C.r(c: Ctx) -> Gc.Regs:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _, _, _, _, _, _}: r

def C.g(c: Ctx) -> Hp.Eng:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, _, _, _, _, _, _, _, _, _, _}: g

def C.new(c: Ctx) -> List<&2, Gc.Spot>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, _, _, _, _, _, _, _, _, _}: new

def C.old(c: Ctx) -> List<&2, Gc.Spot>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, old, _, _, _, _, _, _, _, _}: old

def C.live(c: Ctx) -> Hp.Live(C.y(c), C.l(c), C.max(c), C.r(c), C.g(c), C.new(c), C.old(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, live, _, _, _, _, _, _, _}: live

def C.a(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _, _, _, _, _, _}: a

def C.z(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, z, _, _, _, _, _}: z

def C.k(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k, _, _, _, _}: k

def C.low(c: Ctx) -> Gc.Le(Nat.add(C.k(c), C.a(c)), C.z(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, low, _, _, _}: low

def C.free(c: Ctx) -> I.Free(C.a(c), Nat.add(Nat.double(C.k(c)), C.z(c)), C.new(c), C.old(c), Gc.Regs.end(C.r(c))):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, free, _, _}: free

def C.i(c: Ctx) -> Me.Got():
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, _}: i

def C.u(c: Ctx) -> Bool:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, u}: u

def C.bn(+c: Ctx) -> B.Names:
  Ns.Names.of(C.ns(c), C.us(c))

def C.ks(+c: Ctx) -> List<&2, Nm.Name()>:
  Ns.Names.keys(C.ns(c))

def C.end(+c: Ctx) -> Nat:
  Gc.Regs.end(C.r(c))

def C.hi(+c: Ctx) -> Nat:
  Nat.add(Nat.double(C.k(c)), C.z(c))

# Items
# -----

# how many own words x has
def Own(x: Fl.Val) -> Nat:
  match x:
    case Fl.Val.con{_, b}:
      Bool.pick(Nat, Se.Tail.is_cell(b), 1n, 3n)
    case _:
      1n

def It.words(it: I.It) -> Nat:
  match it:
    case I.It.new{_}: 1n
    case I.It.old{x}: Own(x)

def Words(js: I.Its()) -> Nat:
  match js:
    case Nil{}: 0n
    case Con{it, rest}: Nat.add(It.words(it), Words(rest))

# the words that its row needs
def It.need(it: I.It) -> Nat:
  match it:
    case I.It.new{S.Entry.val{x}}: S.Val.words(S.Val.sent(x), False{})
    case I.It.new{_}: 1n
    case I.It.old{x}: Own(x)

def Need(js: I.Its()) -> Nat:
  match js:
    case Nil{}: 0n
    case Con{it, rest}: Nat.add(It.need(it), Need(rest))

def It.cost(it: I.It) -> Nat:
  match it:
    case I.It.new{_}: 4n
    case I.It.old{_}: 2n

def Cost(js: I.Its()) -> Nat:
  match js:
    case Nil{}: 0n
    case Con{it, rest}: Nat.add(It.cost(it), Cost(rest))

# what an item does to the stack of the law
def It.does(it: I.It, +bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> Me.Got():
  match it:
    case I.It.new{S.Entry.val{x}}: S.Item.push(B.Item.val{S.Val.sent(x)}, g)
    case I.It.new{S.Entry.hole{}}: S.Item.push(B.Item.hole{}, g)
    case I.It.new{S.Entry.child{i}}: S.Word.push(bn, kids, i, Bl.Tag.child(), g)
    case I.It.new{S.Entry.offer{t, n}}: S.Word.push(bn, kids, t, S.Offer.high(n), g)
    case I.It.old{x}: Se.Op(x, bn, kids, g)

def Mean(js: I.Its(), +bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> Me.Got():
  match js:
    case Nil{}: g
    case Con{it, rest}: Mean(rest, bn, kids, It.does(it, bn, kids, g))

# The invariant
# -------------

def Inv(+c: Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem()) -> Data:
  Gc.And(I.At(js, C.u(c), C.ks(c), m, C.new(c), C.old(c), C.z(c)), Gc.And(By.words(R.Row(cs), m, C.a(c)), Gc.And(Me.Plain(cs),
    Gc.And(S.Same.below(C.a(c), C.m0(c), m), Ah.Keeps(C.m0(c), C.new(c), C.old(c), m, C.new(c), C.old(c))))))

def Last(+c: Ctx, +n: Nat) -> Nat:
  Nat.add(Nat.mul(5n, n), Nat.add(4n, Ns.Names.count(C.ns(c))))

# places, words that are needed, and steps
def Num(+c: Ctx, +q: Nat, +js: I.Its(), +l: Nat, +n: Nat) -> Data:
  Gc.And({Nat.add(Words(js), Nat.add(n, l)) == C.k(c) : Nat}, Gc.And(I.Cond(C.u(c), Gc.Le(Nat.add(Need(js), l), C.k(c))), Gc.Le(Nat.add(Cost(js), Last(c, n)), q)))

def Row(+c: Ctx, +cs: B.Cells()) -> Me.Got():
  Me.Runs(cs, C.bn(c), C.kids(c), Me.Start())

def Mn(+c: Ctx, +js: I.Its(), +cs: B.Cells()) -> Data:
  {Mean(js, C.bn(c), C.kids(c), Row(c, cs)) == C.i(c) : Me.Got()}

def Ok(+c: Ctx, +q: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat) -> Data:
  Gc.And(Inv(c, js, cs, m), Gc.And(Num(c, q, js, R.len(cs), n), Mn(c, js, cs)))

def Run(+c: Ctx, +q: Nat, +js: I.Its(), +l: Nat, +m: I.Mem(), +n: Nat) -> Nt.Res:
  Lf.Run(C.fs(c), C.b(c), C.r(c), C.g(c), C.a(c), C.z(c), q, l, I.Top(js, C.z(c)), n, m)

# it gives none; or the words of a row, which leave the same as the entries
def Rowed(+bn: B.Names, +kids: B.Vals(), +i: Me.Got(), +r: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Hp.Ex(B.Cells(), cs => Gc.And(Me.Plain(cs), {Me.Runs(cs, bn, kids, Me.Start()) == i : Me.Got()})))

def Old(+c: Ctx, +r: Nt.Res) -> Data:
  Gc.And(S.Wrote(B.Got.end(C.i(c)), C.bn(c), C.kids(c), C.m0(c), C.new(c), C.old(c), C.r(c), C.g(c), C.a(c), C.k(c), r), I.Cond(C.u(c), S.Gives(r)))

def Res(+c: Ctx, +r: Nt.Res) -> Data:
  Gc.And(Old(c, r), Rowed(C.bn(c), C.kids(c), C.i(c), r))

# the runs with at most p steps
def Next(+c: Ctx, +p: Nat) -> Type:
  @+q: Nat -> @+le: Gc.Le(q, p) -> @+js: I.Its() -> @+cs: B.Cells() -> @+m: I.Mem() -> @+n: Nat -> @+ok: Ok(c, q, js, cs, m, n) -> Res(c, Run(c, q, js, R.len(cs), m, n))

def res.move(+c: Ctx, +r: Nt.Res, +t: Nt.Res, e: {r == t : Nt.Res}, h: Res(c, t)) -> Res(c, r):
  %Equal.sym(Nt.Res, r, t, e) : Res(c, _)
  h

# Places
# ------

def pages.of(+r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +y: Rt.Layout, +l: Gc.Lim, +max: Nat, g: Hp.Eng, h: Hp.Live(y, l, max, r, g, new, old)) -> Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r))):
  match g h:
    case Hp.Eng{+p, +mx, +oks} Tuple{Tuple{_, Tuple{_, Tuple{+e, Tuple{le, up}}}}, _}:
      (e, (%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(p, Nt.Page.words()), e) : Ft.Cap(Gc.Pages.most(), _);
        Ft.cap.of(Gc.Pages.most(), p, K.le.trans(p, mx, U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(mx, Gc.Pages.most(), up)))))

def Pages.is(+c: Ctx) -> Data:
  {C.end(c) == Nat.mul(Hp.Eng.pages(C.g(c)), Nt.Page.words()) : Nat}

def pages.is(+c: Ctx) -> Pages.is(c):
  L.fst({C.end(c) == Nat.mul(Hp.Eng.pages(C.g(c)), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), C.end(c)), pages.of(C.r(c), C.new(c), C.old(c), C.y(c), C.l(c), C.max(c), C.g(c), C.live(c)))

def cap.is(+c: Ctx) -> Ft.Cap(Gc.Pages.most(), C.end(c)):
  L.snd({C.end(c) == Nat.mul(Hp.Eng.pages(C.g(c)), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), C.end(c)), pages.of(C.r(c), C.new(c), C.old(c), C.y(c), C.l(c), C.max(c), C.g(c), C.live(c)))

def four(+c: Ctx) -> Gc.Le(4n, C.a(c)):
  L.fst(Gc.Le(4n, C.a(c)), Gc.And(Gc.Le(C.hi(c), C.end(c)), Gc.And(Hp.Spots.apart(C.new(c), C.a(c), Nat.sub(C.hi(c), C.a(c))), Hp.Spots.apart(C.old(c), C.a(c), Nat.sub(C.hi(c), C.a(c))))), C.free(c))

def two(+c: Ctx) -> Gc.Le(2n, C.a(c)):
  K.le.trans(2n, 4n, C.a(c), {==}, four(c))

def hi.end(+c: Ctx) -> Gc.Le(C.hi(c), C.end(c)):
  L.fst(Gc.Le(C.hi(c), C.end(c)), Gc.And(Hp.Spots.apart(C.new(c), C.a(c), Nat.sub(C.hi(c), C.a(c))), Hp.Spots.apart(C.old(c), C.a(c), Nat.sub(C.hi(c), C.a(c)))),
    L.snd(Gc.Le(4n, C.a(c)), Gc.And(Gc.Le(C.hi(c), C.end(c)), Gc.And(Hp.Spots.apart(C.new(c), C.a(c), Nat.sub(C.hi(c), C.a(c))), Hp.Spots.apart(C.old(c), C.a(c), Nat.sub(C.hi(c), C.a(c))))), C.free(c)))

def z.hi(+c: Ctx) -> Gc.Le(C.z(c), C.hi(c)):
  L.le.up(Nat.double(C.k(c)), C.z(c))

def a.z(+c: Ctx) -> Gc.Le(C.a(c), C.z(c)):
  K.le.trans(C.a(c), Nat.add(C.k(c), C.a(c)), C.z(c), L.le.up(C.k(c), C.a(c)), C.low(c))

# a word of the row lies before the stack
def row.low(+c: Ctx, +l: Nat, h: Gc.Le(1n+l, C.k(c))) -> Gc.Le(1n+Nat.add(l, C.a(c)), C.z(c)):
  K.le.trans(1n+Nat.add(l, C.a(c)), Nat.add(C.k(c), C.a(c)), C.z(c), L.le.right(1n+l, C.k(c), C.a(c), h), C.low(c))

def pick.one(b: Bool) -> Gc.Le(1n, Bool.pick(Nat, b, 1n, 3n)):
  match b:
    case True{}: {==}
    case False{}: {==}

def own.one(x: Fl.Val) -> Gc.Le(1n, Own(x)):
  match x:
    case Fl.Val.con{_, +b}: pick.one(Se.Tail.is_cell(b))
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{_, _, _}: {==}
    case Fl.Val.ctor{_, _}: {==}
    case Fl.Val.nat{_}: {==}
    case Fl.Val.u32{_}: {==}
    case Fl.Val.word{_, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}

def it.one(it: I.It) -> Gc.Le(1n, It.words(it)):
  match it:
    case I.It.new{_}: {==}
    case I.It.old{+x}: own.one(x)

def count.words(js: I.Its()) -> Gc.Le(I.Cnt(js), Words(js)):
  match js:
    case Nil{}: {==}
    case Con{+it, +rest}: L.le.both(1n, It.words(it), I.Cnt(rest), Words(rest), it.one(it), count.words(rest))

# the stack ends before the last place
def top.hi(+c: Ctx, +js: I.Its(), h: Gc.Le(Words(js), C.k(c))) -> Gc.Le(I.Top(js, C.z(c)), C.hi(c)):
  L.le.right(Nat.double(I.Cnt(js)), Nat.double(C.k(c)), C.z(c), Ft.le.double(I.Cnt(js), C.k(c), K.le.trans(I.Cnt(js), Words(js), C.k(c), count.words(js), h)))

# One word more
# -------------

def plain.snoc(cs: B.Cells(), +w: B.Cell, +p: {Me.Cell.is_plain(w) == True{} : Bool}, h: Me.Plain(cs)) -> Me.Plain(St.Snoc(cs, w)):
  match cs h:
    case Nil{} _: (p, Unit{})
    case Con{_, +rest} Tuple{e, k}: (e, plain.snoc(rest, w, p, k))

def runs.snoc(cs: B.Cells(), +w: B.Cell, +bn: B.Names, +kids: B.Vals(), +g: Me.Got()) -> {Me.Runs(St.Snoc(cs, w), bn, kids, g) == Me.Push(bn, kids, w, Me.Runs(cs, bn, kids, g)) : Me.Got()}:
  match cs:
    case Nil{}: {==}
    case Con{+v, +rest}: runs.snoc(rest, w, bn, kids, Me.Push(bn, kids, v, g))

# the state after a write between the row and the end of the stack
def inv.write(+c: Ctx, +js: I.Its(), +m: I.Mem(), +p: Nat, +v: Nt.Wd, +lo: Gc.Le(C.a(c), p), +up: Gc.Le(1n+p, C.hi(c)), +away: I.Away(p, C.z(c), I.Top(js, C.z(c))),
  +at: I.At(js, C.u(c), C.ks(c), m, C.new(c), C.old(c), C.z(c)), +same: S.Same.below(C.a(c), C.m0(c), m), +keeps: Ah.Keeps(C.m0(c), C.new(c), C.old(c), m, C.new(c), C.old(c))) ->
  Gc.And(I.At(js, C.u(c), C.ks(c), Nt.Wds.set(m, p, v), C.new(c), C.old(c), C.z(c)), Gc.And(S.Same.below(C.a(c), C.m0(c), Nt.Wds.set(m, p, v)), Ah.Keeps(C.m0(c), C.new(c), C.old(c), Nt.Wds.set(m, p, v), C.new(c), C.old(c)))):
  +k = I.write.keeps(m, p, v, C.a(c), C.hi(c), C.new(c), C.old(c), C.end(c), C.free(c), lo, up)
  (I.at.keep(js, C.u(c), C.ks(c), m, p, v, C.new(c), C.old(c), C.z(c), k, away, at),
    (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(C.a(c), Nt.Wds.set(m, p, v), 0n), Hp.Mem.words(C.a(c), m, 0n), Hp.Mem.words(C.a(c), C.m0(c), 0n), I.write.below(m, p, v, C.a(c), lo), same),
      Ah.keeps.trans(C.m0(c), C.new(c), C.old(c), m, C.new(c), C.old(c), Nt.Wds.set(m, p, v), C.new(c), C.old(c), keeps, k)))

def Put(+c: Ctx, +l: Nat, +m: I.Mem(), +lo: Word(32n), +hi: Word(32n)) -> I.Mem():
  Nt.Wds.set(m, Nat.add(l, C.a(c)), St.Raw(lo, hi))

def Cell(+lo: Word(32n), +hi: Word(32n)) -> B.Cell:
  B.Cell{U32{lo}, U32{hi}}

def inv.word.of(+c: Ctx, +js: I.Its(), +cs: B.Cells(), +n: I.Mem(), +row: By.words(R.Row(cs), n, C.a(c)), +pl: Me.Plain(cs),
  h: Gc.And(I.At(js, C.u(c), C.ks(c), n, C.new(c), C.old(c), C.z(c)), Gc.And(S.Same.below(C.a(c), C.m0(c), n), Ah.Keeps(C.m0(c), C.new(c), C.old(c), n, C.new(c), C.old(c))))) -> Inv(c, js, cs, n):
  (at, (same, keeps)) = h
  (at, (row, (pl, (same, keeps))))

# FACT: one word more in the row
def inv.word(+c: Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +lo: Word(32n), +hi: Word(32n), +p: {Me.Cell.is_plain(Cell(lo, hi)) == True{} : Bool}, +lt: Gc.Le(1n+R.len(cs), C.k(c)), h: Inv(c, js, cs, m)) ->
  Inv(c, js, St.Snoc(cs, Cell(lo, hi)), Put(c, R.len(cs), m, lo, hi)):
  (+at, (+row, (+pl, (+same, +keeps)))) = h
  +x = Nat.add(R.len(cs), C.a(c))
  +z1 = row.low(c, R.len(cs), lt)
  inv.word.of(c, js, St.Snoc(cs, Cell(lo, hi)), Put(c, R.len(cs), m, lo, hi), St.row.put(cs, m, C.a(c), lo, hi, row), plain.snoc(cs, Cell(lo, hi), p, pl),
    inv.write(c, js, m, x, St.Raw(lo, hi), L.le.up(R.len(cs), C.a(c)), K.le.trans(1n+x, C.z(c), C.hi(c), z1, z.hi(c)), Inl{z1}, at, same, keeps))

# The ends
# --------

def cond.absurd(u: Bool, -d: Data, h: I.Cond(u, Empty)) -> I.Cond(u, d):
  match u h:
    case True{} e: Empty.absurd(d, e)
    case False{} _: Unit{}

def none(+c: Ctx, +r: Nt.Res, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), h: Inv(c, js, cs, m), +e: {r == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, C.r(c), C.g(c))} : Nt.Res}, no: I.Cond(C.u(c), Empty)) -> Res(c, r):
  (_, (_, (_, (same, keeps)))) = h
  (((m, ((same, keeps), Inl{e})), cond.absurd(C.u(c), S.Gives(r), no)), Inl{(Hp.State.of(m, C.r(c), C.g(c)), e)})

def cond.of(u: Bool, -d: Data, h: d) -> I.Cond(u, d):
  match u:
    case True{}: h
    case False{}: Unit{}

def nat.same(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat.same(p)

def next.here(ns: Nm.Names, +b: Nat, +o: Nt.Ins, +fs: List<&2, Nt.Fun>, h: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.next(b)}) == Some{Bl.Fun.next(b)} : Maybe<&2, Nt.Fun>}:
  match ns h:
    case Nm.Names{_, _, _, _} Tuple{e, _}: e

def here(+c: Ctx) -> {Nt.Fun.find(C.fs(c), Nt.Fn.rt{Bl.Code.next(C.b(c))}) == Some{Bl.Fun.next(C.b(c))} : Maybe<&2, Nt.Fun>}:
  next.here(C.ns(c), C.b(c), C.o(c), C.fs(c), C.linked(c))

def end.run(+c: Ctx, +q: Nat, +l: Nat, +m: I.Mem(), +n: Nat) -> {Run(c, 1n+q, Nil{}, l, m, n) == Nt.Res.ret{Nt.Wd.num{Pu.At(l, 0n)}, Hp.State.of(m, C.r(c), C.g(c))} : Nt.Res}:
  Do.fun.run(Bl.Fun.next(C.b(c)), q, St.Args(C.a(c), l, C.z(c), C.z(c), n), Hp.State.of(m, C.r(c), C.g(c)), C.fs(c), Nt.Res.ret{Nt.Wd.num{Pu.At(l, 0n)}, Hp.State.of(m, C.r(c), C.g(c))}, here(c), {==},
    Inl{(O.some(Bool, Nat.is_eq(C.z(c), C.z(c)), True{}, nat.same(C.z(c))), (Nt.Wd.num{Pu.At(l, 0n)}, ({==}, {==})))})

def at.zero(l: Nat) -> {Nat.mul(8n, l) == Pu.At(l, 0n) : Nat}:
  match l:
    case 0n: {==}
    case 1n+(+p):
      %R.eight(p) : {_ == Pu.At(1n+p, 0n) : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(8n, n), Nat.mul(8n, p), Pu.At(p, 0n), at.zero(p))

def words.go(l: Nat) -> {Nt.Byte.words(Pu.At(l, 0n)) == l : Nat}:
  match l:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, n => 1n+n, Nt.Byte.words(Pu.At(p, 0n)), p, words.go(p))

def words.at(+l: Nat) -> {Nt.Byte.words(Pu.At(l, 0n)) == l : Nat}:
  words.go(l)

def row.at(+cs: B.Cells()) -> {By.len(R.Row(cs)) == Pu.At(R.len(cs), 0n) : Nat}:
  Equal.trans(Nat, By.len(R.Row(cs)), Nat.mul(8n, R.len(cs)), Pu.At(R.len(cs), 0n), R.row.len(cs), at.zero(R.len(cs)))

def finish.of(q: Nat, +c: Ctx, +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: Ok(c, q, Nil{}, cs, m, n)) -> Res(c, Run(c, q, Nil{}, R.len(cs), m, n)):
  match q ok:
    case 0n Tuple{_, Tuple{Tuple{_, Tuple{_, +no}}, _}}:
      K.ff(Res(c, Run(c, 0n, Nil{}, R.len(cs), m, n)), K.le.trans(1n, Last(c, n), 0n, K.le.trans(1n, Nat.add(4n, Ns.Names.count(C.ns(c))), Last(c, n), {==}, L.le.up(Nat.mul(5n, n), Nat.add(4n, Ns.Names.count(C.ns(c))))), no))
    case 1n+(+p) Tuple{Tuple{_, Tuple{+row, Tuple{+pl, Tuple{+same, +keeps}}}}, Tuple{Tuple{+e, _}, +mean}}:
      +l = R.len(cs)
      +bs = R.Row(cs)
      +w = {Nt.Wd.num{Pu.At(l, 0n)} : Nt.Wd}
      +t = Hp.State.of(m, C.r(c), C.g(c))
      +lk = {(%e : Gc.Le(l, _); L.le.up(n, l)) : Gc.Le(l, C.k(c))}
      +eq = end.run(c, p, l, m, n)
      (((m, ((same, keeps), Inr{(bs, ((%Equal.sym(Nat, By.len(bs), Pu.At(l, 0n), row.at(cs)) : {Run(c, 1n+p, Nil{}, l, m, n) == Nt.Res.ret{Nt.Wd.num{_}, t} : Nt.Res}; eq), (row,
        ((%Equal.sym(Nat, By.len(bs), Pu.At(l, 0n), row.at(cs)) : Gc.Le(Nt.Byte.words(_), C.k(c)); %Equal.sym(Nat, Nt.Byte.words(Pu.At(l, 0n)), l, words.at(l)) : Gc.Le(_, C.k(c)); lk),
          (%mean : {B.Body.is(C.bn(c), C.kids(c), bs) == B.Got.end(_) : Maybe<&2, B.Item>}; Me.body.is(cs, C.bn(c), C.kids(c), pl))))))})),
        cond.of(C.u(c), S.Gives(Run(c, 1n+p, Nil{}, l, m, n)), (w, (t, (eq, {==}))))),
        Inr{(cs, (pl, mean))})

# Numbers of one step
# -------------------

# an item of w words and at least d steps is gone, and w words are written
def need.words(u: Bool, +k: Nat, +x: Nat, +y: Nat, +w: Nat, +l: Nat, +ne: Gc.Le(w, x), h: I.Cond(u, Gc.Le(Nat.add(Nat.add(x, y), l), k))) -> I.Cond(u, Gc.Le(Nat.add(y, Nat.add(w, l)), k)):
  match u h:
    case False{} _: Unit{}
    case True{} +h1: L.lin([x, y, w, l, k], L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}, [L.F{L.V{2n}, L.V{0n}}, L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}, L.V{4n}}], (ne, (h1, Unit{})), {==})

def num.words(+c: Ctx, +d: Nat, +q: Nat, +it: I.It, +js: I.Its(), +w: Nat, +l: Nat, +n: Nat, +ew: {It.words(it) == w : Nat}, +ne: Gc.Le(w, It.need(it)), +co: Gc.Le(d, It.cost(it)), h: Num(c, Nat.add(d, q), Con{it, js}, l, n)) -> Num(c, q, js, Nat.add(w, l), n):
  (+e, (+nd, +st)) = h
  ((%e : {Nat.add(Words(js), Nat.add(n, Nat.add(w, l))) == _ : Nat}; %ew : {Nat.add(Words(js), Nat.add(n, Nat.add(_, l))) == Nat.add(Nat.add(It.words(it), Words(js)), Nat.add(n, l)) : Nat};
      L.ring([Words(js), n, It.words(it), l], L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.P{L.V{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{3n}}}, {==}, {==})),
    (need.words(C.u(c), C.k(c), It.need(it), Need(js), w, l, ne, nd),
      L.lin([Cost(js), Last(c, n), q, d, It.cost(it)], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.V{3n}, L.V{4n}}, L.F{L.P{L.P{L.V{4n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.V{2n}}}], (co, (st, Unit{})), {==})))

# there is a place for the words of the item on top
def room.one(+c: Ctx, +q: Nat, +it: I.It, +js: I.Its(), +l: Nat, +n: Nat, h: Num(c, q, Con{it, js}, l, n)) -> Gc.Le(Nat.add(It.words(it), l), C.k(c)):
  (e, _) = h
  %e : Gc.Le(Nat.add(It.words(it), l), _)
  L.lin([Words(js), n, It.words(it), l], L.P{L.V{2n}, L.V{3n}}, L.P{L.P{L.V{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{3n}}}, [], Unit{}, {==})

def room.all(+c: Ctx, +q: Nat, +js: I.Its(), +l: Nat, +n: Nat, h: Num(c, q, js, l, n)) -> Gc.Le(Words(js), C.k(c)):
  (e, _) = h
  %e : Gc.Le(Words(js), _)
  K.le.add(Words(js), Nat.add(n, l))

# FACT: after a word for the item on top, the run with the others says all
def after.word(+c: Ctx, +d: Nat, +q: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +lo: Word(32n), +hi: Word(32n), +ew: {It.words(it) == 1n : Nat}, +ne: Gc.Le(1n, It.need(it)), +co: Gc.Le(d, It.cost(it)),
  +pl: {Me.Cell.is_plain(Cell(lo, hi)) == True{} : Bool}, +same: {Me.Push(C.bn(c), C.kids(c), Cell(lo, hi), Row(c, cs)) == It.does(it, C.bn(c), C.kids(c), Row(c, cs)) : Me.Got()}, +ok: Ok(c, Nat.add(d, q), Con{it, js}, cs, m, n),
  next: Ok(c, q, js, St.Snoc(cs, Cell(lo, hi)), Put(c, R.len(cs), m, lo, hi), n) -> Res(c, Run(c, q, js, R.len(St.Snoc(cs, Cell(lo, hi))), Put(c, R.len(cs), m, lo, hi), n))) ->
  Res(c, Run(c, q, js, 1n+R.len(cs), Put(c, R.len(cs), m, lo, hi), n)):
  (((_, +rest), +more), (+num, +mean)) = ok
  +cs1 = St.Snoc(cs, Cell(lo, hi))
  +lt = {(%ew : Gc.Le(Nat.add(_, R.len(cs)), C.k(c)); room.one(c, Nat.add(d, q), it, js, R.len(cs), n, num)) : Gc.Le(1n+R.len(cs), C.k(c))}
  +inv1 = inv.word(c, js, cs, m, lo, hi, pl, lt, (rest, more))
  +num1 = {(%Equal.sym(Nat, R.len(cs1), 1n+R.len(cs), St.len.snoc(cs, Cell(lo, hi))) : Num(c, q, js, _, n); num.words(c, d, q, it, js, 1n, R.len(cs), n, ew, ne, co, num)) : Num(c, q, js, R.len(cs1), n)}
  +mean1 = {(%Equal.sym(Me.Got(), Row(c, cs1), Me.Push(C.bn(c), C.kids(c), Cell(lo, hi), Row(c, cs)), runs.snoc(cs, Cell(lo, hi), C.bn(c), C.kids(c), Me.Start())) : {Mean(js, C.bn(c), C.kids(c), _) == C.i(c) : Me.Got()};
    %Equal.sym(Me.Got(), Me.Push(C.bn(c), C.kids(c), Cell(lo, hi), Row(c, cs)), It.does(it, C.bn(c), C.kids(c), Row(c, cs)), same) : {Mean(js, C.bn(c), C.kids(c), _) == C.i(c) : Me.Got()}; mean) : Mn(c, js, cs1)}
  %St.len.snoc(cs, Cell(lo, hi)) : Res(c, Run(c, q, js, _, Put(c, R.len(cs), m, lo, hi), n))
  next((inv1, (num1, mean1)))
