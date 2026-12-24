# selection: Rt.input makes the list of the bytes
# ===============================================
#
# Each round takes the last byte that is left and puts it in front of the list. The heap may
# change by new cells only, which lie past the bytes.

import Base
import ../../shared/wasm/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_funs.bend as Fu
import ../../Runtime/proofs/gc_input.bend as In
import ../../Runtime/proofs/gc_mem.bend as Mm
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./rt_kit.bend as Rk
import ./turn_spec.bend as Ts
import ./turn_bytes.bend as By

# Runs in parts
# -------------

# the run of n steps, for each n, gets to the code of Rt.turn after k steps
def Goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Ts.Begun(y, q, max, fl, z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {run(Nat.add(k, p)) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}), u => (@+p: Nat -> Gc.Lt(p, k) -> {run(p) == Nt.Res.more{} : Nt.Res})>>>>

def step.less(p: Nat, +k: Nat, -run: Nat -> Nt.Res, -run2: Nat -> Nt.Res, one: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}), none: {run(0n) == Nt.Res.more{} : Nt.Res}, less: (@+p: Nat -> Gc.Lt(p, k) -> {run2(p) == Nt.Res.more{} : Nt.Res}), lt: Gc.Lt(p, 1n+k)) ->
  {run(p) == Nt.Res.more{} : Nt.Res}:
  match p:
    case 0n:
      none
    case 1n+(+j):
      Equal.trans(Nt.Res, run(1n+j), run2(j), Nt.Res.more{}, one(j), less(j, lt))

# one step before
def goes.step(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res, -run2: Nat -> Nt.Res, one: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}), two: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}),
  none: {run(0n) == Nt.Res.more{} : Nt.Res}, g: Goes(y, q, max, fl, z, i, fs, k, run2)) -> Goes(y, q, max, fl, z, i, fs, 1n+k, run):
  (+w, (+h, (b, (goes, less)))) = g
  (w, (h, (b, (+p => Equal.trans(Nt.Res, run(1n+Nat.add(k, p)), run2(Nat.add(k, p)), Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs), one(Nat.add(k, p)), goes(p)),
    +p => lt => step.less(p, k, run, run2, two, none, less, lt)))))

# The list of bytes
# -----------------

# the value of a byte, and the list with it
def Byte.cell() -> Nt.Cell:
  Nt.Cell.ctor{Pg.Program.name.con(), 2n}

def bytes.data(xs: List<&2, Word(8n)>) -> {Fl.Val.is_data(Fs.Bytes.val(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %Equal.sym(Bool, Fl.Val.is_data(Fs.Bytes.val(rest)), True{}, bytes.data(rest)) : {Bool.and(_, True{}) == True{} : Bool}
      {==}

# the words of its cell
def Byte.wds(+x: Word(8n), +w: Nt.Wd) -> List<&2, Nt.Wd>:
  [Nt.Wd.word{8n, x}, w]

def Byte.trees(+x: Word(8n), +xs: List<&2, Word(8n)>) -> Gc.Tree:
  Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.word{8n, x}}, Re.Tree.of(Fs.Bytes.val(xs)))

# the cell of the byte x and of the list w of the bytes xs has the tree of both
def data.word(+x: Word(8n), +w: Nt.Wd, d: {Nt.Wd.is_data(w) == True{} : Bool}) -> {Nt.Cell.is_data(Byte.cell(), [Nt.Wd.word{8n, x}, w]) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Wd.is_data(w), True{}, d) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def tree.con(+x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, d: {Nt.Wd.is_data(w) == True{} : Bool}) ->
  {Gc.Tree.cell{Byte.cell(), Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}:
  %Equal.sym(Bool, Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), True{}, data.word(x, w, d)) : {Gc.Tree.cell{Byte.cell(), _, Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}
  %bytes.data(Con{x, xs}) : {Gc.Tree.cell{Byte.cell(), _, Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}
  {==}

# Rounds
# ------

# the code of Rt.input, from its end
def Input.last() -> Nt.Ins:
  Rt.Go(Rt.Rt.turn(), [Rt.L(2n)])

def Input.again() -> Nt.Ins:
  Rt.Go(Rt.Rt.input(), [Rt.L(0n), Rt.L(3n), Rt.L(4n)])

def Input.exps() -> List<&2, Nt.Exp>:
  [Nt.Exp.byte{Rt.L(0n), Rt.L(3n)}, Rt.L(2n)]

def Input.cell() -> Nt.Ins:
  Nt.Ins.cell{Byte.cell(), Input.exps(), Input.again()}

def Input.next() -> Nt.Ins:
  Nt.Ins.let{Rt.Sub(Rt.L(1n), Rt.N(1n)), Input.cell()}

def Input.code() -> Nt.Ins:
  Rt.Eq(Rt.L(1n), Rt.N(0n), Input.last(), Input.next())

# Rt.input with n bytes left from the address a on, and the list w
def Input.run(+p: Nat, +a: Nat, +n: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, [Nt.Wd.adr{a}, Nt.Wd.num{n}, w], s, fs)

def input.found(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.input()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.input()}, 3n, Input.code()}} : Maybe<&2, Nt.Fun>}:
  Fu.find(Rt.Runtime.funs.of(y), 25n, Nt.Fun{Nt.Fn.rt{Rt.Rt.input()}, 3n, Input.code()}, fs, linked, {==})

def turn.found(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.turn()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code()}} : Maybe<&2, Nt.Fun>}:
  Fu.find(Rt.Runtime.funs.of(y), 26n, Nt.Fun{Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code()}, fs, linked, {==})

# with no byte left it jumps to Rt.turn
def last.run(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Input.run(p, a, 0n, w, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Input.last(), [Nt.Wd.adr{a}, Nt.Wd.num{0n}, w], Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{0n}, w] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Input.run(p, a, 0n, w, s, fs), Nt.Ins.run(p, Input.code(), ls, s, fs), Nt.Ins.run(p, Input.last(), ls, s, fs), Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, 3n, Input.code(), ls, s, fs, input.found(y, fs, linked), {==}),
    Sr.run.if(p, True{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Input.last(), Input.next(), ls, s, fs, {==}))

def last.goes(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Input.run(1n+p, a, 0n, w, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{0n}, w] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Input.run(1n+p, a, 0n, w, s, fs), Nt.Ins.run(1n+p, Input.last(), ls, s, fs), Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), last.run(1n+p, y, fs, linked, a, w, m, r, g),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Input.last(), ls, s, fs), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, fs), Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [Rt.L(2n)], ls, s, fs, [w], {==}),
      Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code(), [w], s, fs, turn.found(y, fs, linked), {==})))

# The heap in a round
# -------------------

# what Rt.input keeps, with n bytes left: Reg.next holds z, the bottom frame is there, w holds
# the list of the bytes xs, all bytes bs are in the memory from a on and below the new cells,
# there is room for a cell for each byte left, and fl says which flat arrays there are
def Ready(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Gc.And(Hp.Live(y, q, max, r, g, new, old), {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}), Gc.And(Ah.Holds(z, m, new, old, Gc.Regs.next(r)), Gc.And(Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()),
        Gc.And(Ah.Holds(Re.Tree.of(Fs.Bytes.val(xs)), m, new, old, w), Gc.And({Nt.Wd.is_data(w) == True{} : Bool}, Gc.And(By.words(bs, m, a), Gc.And(Gc.Regs.room(r, Nat.add(n, n)), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), Gc.Regs.hp(r)))))))))

# the word of the new cell, and the heap with it
def Byte.word(+x: Word(8n), +w: Nt.Wd, +r: Gc.Regs) -> Nt.Wd:
  Nt.Wd.ptr{Byte.cell(), Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), Gc.Regs.hp(r)}

def Byte.made(+y: Rt.Layout, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  Ah.Cell.made(y, q, max, m, r, g, new, old, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs))

# room for one cell more
def room.two(r: Gc.Regs, +k: Nat, room: Gc.Regs.room(r, Nat.add(1n+k, 1n+k))) -> Gc.Regs.room(r, Nat.add(2n, Nat.add(k, k))):
  %K.add.succ(k, k) : Gc.Regs.room(r, 1n+_)
  room

def byte.made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Byte.made(y, x, xs, w, q, max, m, r, g, new, old):
  ((live, _), (_, (_, (hw, (_, (_, (room, _))))))) = ready
  Ah.cell(y, fine, q, max, m, r, g, new, old, live, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs), (Inl{({==}, {==})}, (hw, Unit{})), ({==}, ({==}, {==})), Sh.cell.most(y, r, 2n, Sh.room.sum(r, 2n, Nat.add(k, k), room.two(r, k, room))))

def round.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old}), +four: Gc.Le(4n, Gc.Regs.hp(r)), made: Byte.made(y, x, xs, w, q, max, m, r, g, new, old)) -> Ready(y, q, max, fl, z, bs, a, k, Con{x, xs}, Byte.word(x, w, r), Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))):
  ((_, fe), (+hz, (+hk, (_, (+dw, (+words, (+room, low))))))) = ready
  (_, (live2, (+keeps, holds))) = made
  +hp = Gc.Regs.hp(r)
  +ws = Byte.wds(x, w)
  +n = List.length(&2, Nt.Wd, ws)
  +small = Hp.Regs.is_small(y, r)
  +m2 = Nt.Mem.put(ws, m, hp)
  +r2 = Hp.Regs.at(r, Nat.add(n, hp))
  +new2 = Hp.New.add(small, Gc.Spot{hp, n}, new)
  +old2 = Hp.Old.add(small, Gc.Spot{hp, n}, old)
  +wb = Nt.Byte.words(By.len(bs))
  +le = {low : Gc.Le(Nat.add(wb, a), hp)}
  ((live2, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Mm.get.low(ws, m, hp, Nt.Flat.at(), K.le.trans(2n, 4n, hp, {==}, four)), fe)), ((%Equal.sym(Nt.Wd, Gc.Regs.next(r2), Gc.Regs.next(r), In.next.at(r, Nat.add(n, hp))) : Ah.Holds(z, m2, new2, old2, _); Ah.keep(z, m, new, old, m2, new2, old2, keeps, Gc.Regs.next(r), hz) : Ah.Holds(z, m2, new2, old2, Gc.Regs.next(r2))),
    (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, m2, new2, old2, keeps, Ts.Turn.frame(), hk),
      ((%tree.con(x, xs, w, dw) : Ah.Holds(_, m2, new2, old2, Byte.word(x, w, r)); holds : Ah.Holds(Re.Tree.of(Fs.Bytes.val(Con{x, xs})), m2, new2, old2, Byte.word(x, w, r))),
        (data.word(x, w, dw), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(wb, m2, a), Hp.Mem.words(wb, m, a), Nt.Bytes.words(bs), M.put.low(ws, wb, m, hp, a, le), words),
          (Sh.room.at(r, r2, 2n, Nat.add(k, k), Nat.add(2n, hp), {==}, K.le.refl(Nat.add(2n, hp)), room.two(r, k, room)),
            (%Equal.sym(Nat, Gc.Regs.hp(r2), Nat.add(n, hp), Rk.at.hp(r, Nat.add(n, hp))) : Gc.Le(Nat.add(wb, a), _); K.le.trans(Nat.add(wb, a), hp, Nat.add(2n, hp), le, Sh.le.up(2n, hp)) : Gc.Le(Nat.add(wb, a), Gc.Regs.hp(r2))))))))))

# the run of a round
# ------------------

# all numbers of a round are below the end of the memory
def Bounds(+k: Nat, +wb: Nat, +a: Nat, +end: Nat) -> Data:
  Gc.And(Gc.Le(k, end), Gc.Le(Nat.add(wb, a), end))

def bounds.of(+k: Nat, +wb: Nat, +a: Nat, +hp: Nat, +most: Nat, +end: Nat, +room: Gc.Le(Nat.add(Nat.add(1n+k, 1n+k), hp), most), +low: Gc.Le(Nat.add(wb, a), hp), +le: Gc.Le(most, end)) -> Bounds(k, wb, a, end):
  +env = {[k, wb, a, hp, most, end] : List<&2, Nat>}
  +one = {L.P{L.C{1n}, L.V{0n}} : L.E}
  +f1 = {L.F{L.P{L.P{one, one}, L.V{3n}}, L.V{4n}} : L.F}
  +f2 = {L.F{L.V{4n}, L.V{5n}} : L.F}
  (L.lin(env, L.V{0n}, L.V{5n}, [f1, f2], (room, (le, Unit{})), {==}), L.lin(env, L.P{L.V{1n}, L.V{2n}}, L.V{5n}, [f1, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, f2], (room, (low, (le, Unit{}))), {==}))

# one byte less
def one.less(+k: Nat, fits: {Nt.Nat.fits(k) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+k}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  +e = K.sub.zero(k)
  +h = {(%Equal.sym(Nat, Nat.sub(k, 0n), k, e) : {Nt.Nat.fits(_) == True{} : Bool}; fits) : {Nt.Nat.fits(Nat.sub(k, 0n)) == True{} : Bool}}
  %e : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+k}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+k, 1n, K.le.of_zero(k), h)

def round.run(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +a: Nat, +k: Nat, +x: Word(8n), +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w2: Nt.Wd, +s2: Nt.State, +fits: {Nt.Nat.fits(k) == True{} : Bool},
  +byte: {Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, +made: {Nt.State.cell(Hp.State.of(m, r, g), Byte.cell(), Byte.wds(x, w)) == Nt.Made{w2, s2} : Nt.Made}) ->
  {Input.run(p, a, 1n+k, w, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w] : List<&2, Nt.Wd>}
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : List<&2, Nt.Wd>}
  +e = Nt.Ins.run(p, Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs)
  Equal.trans(Nt.Res, Input.run(p, a, 1n+k, w, s, fs), Nt.Ins.run(p, Input.code(), ls, s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, 3n, Input.code(), ls, s, fs, input.found(y, fs, linked), {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(p, Input.code(), ls, s, fs), Nt.Ins.run(p, Input.next(), ls, s, fs), e, Sr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Input.last(), Input.next(), ls, s, fs, {==}),
      Equal.trans(Nt.Res, Nt.Ins.run(p, Input.next(), ls, s, fs), Nt.Ins.run(p, Input.cell(), ls1, s, fs), e, Sr.run.let(p, Rt.Sub(Rt.L(1n), Rt.N(1n)), Input.cell(), ls, s, fs, Nt.Wd.num{k}, one.less(k, fits)),
        Sr.run.cell(p, Byte.cell(), Input.exps(), Input.again(), ls1, s, fs, Byte.wds(x, w), w2, s2,
          (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, byte) : {Nt.Wds.cons(_, Some{[w]}) == Some{Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}; {==}
            : {Nt.State.exps(s, Input.exps(), ls1) == Some{Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}), made))))

def bounds(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Bounds(k, Nt.Byte.words(By.len(bs)), a, Gc.Regs.end(r)):
  ((+live, _), (_, (_, (_, (_, (_, (room, low))))))) = ready
  +end = Gc.Regs.end(r)
  bounds.of(k, Nt.Byte.words(By.len(bs)), a, Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Sh.cell.most(y, r, Nat.add(1n+k, 1n+k), room), low,
    L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))))

def ready.live(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -z: Gc.Tree, -bs: List<&2, Word(8n)>, -a: Nat, -n: Nat, -xs: List<&2, Word(8n)>, -w: Nt.Wd, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, n, xs, w, Ss.Here{m, r, g, new, old})) -> Hp.Live(y, q, max, r, g, new, old):
  ((live, _), _) = ready
  live

def ready.words(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -z: Gc.Tree, -bs: List<&2, Word(8n)>, -a: Nat, -n: Nat, -xs: List<&2, Word(8n)>, -w: Nt.Wd, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, n, xs, w, Ss.Here{m, r, g, new, old})) -> By.words(bs, m, a):
  (_, (_, (_, (_, (_, (h, _)))))) = ready
  h

def made.state(-y: Rt.Layout, -x: Word(8n), -xs: List<&2, Word(8n)>, -w: Nt.Wd, -q: Gc.Lim, -max: Nat, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, made: Byte.made(y, x, xs, w, q, max, m, r, g, new, old)) ->
  {Nt.State.cell(Hp.State.of(m, r, g), Byte.cell(), Byte.wds(x, w)) == Nt.Made{Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))} : Nt.Made}:
  (e, _) = made
  e

# a round with the byte x, which comes after k others
def round.goes(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Input.run(p, a, 1n+By.len(rest), w, Hp.State.of(m, r, g), fs) ==
    Nt.Ins.run(p, Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+By.len(rest)}, w, Nt.Wd.num{By.len(rest)}, Byte.word(x, w, r)], Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))), fs) : Nt.Res}:
  +bs = By.Back(Con{x, rest}, xs)
  +k = By.len(rest)
  +end = Gc.Regs.end(r)
  +live = ready.live(y, q, max, fl, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)
  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)
  +bd = bounds(y, fine, q, max, fl, z, bs, a, k, xs, w, m, r, g, new, old, ready)
  round.run(p, y, fs, linked, a, k, x, w, m, r, g, Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))),
    Ft.below(k, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), pg), L.fst(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd)),
    By.byte.at(k, bs, x, m, Hp.Eng.pages(g), end, a, pg, L.snd(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd), By.back.next(rest, x, xs), ready.words(y, q, max, fl, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)),
    made.state(y, x, xs, w, q, max, m, r, g, new, old, byte.made(y, fine, q, max, fl, z, bs, a, k, x, xs, w, m, r, g, new, old, ready)))

def round.step(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Input.run(1n+p, a, 1n+By.len(rest), w, Hp.State.of(m, r, g), fs) == Input.run(p, a, By.len(rest), Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))), fs) : Nt.Res}:
  +k = By.len(rest)
  +w2 = Byte.word(x, w, r)
  +s2 = Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Input.run(1n+p, a, 1n+k, w, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Input.again(), ls, s2, fs), Input.run(p, a, k, w2, s2, fs), round.goes(1n+p, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(3n), Rt.L(4n)], ls, s2, fs, [Nt.Wd.adr{a}, Nt.Wd.num{k}, w2], {==}))

# at the end the heap is one where Rt.turn begins
def room.none(r: Gc.Regs, room: Gc.Regs.room(r, Nat.add(0n, 0n))) -> Gc.Regs.room(r, 0n):
  room

def last.begun(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ready: Ready(y, q, max, fl, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old})) ->
  Ts.Begun(y, q, max, fl, z, xs, Ss.Here{m, r, g, new, old}, w):
  (live, (hz, (hk, (hw, (_, (_, (room, _))))))) = ready
  (live, (room.none(r, room), (hz, (hw, (hk, Unit{})))))

def last.all(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ready: Ready(y, q, max, fl, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old})) ->
  Goes(y, q, max, fl, z, xs, fs, 1n, p => Input.run(p, a, 0n, w, Hp.State.of(m, r, g), fs)):
  +s = Hp.State.of(m, r, g)
  goes.step(y, q, max, fl, z, xs, fs, 0n, p => Input.run(p, a, 0n, w, s, fs), p => Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), +p => last.goes(p, y, fs, linked, a, w, m, r, g), +p => last.goes(p, y, fs, linked, a, w, m, r, g),
    last.run(0n, y, fs, linked, a, w, m, r, g), (w, (Ss.Here{m, r, g, new, old}, (last.begun(y, q, max, fl, z, a, xs, w, m, r, g, new, old, ready), (+p => {==}, +p => lt => K.lt.zero({Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs) == Nt.Res.more{} : Nt.Res}, p, lt))))))

# the types are written alike below, so that Bend compares them as they are written: they hold
# large numbers
def back.con(+x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>) -> {By.Back(rest, Con{x, xs}) == By.Back(Con{x, rest}, xs) : List<&2, Word(8n)>}:
  {==}

def ready.back(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +n: Nat, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here, ready: Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, n, ys, w, h)) ->
  Ready(y, q, max, fl, z, By.Back(rest, Con{x, xs}), a, n, ys, w, h):
  %Equal.sym(List<&2, Word(8n)>, By.Back(rest, Con{x, xs}), By.Back(Con{x, rest}, xs), back.con(x, rest, xs)) : Ready(y, q, max, fl, z, _, a, n, ys, w, h)
  ready

def goes.back(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res, g: Goes(y, q, max, fl, z, By.Back(rest, Con{x, xs}), fs, k, run)) -> Goes(y, q, max, fl, z, By.Back(Con{x, rest}, xs), fs, k, run):
  %back.con(x, rest, xs) : Goes(y, q, max, fl, z, _, fs, k, run)
  g

# the runs from the heap h
def Loop(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here) -> Type:
  Goes(y, q, max, fl, z, By.Back(rs, xs), fs, 1n+By.len(rs), p => Input.run(p, a, By.len(rs), w, Ss.Here.state(h), fs))

def loop.con(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old}), ih: Loop(y, q, max, fl, z, a, fs, rest, Con{x, xs}, Byte.word(x, w, r), Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))) ->
  Loop(y, q, max, fl, z, a, fs, Con{x, rest}, xs, w, Ss.Here{m, r, g, new, old}):
  +k = By.len(rest)
  +h2 = Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))
  goes.step(y, q, max, fl, z, By.Back(Con{x, rest}, xs), fs, 1n+k, p => Input.run(p, a, 1n+k, w, Hp.State.of(m, r, g), fs), p => Input.run(p, a, k, Byte.word(x, w, r), Ss.Here.state(h2), fs),
    +p => round.step(p, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, ready), +p => round.step(p, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    round.goes(0n, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, ready), goes.back(y, q, max, fl, z, x, rest, xs, fs, 1n+k, p => Input.run(p, a, k, Byte.word(x, w, r), Ss.Here.state(h2), fs), ih))

# the same bytes and the same number, written in another way
def ready.as(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +bs2: List<&2, Word(8n)>, +a: Nat, +n: Nat, +n2: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here, +eb: {bs == bs2 : List<&2, Word(8n)>}, +en: {n == n2 : Nat},
  ready: Ready(y, q, max, fl, z, bs, a, n, xs, w, h)) -> Ready(y, q, max, fl, z, bs2, a, n2, xs, w, h):
  %eb : Ready(y, q, max, fl, z, _, a, n2, xs, w, h)
  %en : Ready(y, q, max, fl, z, bs, a, _, xs, w, h)
  ready

# LAW: Rt.input gets to the code of Rt.turn, with one step for each byte that is left and one more
def loop(rs: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here, +ready: Ready(y, q, max, fl, z, By.Back(rs, xs), a, By.len(rs), xs, w, h)) ->
  Loop(y, q, max, fl, z, a, fs, rs, xs, w, h):
  match rs h:
    case Nil{} Ss.Here{+m, +r, +g, +new, +old}:
      last.all(y, fs, linked, q, max, fl, z, a, xs, w, m, r, g, new, old, ready.as(y, q, max, fl, z, By.Back(Nil{}, xs), xs, a, By.len(Nil{}), 0n, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready))
    case Con{+x, +rest} Ss.Here{+m, +r, +g, +new, +old}:
      +k = By.len(rest)
      +h2 = Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))
      +rd = {ready.as(y, q, max, fl, z, By.Back(Con{x, rest}, xs), By.Back(Con{x, rest}, xs), a, By.len(Con{x, rest}), 1n+k, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready) : Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})}
      loop.con(y, fine, fs, linked, q, max, fl, z, a, x, rest, xs, w, m, r, g, new, old, rd, loop(rest, y, fine, fs, linked, q, max, fl, z, a, Con{x, xs}, Byte.word(x, w, r), h2,
        ready.back(y, q, max, fl, z, a, k, x, rest, xs, Con{x, xs}, Byte.word(x, w, r), h2, round.of(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd, Ah.low.hp(y, fine, q, max, r, g, new, old, ready.live(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, m, r, g, new, old, rd)), byte.made(y, fine, q, max, fl, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd)))))
