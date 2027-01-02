# selection: Rt.input makes the list of the bytes
# ===============================================
#
# Each round takes the last byte that is left and puts it in front of the list. The heap may
# change by new cells only, which lie past the bytes.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_funs.bend as Fu
import ../../Runtime/proofs/gc_input.bend as In
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./rt_kit.bend as Rk
import ./turn_spec.bend as Ts
import ./turn_bytes.bend as By
import ../../../Shared/proofs/split.bend as Sz

# Runs in parts
# -------------

# the run of n steps, for each n, gets to the code of Rt.turn after k steps
def Goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Ts.Begun(y, q, max, fl, z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {run(Nat.add(k, p)) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}), u => (@+p: Nat -> Gc.Lt(p, k) -> {run(p) == Nt.Res.more{} : Nt.Res})>>>>

# one step before
def goes.step(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res, -run2: Nat -> Nt.Res, one: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}), two: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}),
  none: {run(0n) == Nt.Res.more{} : Nt.Res}, g: Goes(y, q, max, fl, z, i, fs, k, run2)) -> Goes(y, q, max, fl, z, i, fs, 1n+k, run):
  (+w, (+h, (b, (goes, less)))) = g
  (w, (h, (b, (+p => Equal.trans(Nt.Res, run(1n+Nat.add(k, p)), run2(Nat.add(k, p)), Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs), one(Nat.add(k, p)), goes(p)),
    +p => lt => Sz.nat(p, p2 => @one2: (@+p2: Nat -> {run(1n+p2) == run2(p2) : Nt.Res}) -> @less2: (@+p2: Nat -> Gc.Lt(p2, k) -> {run2(p2) == Nt.Res.more{} : Nt.Res}) -> @lt2: Gc.Lt(p2, 1n+k) -> {run(p2) == Nt.Res.more{} : Nt.Res}, one2 => less2 => lt2 => none, +j => one2 => less2 => lt2 => Equal.trans(Nt.Res, run(1n+j), run2(j), Nt.Res.more{}, one2(j), less2(j, lt2)))(two)(less)(lt)))))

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
      Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code(), [w], s, fs, Fu.find(Rt.Runtime.funs.of(y), 26n, Nt.Fun{Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code()}, fs, linked, {==}), {==})))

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
  Nt.Wd.ptr{Byte.cell(), Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), Gc.Regs.hp(r), True{}}

# room for one cell more
def room.two(r: Gc.Regs, +k: Nat, room: Gc.Regs.room(r, Nat.add(1n+k, 1n+k))) -> Gc.Regs.room(r, Nat.add(2n, Nat.add(k, k))):
  %K.add.succ(k, k) : Gc.Regs.room(r, 1n+_)
  room

def byte.made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Ah.Cell.made(y, q, max, m, r, g, new, old, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs)):
  ((live, _), (_, (_, (hw, (_, (_, (room, _))))))) = ready
  Ah.cell(y, fine, q, max, m, r, g, new, old, live, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs), (Inl{({==}, {==})}, (hw, Unit{})), ({==}, ({==}, {==})), Sh.cell.most(y, r, 2n, Sh.room.sum(r, 2n, Nat.add(k, k), room.two(r, k, room))))

# the run of a round
# ------------------

# all numbers of a round are below the end of the memory
def Bounds(+k: Nat, +wb: Nat, +a: Nat, +end: Nat) -> Data:
  Gc.And(Gc.Le(k, end), Gc.Le(Nat.add(wb, a), end))

# one byte less
def one.less(+k: Nat, fits: {Nt.Nat.fits(k) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+k}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  +e = K.sub.zero(k)
  +h = {(%Equal.sym(Nat, Nat.sub(k, 0n), k, e) : {Nt.Nat.fits(_) == True{} : Bool}; fits) : {Nt.Nat.fits(Nat.sub(k, 0n)) == True{} : Bool}}
  %e : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+k}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+k, 1n, K.le.of_zero(k), h)

def ready.live(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -z: Gc.Tree, -bs: List<&2, Word(8n)>, -a: Nat, -n: Nat, -xs: List<&2, Word(8n)>, -w: Nt.Wd, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  ready: Ready(y, q, max, fl, z, bs, a, n, xs, w, Ss.Here{m, r, g, new, old})) -> Hp.Live(y, q, max, r, g, new, old):
  ((live, _), _) = ready
  live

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
  +bd = {\{Tuple: \{Tuple: +live2 => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: +room => low => (+end2 = Gc.Regs.end(r); +env = {[k, Nt.Byte.words(By.len(bs)), a, Gc.Regs.hp(r), Hp.Regs.most(y, r), end2] : List<&2, Nat>}; +one = {L.P{L.C{1n}, L.V{0n}} : L.E}; +f1 = {L.F{L.P{L.P{one, one}, L.V{3n}}, L.V{4n}} : L.Hy}; +f2 = {L.F{L.V{4n}, L.V{5n}} : L.Hy}; (L.le(env, [f1, f2], L.V{0n}, L.V{5n}, (Sh.cell.most(y, r, Nat.add(1n+k, 1n+k), room), (K.p2.snd(Gc.Le(4n, end2), Gc.Le(Hp.Regs.most(y, r), end2), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live2))), {==}))), L.le(env, [f1, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, f2], L.P{L.V{1n}, L.V{2n}}, L.V{5n}, (Sh.cell.most(y, r, Nat.add(1n+k, 1n+k), room), (low, (K.p2.snd(Gc.Le(4n, end2), Gc.Le(Hp.Regs.most(y, r), end2), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live2))), {==})))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ready2: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old}) -> Bounds(k, Nt.Byte.words(By.len(bs)), a, Gc.Regs.end(r))}(ready)
  +s = Hp.State.of(m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w] : List<&2, Nt.Wd>}
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : List<&2, Nt.Wd>}
  +e = Nt.Ins.run(p, Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, Byte.word(x, w, r)], Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))), fs)
  Equal.trans(Nt.Res, Input.run(p, a, 1n+k, w, s, fs), Nt.Ins.run(p, Input.code(), ls, s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, 3n, Input.code(), ls, s, fs, input.found(y, fs, linked), {==}), Equal.trans(Nt.Res, Nt.Ins.run(p, Input.code(), ls, s, fs), Nt.Ins.run(p, Input.next(), ls, s, fs), e, Sr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Input.last(), Input.next(), ls, s, fs, {==}), Equal.trans(Nt.Res, Nt.Ins.run(p, Input.next(), ls, s, fs), Nt.Ins.run(p, Input.cell(), ls1, s, fs), e, Sr.run.let(p, Rt.Sub(Rt.L(1n), Rt.N(1n)), Input.cell(), ls, s, fs, Nt.Wd.num{k}, one.less(k, Ft.below(k, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), pg), K.p2.fst(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd)))), Sr.run.cell(p, Byte.cell(), Input.exps(), Input.again(), ls1, s, fs, Byte.wds(x, w), Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))), (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, By.byte.at(k, bs, x, m, Hp.Eng.pages(g), end, a, pg, K.p2.snd(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd), By.back.next(rest, x, xs), {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: h => _ => h; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ready3: Ready(y, q, max, fl, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old}) -> By.words(bs, m, a)}(ready))) : {Nt.Wds.cons(_, Some{[w]}) == Some{Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}; {==} : {Nt.State.exps(s, Input.exps(), ls1) == Some{Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}), {\{Tuple: e2 => _ => e2; \{}} : @made2: Ah.Cell.made(y, q, max, m, r, g, new, old, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs)) -> {Nt.State.cell(Hp.State.of(m, r, g), Byte.cell(), Byte.wds(x, w)) == Nt.Made{Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))} : Nt.Made}}(byte.made(y, fine, q, max, fl, z, bs, a, k, x, xs, w, m, r, g, new, old, ready))))))

def round.step(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(y, q, max, fl, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Input.run(1n+p, a, 1n+By.len(rest), w, Hp.State.of(m, r, g), fs) == Input.run(p, a, By.len(rest), Byte.word(x, w, r), Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))), fs) : Nt.Res}:
  +k = By.len(rest)
  +w2 = Byte.word(x, w, r)
  +s2 = Ss.Here.state(Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Input.run(1n+p, a, 1n+k, w, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Input.again(), ls, s2, fs), Input.run(p, a, k, w2, s2, fs), round.goes(1n+p, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(3n), Rt.L(4n)], ls, s2, fs, [Nt.Wd.adr{a}, Nt.Wd.num{k}, w2], {==}))

# the types are written alike below, so that Bend compares them as they are written: they hold
# large numbers
def back.con(+x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>) -> {By.Back(rest, Con{x, xs}) == By.Back(Con{x, rest}, xs) : List<&2, Word(8n)>}:
  {==}

# the runs from the heap h
def Loop(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here) -> Type:
  Goes(y, q, max, fl, z, By.Back(rs, xs), fs, 1n+By.len(rs), p => Input.run(p, a, By.len(rs), w, Ss.Here.state(h), fs))

# the same bytes and the same number, written in another way
def ready.as(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +bs2: List<&2, Word(8n)>, +a: Nat, +n: Nat, +n2: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here, +eb: {bs == bs2 : List<&2, Word(8n)>}, +en: {n == n2 : Nat},
  ready: Ready(y, q, max, fl, z, bs, a, n, xs, w, h)) -> Ready(y, q, max, fl, z, bs2, a, n2, xs, w, h):
  %eb : Ready(y, q, max, fl, z, _, a, n2, xs, w, h)
  %en : Ready(y, q, max, fl, z, bs, a, _, xs, w, h)
  ready

# LAW: Rt.input gets to the code of Rt.turn, with one step for each byte that is left and one more
def loop(+rs: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here, +ready: Ready(y, q, max, fl, z, By.Back(rs, xs), a, By.len(rs), xs, w, h)) ->
  Loop(y, q, max, fl, z, a, fs, rs, xs, w, h):
  match rs h:
    case Nil{} Ss.Here{+m, +r, +g, +new, +old}:
      +s = Hp.State.of(m, r, g)
      goes.step(y, q, max, fl, z, xs, fs, 0n, p => Input.run(p, a, 0n, w, s, fs), p => Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), +p => last.goes(p, y, fs, linked, a, w, m, r, g), +p => last.goes(p, y, fs, linked, a, w, m, r, g), last.run(0n, y, fs, linked, a, w, m, r, g), (w, (Ss.Here{m, r, g, new, old}, ({\{Tuple: live => \{Tuple: hz2 => \{Tuple: hk2 => \{Tuple: hw => \{Tuple: _ => \{Tuple: _ => \{Tuple: room2 => _ => (live, (room2, (hz2, (hw, (hk2, Unit{}))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ready22: Ready(y, q, max, fl, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old}) -> Ts.Begun(y, q, max, fl, z, xs, Ss.Here{m, r, g, new, old}, w)}(ready.as(y, q, max, fl, z, By.Back(rs, xs), xs, a, By.len(rs), 0n, xs, w, h, {==}, {==}, ready)), (+p => {==}, +p => lt => K.lt.zero({Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs) == Nt.Res.more{} : Nt.Res}, p, lt))))))
    case Con{+x, +rest} Ss.Here{+m, +r, +g, +new, +old}:
      +k = By.len(rest)
      +h2 = Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))
      +rd = {ready.as(y, q, max, fl, z, By.Back(rs, xs), By.Back(rs, xs), a, By.len(rs), 1n+k, xs, w, h, {==}, {==}, ready) : Ready(y, q, max, fl, z, By.Back(rs, xs), a, 1n+k, xs, w, h)}
      +k2 = By.len(rest)
      +h22 = Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w))
      goes.step(y, q, max, fl, z, By.Back(Con{x, rest}, xs), fs, 1n+k2, p2 => Input.run(p2, a, 1n+k2, w, Hp.State.of(m, r, g), fs), p2 => Input.run(p2, a, k2, Byte.word(x, w, r), Ss.Here.state(h22), fs), +p2 => round.step(p2, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, rd), +p2 => round.step(p2, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, rd), round.goes(0n, y, fine, fs, linked, q, max, fl, z, a, rest, x, xs, w, m, r, g, new, old, rd), (%back.con(x, rest, xs) : Goes(y, q, max, fl, z, _, fs, 1n+k2, p2 => Input.run(p2, a, k2, Byte.word(x, w, r), Ss.Here.state(h22), fs)); loop(rest, y, fine, fs, linked, q, max, fl, z, a, Con{x, xs}, Byte.word(x, w, r), h2, (%Equal.sym(List<&2, Word(8n)>, By.Back(rest, Con{x, xs}), By.Back(Con{x, rest}, xs), back.con(x, rest, xs)) : Ready(y, q, max, fl, z, _, a, k, Con{x, xs}, Byte.word(x, w, r), h2); {\{Tuple: \{Tuple: _ => fe => \{Tuple: +hz => \{Tuple: +hk => \{Tuple: _ => \{Tuple: +dw => \{Tuple: +words => \{Tuple: +room => low => \{Tuple: _ => \{Tuple: live2 => \{Tuple: +keeps => holds => (+hp = Gc.Regs.hp(r); +ws = Byte.wds(x, w); +n = List.length(&2, Nt.Wd, ws); +small = Hp.Regs.is_small(y, r); +m2 = Nt.Mem.put(ws, m, hp); +r2 = Hp.Regs.at(r, Nat.add(n, hp)); +new2 = Hp.New.add(small, Gc.Spot{hp, n}, new); +old2 = Hp.Old.add(small, Gc.Spot{hp, n}, old); +wb = Nt.Byte.words(By.len(By.Back(rs, xs))); +le = {low : Gc.Le(Nat.add(wb, a), hp)}; ((live2, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, M.get.low(ws, m, hp, Nt.Flat.at(), K.le.trans(2n, 4n, hp, {==}, Ah.low.hp(y, fine, q, max, r, g, new, old, ready.live(y, q, max, fl, z, By.Back(rs, xs), a, 1n+k, xs, w, m, r, g, new, old, rd)))), fe)), ((%Equal.sym(Nt.Wd, Gc.Regs.next(r2), Gc.Regs.next(r), In.next.at(r, Nat.add(n, hp))) : Ah.Holds(z, m2, new2, old2, _); Ah.keep(z, m, new, old, m2, new2, old2, keeps, Gc.Regs.next(r), hz) : Ah.Holds(z, m2, new2, old2, Gc.Regs.next(r2))), (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, m2, new2, old2, keeps, Ts.Turn.frame(), hk), ((%{(%Equal.sym(Bool, Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), True{}, data.word(x, w, dw)) : {Gc.Tree.cell{Byte.cell(), _, Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}; %bytes.data(Con{x, xs}) : {Gc.Tree.cell{Byte.cell(), _, Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}; {==}) : {Gc.Tree.cell{Byte.cell(), Nt.Cell.is_data(Byte.cell(), Byte.wds(x, w)), Byte.trees(x, xs)} == Re.Tree.of(Fs.Bytes.val(Con{x, xs})) : Gc.Tree}} : Ah.Holds(_, m2, new2, old2, Byte.word(x, w, r)); holds : Ah.Holds(Re.Tree.of(Fs.Bytes.val(Con{x, xs})), m2, new2, old2, Byte.word(x, w, r))), (data.word(x, w, dw), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(wb, m2, a), Hp.Mem.words(wb, m, a), Nt.Bytes.words(By.Back(rs, xs)), M.put.low(ws, wb, m, hp, a, le), words), (Sh.room.at(r, r2, 2n, Nat.add(k, k), Nat.add(2n, hp), {==}, K.le.refl(Nat.add(2n, hp)), room.two(r, k, room)), (%Equal.sym(Nat, Gc.Regs.hp(r2), Nat.add(n, hp), Rk.at.hp(r, Nat.add(n, hp))) : Gc.Le(Nat.add(wb, a), _); K.le.trans(Nat.add(wb, a), hp, Nat.add(2n, hp), le, Sh.le.up(2n, hp)) : Gc.Le(Nat.add(wb, a), Gc.Regs.hp(r2))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ready2: Ready(y, q, max, fl, z, By.Back(rs, xs), a, 1n+k, xs, w, Ss.Here{m, r, g, new, old}) -> @made2: Ah.Cell.made(y, q, max, m, r, g, new, old, Byte.cell(), Byte.wds(x, w), Byte.trees(x, xs)) -> Ready(y, q, max, fl, z, By.Back(rs, xs), a, k, Con{x, xs}, Byte.word(x, w, r), Sh.Here.made(y, m, r, g, new, old, Byte.wds(x, w)))}(rd, byte.made(y, fine, q, max, fl, z, By.Back(rs, xs), a, k, x, xs, w, m, r, g, new, old, rd))))))
