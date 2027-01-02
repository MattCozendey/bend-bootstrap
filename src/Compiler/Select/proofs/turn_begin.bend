# selection: how a turn begins
# ============================
#
# The law begins (turn_spec.bend): Rt.run writes the bottom frame, and calls Rt.input.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_funs.bend as Fu
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./rt_kit.bend as Rk
import ./turn_spec.bend as Ts
import ./turn_free.bend as Fr
import ./turn_bytes.bend as By
import ./turn_input.bend as Ti
import ../../../Shared/shared.bend as Sd
import ./terms.bend as Te

# The bottom frame
# ----------------

def Bottom.words() -> List<&2, Nt.Wd>:
  [Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.none{}]

# the memory with it
def Bottom.put(+m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Bottom.words(), m, Rt.Bottom.frame())

# the cells lie past it
def Past(+new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  Gc.And(Hp.Spots.apart(new, Rt.Bottom.frame(), 2n), Hp.Spots.apart(old, Rt.Bottom.frame(), 2n))

def past.of(+y: Rt.Layout, r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old), low: Gc.Le(4n, Rt.Layout.start(y)), +low1: Gc.Le(4n, Rt.Layout.old(y))) -> Past(new, old):
  match r fit:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      (Hp.apart.below(new, Rt.Layout.start(y), hp, fn, Rt.Bottom.frame(), 2n, low), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, Rt.Bottom.frame(), 2n, low1))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, Rt.Bottom.frame(), 2n); Unit{} : Hp.Spots.apart(new, Rt.Bottom.frame(), 2n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, Rt.Bottom.frame(), 2n, low1))

# no flat array is there
def bottom.flat(m: List<&2, Nt.Wd>) -> {Nt.Mem.get(Bottom.put(m), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  match m:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

# the word i of it
def bottom.word(+m: List<&2, Nt.Wd>, -i: Nat) -> {Nt.Mem.get(Hp.Mem.words(2n, Bottom.put(m), Rt.Bottom.frame()), i) == Nt.Mem.get(Bottom.words(), i) : Nt.Wd}:
  %Hp.put.words(Bottom.words(), m, Rt.Bottom.frame()) : {Nt.Mem.get(Hp.Mem.words(2n, Bottom.put(m), Rt.Bottom.frame()), i) == Nt.Mem.get(_, i) : Nt.Wd}
  {==}

# The code of Rt.run
# ------------------

def Run.call() -> Nt.Ins:
  Rt.Go(Rt.Rt.input(), [Rt.L(0n), Rt.L(1n), Rt.W(Te.ctor.nil())])

def Run.next() -> Nt.Ins:
  Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 1n, Rt.W(Nt.Wd.none{}), Run.call()}

def Run.code() -> Nt.Ins:
  Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 0n, Rt.W(Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}), Run.next()}

def res.store(-m: Maybe<&2, Nt.State>, -t: Nt.State, -f: Nt.State -> Nt.Res, e: {m == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Res.state(m, f) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.State>, m, Some{t}, e) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

# a word w goes to the address 2 + i
def run.store(p: Nat, +i: Nat, +w: Nt.Wd, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.State, e: {Nt.State.store(Hp.State.of(m, r, g), Nat.add(i, Rt.Bottom.frame()), w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Ins.run(p, Nt.Ins.store{Rt.A(Rt.Bottom.frame()), i, Rt.W(w), c}, ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, c, ls, t, fs) : Nt.Res}:
  match p:
    case 0n:
      res.store(Nt.State.store(Hp.State.of(m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Nt.Ins.run(0n, c, ls, s2, fs), e)
    case 1n+(+j):
      res.store(Nt.State.store(Hp.State.of(m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Nt.Ins.run(1n+j, c, ls, s2, fs), e)

# Rt.run writes the frame and calls Rt.input with the empty list
# --------------------------------------------------------------

def Run.locals(+a: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, Nt.Wd.num{n}]

def start.goes(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.in.of(y, fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Ts.Turn.run(p, a, n, Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Run.call(), Run.locals(a, n), Hp.State.of(Bottom.put(m), r, g), fs) : Nt.Res}:
  +ls = Run.locals(a, n)
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +end = Gc.Regs.end(r)
  +four = K.p2.fst(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))
  +s = Hp.State.of(m, r, g)
  +m1 = Nt.Mem.put([hdr], m, 2n)
  +s1 = Hp.State.of(m1, r, g)
  +s2 = Hp.State.of(Bottom.put(m), r, g)
  +e = Nt.Ins.run(p, Run.call(), ls, s2, fs)
  %run.store(p, 1n, Nt.Wd.none{}, Run.call(), ls, m1, r, g, fs, s2, Hp.store(y, q, max, m1, r, g, new, old, live, 3n, Nt.Wd.none{}, K.le.lt(3n, end, four), {==})) : {Ts.Turn.run(p, a, n, s, fs) == _ : Nt.Res}
  %run.store(p, 0n, hdr, Run.next(), ls, m, r, g, fs, s1, Hp.store(y, q, max, m, r, g, new, old, live, 2n, hdr, K.le.lt(2n, end, K.le.trans(3n, 4n, end, {==}, four)), {==})) : {Ts.Turn.run(p, a, n, s, fs) == _ : Nt.Res}
  Sr.fn.run(p, Nt.Fn.rt{Rt.Rt.run()}, 2n, Run.code(), ls, s, fs, Fu.find(Rt.Runtime.funs.of(y), 24n, Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, Run.code()}, fs, linked, {==}), {==})

def start.step(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.in.of(y, fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Ts.Turn.run(1n+p, a, n, Hp.State.of(m, r, g), fs) == Ti.Input.run(p, a, n, Te.ctor.nil(), Hp.State.of(Bottom.put(m), r, g), fs) : Nt.Res}:
  +ls = Run.locals(a, n)
  +nil = {Te.ctor.nil() : Nt.Wd}
  +s2 = Hp.State.of(Bottom.put(m), r, g)
  %Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(1n), Rt.W(nil)], ls, s2, fs, [Nt.Wd.adr{a}, Nt.Wd.num{n}, nil], {==}) : {Ts.Turn.run(1n+p, a, n, Hp.State.of(m, r, g), fs) == _ : Nt.Res}
  start.goes(1n+p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n)

# The law
# -------

# the heap that Rt.input gets, for the bytes i, of which n are left: all
def start.ready(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fl: Nt.Wd, +fe: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +live: Hp.Live(y, q, max, r, g, new, old),
  hz: Ah.Holds(z, m, new, old, Gc.Regs.next(r)), words: By.words(i, m, a), room: Gc.Regs.room(r, Nat.add(Sd.Name.len(i), Sd.Name.len(i))), low: Gc.Le(Nat.add(Nt.Byte.words(Sd.Name.len(i)), a), Gc.Regs.hp(r)), four: Gc.Le(Nat.add(2n, Rt.Bottom.frame()), a), free: K.Yes(Ts.Tree.is_free(z))) ->
  Ti.Ready(y, q, max, fl, z, i, a, Sd.Name.len(i), Nil{}, Te.ctor.nil(), Ss.Here{Bottom.put(m), r, g, new, old}):
  -t3 = Gc.Le(4n, Rt.Layout.old(y))
  -t1 = Gc.Le(4n, Rt.Layout.start(y))
  +wb = Nt.Byte.words(Sd.Name.len(i))
  +m2 = Bottom.put(m)
  +ls = {(+start = Rt.Layout.start(y); +spare = Rt.Layout.spare(y); +low2 = K.p2.fst(Gc.Le(4n, start), Gc.And(Gc.Le(1n, spare), Gc.Le(spare, Rt.Layout.nursery(y))), Wr.nums(y, fine)); (low2, K.le.trans(4n, start, Rt.Layout.old(y), low2, K.le.add(start, Rt.Layout.nursery(y))))) : Gc.And(t1, t3)}
  +stay = {\{Tuple: n => o => (Wr.same.put(new, m, Bottom.words(), Rt.Bottom.frame(), n), Wr.same.put(old, m, Bottom.words(), Rt.Bottom.frame(), o)); \{}} : @past2: Past(new, old) -> Fr.Stay(new, old, m, Bottom.put(m))}(past.of(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), K.p2.fst(t1, t3, ls), K.p2.snd(t1, t3, ls)))
  ((live, (%fe : {Nt.Mem.get(m2, Nt.Flat.at()) == _ : Nt.Wd}; bottom.flat(m))), (Fr.stays(z, new, old, m, m2, stay, bottom.flat(m), free, Gc.Regs.next(r), hz), ((+m22 = Bottom.put(m); -t2 = Nt.Mem.get(m22, 2n); +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}; +e0 = {bottom.word(m, 0n) : {t2 == hdr : Nt.Wd}}; +e1 = {bottom.word(m, 1n) : {Nt.Mem.get(m22, 3n) == Nt.Wd.none{} : Nt.Wd}}; Inl{Hk.cell.out(Nt.Cell.frame{}, False{}, Re.Pair.trees(Gc.Tree.leaf{hdr}, Gc.Tree.leaf{Nt.Wd.none{}}), m22, new, old, Rt.Bottom.frame(), False{}, ((%Equal.sym(Nt.Wd, t2, hdr, e0) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Op.size.of(Nt.Cell.frame{}, t2) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}), ({==}, Inr{Inr{({==}, ({==}, ({==}, (Equal.sym(Nt.Wd, t2, hdr, e0), ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m22, 3n), Nt.Wd.none{}, e1), ({==}, Unit{})))))))}})))}), (Inl{({==}, {==})}, ({==},
    (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(wb, m2, a), Hp.Mem.words(wb, m, a), Nt.Bytes.words(i), M.put.high(Bottom.words(), wb, m, Rt.Bottom.frame(), a, four), words), (room, low)))))))

# Rt.input takes the bytes i from the last to the first
def loop.all(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.in.of(y, fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +w: Nt.Wd, +h: Ss.Here, ready: Ti.Ready(y, q, max, fl, z, i, a, Sd.Name.len(i), Nil{}, w, h)) ->
  Ti.Goes(y, q, max, fl, z, i, fs, 1n+Sd.Name.len(i), p => Ti.Input.run(p, a, Sd.Name.len(i), w, Ss.Here.state(h), fs)):
  -t1 = Sd.Name.rev(Sd.Name.rev(i, Nil{}), Nil{})
  +rs = Sd.Name.rev(i, Nil{})
  +e = {(%K.app.nil(Word(8n), i) : {t1 == _ : List<&2, Word(8n)>}; By.back.back(i, Nil{}, Nil{})) : {t1 == i : List<&2, Word(8n)>}}
  +l = Equal.trans(Nat, Sd.Name.len(rs), Nat.add(Sd.Name.len(i), 0n), Sd.Name.len(i), By.back.len(i, Nil{}), K.add.zero(Sd.Name.len(i)))
  +r0 = {(%Equal.sym(Nat, Sd.Name.len(rs), Sd.Name.len(i), l) : Ti.Ready(y, q, max, fl, z, i, a, _, Nil{}, w, h); ready) : Ti.Ready(y, q, max, fl, z, i, a, Sd.Name.len(rs), Nil{}, w, h)}
  +r1 = {(%Equal.sym(List<&2, Word(8n)>, Sd.Name.rev(rs, Nil{}), i, e) : Ti.Ready(y, q, max, fl, z, _, a, Sd.Name.len(rs), Nil{}, w, h); r0) : Ti.Ready(y, q, max, fl, z, Sd.Name.rev(rs, Nil{}), a, Sd.Name.len(rs), Nil{}, w, h)}
  %l : Ti.Goes(y, q, max, fl, z, i, fs, 1n+_, p => Ti.Input.run(p, a, _, w, Ss.Here.state(h), fs))
  %e : Ti.Goes(y, q, max, fl, z, _, fs, 1n+Sd.Name.len(rs), p => Ti.Input.run(p, a, Sd.Name.len(rs), w, Ss.Here.state(h), fs))
  Ti.loop(rs, y, fine, fs, linked, q, max, fl, z, a, Nil{}, w, h, r1)

def Ts.begins(y, fine, fs, linked, q, max, m, r, g, new, old, z, i, a, ws, fl, fe, input, free):
  (+live, (hz, (_, (words, (room, (low, (_, four))))))) = input
  +n = Sd.Name.len(i)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  Ti.goes.step(y, q, max, fl, z, i, fs, 1n+n, p => Ts.Turn.run(p, a, n, Hp.State.of(m, r, g), fs), p => Ti.Input.run(p, a, n, nil, Hp.State.of(Bottom.put(m), r, g), fs), +p => start.step(p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    p => start.step(p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n), start.goes(0n, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    loop.all(y, fine, fs, linked, q, max, fl, z, i, a, nil, Ss.Here{Bottom.put(m), r, g, new, old}, start.ready(y, fine, q, max, m, r, g, new, old, fl, fe, z, i, a, live, hz, words, room, low, four, free)))
