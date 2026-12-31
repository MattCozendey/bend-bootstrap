# roles: the function that a role has for Rt.collect
# ==================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck

def Ws() -> Data:
  List<&2, Nt.Wd>

# The first call
# --------------

# v: what the function gives when there is no more memory; c: what it does with the address
def Code.first(+j: Nat, +n: Nat, +v: Nt.Wd, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Co.Roots.size(n)], Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), c)}

def cons.one(-a: Maybe<&2, Nt.Wd>, -x: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.cons(a, Some{Nil{}}) == Some{[x]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Some{Nil{}}) == Some{[x]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def first.none(+q: Nat, +j: Nat, +n: Nat, +v: Nt.Wd, +c: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +k: Nat, +es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, t: Nt.State,
  run: {Rs.Reserve(q, k, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> D.Does(Code.first(j, n, v, c), q, ls, Cr.St(m, r, g), fs, Nt.Res.ret{v, t}):
  match t run:
    case Nt.State{+m2, +gs, +pages, +max, +oks} run:
      ([Nt.Wd.num{k}], (Nt.Wd.none{}, (Nt.State{m2, gs, pages, max, oks}, (cons.one(Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls), Nt.Wd.num{k}, es), (run,
        Inl{(Cd.test.get(Nt.Test.none{}, Nt.Wds.get(Nt.Wds.snoc(ls, Nt.Wd.none{}), j), Nt.Wd.none{}, True{}, (%el : Cm.Is(Nt.Wds.snoc(ls, Nt.Wd.none{}), _, Nt.Wd.none{}); Cm.is.last(ls, Nt.Wd.none{})), {==}), (v, ({==}, {==})))})))))

def first.goes(+q: Nat, +j: Nat, +n: Nat, +v: Nt.Wd, +c: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +res: Nt.Res, +k: Nat, +es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +top: Nat, +r1: Sp.Regs, +h: Hp.Eng,
  run: {Rs.Reserve(q, k, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Cr.St(m, r1, h)} : Nt.Res}, rest: D.Does(c, q, Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Cr.St(m, r1, h), fs, res)) -> D.Does(Code.first(j, n, v, c), q, ls, Cr.St(m, r, g), fs, res):
  ([Nt.Wd.num{k}], (Nt.Wd.adr{top}, (Cr.St(m, r1, h), (cons.one(Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls), Nt.Wd.num{k}, es), (run,
    Inr{(Cd.test.get(Nt.Test.none{}, Nt.Wds.get(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), j), Nt.Wd.adr{top}, False{}, (%el : Cm.Is(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), _, Nt.Wd.adr{top}); Cm.is.last(ls, Nt.Wd.adr{top})), {==}), rest)})))))

# The function
# ------------

def Room(+e: Nat, +n: Nat) -> Nt.Exp:
  Co.More.room(e, Rt.L(n))

def Code.save(+n: Nat, +s: Ss.Slots, +e: Nat, +c: Nt.Ins) -> Nt.Ins:
  Rt.Ins.save(n, Rt.L(2n+n), 0n, Cm.Code(False{}, 2n+n, n, s, Room(e, n), Nt.Status.memory(), c))

# what Fun.collect does after its first part; e: how many words more than the function asks for
def Code(+n: Nat, +s: Ss.Slots, +e: Nat, +c: Nt.Ins) -> Nt.Ins:
  Code.first(2n+n, n, Nt.Status.memory(), Code.save(n, s, e, c))


def room.at(e: Nat, +n: Nat, +a: Nat, +f: {Nt.Nat.fits(Nat.add(e, a)) == True{} : Bool}, t: Nt.State, +ls: Ws(), +at: Cm.Is(ls, n, Nt.Wd.num{a})) -> {Nt.State.exp(t, Room(e, n), ls) == Some{Nt.Wd.num{Nat.add(e, a)}} : Maybe<&2, Nt.Wd>}:
  match e f t:
    case 0n _ Nt.State{_, _, _, _, _}:
      at
    case 1n+(+p) f Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, n), Some{Nt.Wd.num{a}}, at) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n+p}}) == Some{Nt.Wd.num{1n+Nat.add(p, a)}} : Maybe<&2, Nt.Wd>}
      O.add(a, 1n+p, f)

# the locals: the words of the function, what it asks for, its header, and what the code adds
def Ls(+ws: Ws(), +a: Nat, +f: Nt.Fn, +top: Nat) -> Ws():
  Cd.Ls(ws, a, f, [Nt.Wd.adr{top}])

def Ls.on(+ws: Ws(), +a: Nat, +f: Nt.Fn, +top: Nat, +b: Nat) -> Ws():
  Nt.Wds.snoc(Cm.Ls2(Ls(ws, a, f, top), Nt.Wd.adr{b}), Nt.Wd.num{0n})

def len.three(ws: Ws(), +x: Nt.Wd, +y: Nt.Wd, +z: Nt.Wd) -> {Nv.Wds.length(Lo.app(ws, [x, y, z])) == 3n+Nv.Wds.length(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(Lo.app(rest, [x, y, z])), 3n+Nv.Wds.length(rest), len.three(rest, x, y, z))

# the run ends with a result of which P holds
def Ends(-P: Nt.Res -> Data, +c: Nt.Ins, +q: Nat, +ls: Ws(), +t: Nt.State, +fs: Cr.Fs()) -> Data:
  Hp.Ex(Nt.Res, res => Sp.And(D.Does(c, q, ls, t, fs, res), P(res)))

# the old space is below the end of the memory
def old.end(+y: Rt.Layout, r: Sp.Regs, -new: Ch.Spots(), +old: Ch.Spots(), h: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(Rt.Layout.old(y), Sp.Regs.end(r)):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, te}}}}}:
      K.le.trans(Rt.Layout.old(y), top, end, Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo), te)
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inr{Tuple{ol, Tuple{_, Tuple{_, Tuple{_, te}}}}}:
      K.le.trans(Rt.Layout.old(y), lim, end, ol, K.le.trans(lim, Nat.add(Rt.Layout.spare(y), lim), end, L.le.up(Rt.Layout.spare(y), lim), te))

def size.fits(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +few: Gc.Few(Ck.Lq(), Sp.Tree.count(Ch.Roots(xs, z, vs)))) -> {Nt.Nat.fits(Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs))) == True{} : Bool}:
  Ft.fits.le(Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), Gc.Many(), (%Ck.size.eq(xs, z, vs) : Sp.Le(_, U32.to_nat(Gc.Many())); few))

# the number of roots, before the collection
def size.first(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat, +ls: Ws(), +n: Nat, +u: Nat, heap: Ck.Heap(y, r, g, new, old, k), sl: Ck.Slots(y, s, m, u), +fz: {Nt.Nat.fits(Cm.Size(n, u)) == True{} : Bool}) ->
  {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{Cm.Size(n, u)}} : Maybe<&2, Nt.Wd>}:
  (_, (fit, (+pg, (ok, _)))) = heap
  (us, (l32, vt)) = sl
  +v = Ss.Slots.values(s)
  +end = Sp.Regs.end(r)
  Cm.size.exp(m, r, g, ls, n, u, end, (pg, En.cap.of(g, end, ok, pg)), K.le.trans(32n, Rt.Layout.start(y), end, K.le.trans(32n, v, Rt.Layout.start(y), l32, K.le.trans(v, Nat.add(u, v), Rt.Layout.start(y), L.le.up(u, v), vt)),
    K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), end, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), old.end(y, r, new, old, fit))), us, fz)

# there is no more memory
def Stopped(+y: Rt.Layout, +g: Hp.Eng, +t: Nt.State) -> Data:
  Hp.Ex(Hp.Eng, h => Sp.And({Rs.State.eng(t) == h : Hp.Eng}, Sp.And(En.Grown(g, h), En.Stopped(y, g, h))))

def Full(-P: Nt.Res -> Data, +y: Rt.Layout, +g: Hp.Eng, +v: Nt.Wd) -> Type:
  @+t: Nt.State -> Stopped(y, g, t) -> P(Nt.Res.ret{v, t})

# the code c goes on with the n words at b
def Goes(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +q: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +a: Nat, +ls: Ws(), +c: Nt.Ins) -> Type:
  @+top: Nat -> @+b: Nat -> @+m3: Ws() -> @+r: Sp.Regs -> @+h: Hp.Eng -> @+w: Nt.Wd -> @+end: Nat -> Cr.Ends(h, end) -> Sp.Le(Nat.add(Sp.Tree.count(xs), b), end) -> Ck.New(y, s, m, g, xs, z, vs, ds, a, m3, r, h, w, b) ->
    Ends(P, c, q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Nt.Wd.adr{b}), Nt.Wd.num{0n}), Cr.St(m3, Hp.Regs.keep(r, w), h), fs)

# Both functions of a role
# ------------------------

# the steps of the copies
def fine.of(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +g: Hp.Eng, +u: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +much: Ti.Much(g, k), +l32: Sp.Le(32n, Ss.Slots.values(s)), +ue: Sp.Le(u, end)) -> Cm.Fine(4n+k, fs, s, u):
  +p = Nat.mul(Hp.Eng.max(g), Nt.Page.words())
  +en = {Ti.enough.much(g, k, much) : Sp.Le(4n+p, k)}
  (Gc.copy(y, fs, core), (l32, K.le.trans(1n+u, 1n+p, 4n+k, K.le.trans(u, end, p, ue, Rm.end.most(g, end, ok, pg)), K.le.trans(1n+p, 4n+p, 4n+k, L.le.up(3n, 1n+p), K.le.trans(4n+p, k, 4n+k, en, L.le.up(4n, k))))))

# how the code d puts the n words at the address: then the rest of the code runs
def Puts(+plain: Bool, +q: Nat, +j: Nat, +n: Nat, +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +ls: Ws(), +m: Ws(), +ws: Ws(), +fs: Cr.Fs()) -> Type:
  @+top: Nat -> @+r: Sp.Regs -> @+h: Hp.Eng -> @+end: Nat -> @+res: Nt.Res -> Cr.Ends(h, end) -> Sp.Le(Nat.add(n, top), end) -> Sp.Le(2n, top) ->
    D.Does(Cm.Code(plain, j, n, s, room, v, c), q, Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Cr.St(Nt.Mem.put(ws, m, top), r, h), fs, res) -> D.Does(d, q, Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Cr.St(m, r, h), fs, res)

# the word that the expression room gives
def Rooms(+room: Nt.Exp, +a: Nat, +ls: Ws()) -> Type:
  @+t: Nt.State -> @+top: Nat -> {Nt.State.exp(t, room, Cm.Ls1(Nt.Wds.snoc(ls, Nt.Wd.adr{top}))) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}

def past.slots(+s: Ss.Slots, +u: Nat, +a: Nat, +l32: Sp.Le(32n, Ss.Slots.values(s)), +h: Sp.Le(Nat.add(u, Ss.Slots.values(s)), a)) -> Sp.Le(32n, a):
  K.le.trans(32n, Ss.Slots.values(s), a, l32, K.le.trans(Ss.Slots.values(s), Nat.add(u, Ss.Slots.values(s)), a, L.le.up(u, Ss.Slots.values(s)), h))

def len.next(+ls: Ws(), +x: Nt.Wd, +j: Nat, +e: {Nv.Wds.length(ls) == j : Nat}) -> {Nv.Wds.length(Nt.Wds.snoc(ls, x)) == 1n+j : Nat}:
  Equal.trans(Nat, Nv.Wds.length(Nt.Wds.snoc(ls, x)), 1n+Nv.Wds.length(ls), 1n+j, Cm.len.snoc(ls, x), Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(ls), j, e))

def is.next(+ls: Ws(), +x: Nt.Wd, +j: Nat, +e: {Nv.Wds.length(ls) == j : Nat}) -> Cm.Is(Nt.Wds.snoc(ls, x), j, x):
  %e : Cm.Is(Nt.Wds.snoc(ls, x), _, x)
  Cm.is.last(ls, x)

# from the first call to the second one, which gives w in the state t
def two.does(+plain: Bool, +q: Nat, +j: Nat, +n: Nat, +pf: Cm.At.fine(plain, n), +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ws: Ws(), +fs: Cr.Fs(), +res: Nt.Res, +u: Nat, +fine: Cm.Fine(q, fs, s, u), +a: Nat,
  +us: T.Used(m, u), +l32: Sp.Le(32n, Ss.Slots.values(s)), +es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{Cm.Size(n, u)}} : Maybe<&2, Nt.Wd>}, puts: Puts(plain, q, j, n, s, room, v, c, d, ls, m, ws, fs), rooms: Rooms(room, a, ls),
  +top: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +ends: Cr.Ends(h, end), +pl: Cm.Placed(s, n, u, top, end), run1: {Rs.Reserve(q, Cm.Size(n, u), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Cr.St(m, r1, h)} : Nt.Res}, +w: Nt.Wd, +t: Nt.State,
  run2: {Ti.Tidy(q, top, Cm.Size(n, u), a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), n, top, Ss.Slots.values(s), u), r1, h), fs) == Nt.Res.ret{w, t} : Nt.Res}, rest: D.Does(Cm.Code.found(plain, j, n, s, v, c), q, Cm.Ls2(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), w), t, fs, res)) ->
  D.Does(Code.first(j, n, v, d), q, ls, Cr.St(m, r, g), fs, res):
  +vt = L.fst(Sp.Le(Nat.add(u, Ss.Slots.values(s)), top), Sp.Le(Nat.add(Cm.Size(n, u), top), end), pl)
  +te = L.snd(Sp.Le(Nat.add(u, Ss.Slots.values(s)), top), Sp.Le(Nat.add(Cm.Size(n, u), top), end), pl)
  +lt = past.slots(s, u, top, l32, vt)
  +l1 = Nt.Wds.snoc(ls, Nt.Wd.adr{top})
  +m1 = Nt.Mem.put(ws, m, top)
  first.goes(q, j, n, v, d, ls, el, m, r, g, fs, res, Cm.Size(n, u), es, top, r1, h, run1,
    puts(top, r1, h, end, res, ends, Cm.placed.first(n, u, top, end, te), K.le.trans(2n, 32n, top, {==}, lt),
      Cm.save.does(plain, q, j, n, pf, s, room, v, c, l1, m1, r1, h, fs, res, u, fine, a, top, end, ends, pl, Equal.trans(Nt.Wd, Nt.Mem.get(m1, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{u}, M.get.low(ws, m, top, 31n, lt), us), is.next(ls, Nt.Wd.adr{top}, j, el),
        rooms(Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), n, top, Ss.Slots.values(s), u), r1, h), top), w, t, run2, rest)))

def goes.on(-P: Nt.Res -> Data, +plain: Bool, +q: Nat, +j: Nat, +n: Nat, +pf: Cm.At.fine(plain, n), +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ws: Ws(), +fs: Cr.Fs(), +u: Nat, +fine: Cm.Fine(q, fs, s, u), +a: Nat,
  +us: T.Used(m, u), +l32: Sp.Le(32n, Ss.Slots.values(s)), +es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(n), ls) == Some{Nt.Wd.num{Cm.Size(n, u)}} : Maybe<&2, Nt.Wd>}, puts: Puts(plain, q, j, n, s, room, v, c, d, ls, m, ws, fs), rooms: Rooms(room, a, ls),
  +top: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +ends: Cr.Ends(h, end), +pl: Cm.Placed(s, n, u, top, end), run1: {Rs.Reserve(q, Cm.Size(n, u), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Cr.St(m, r1, h)} : Nt.Res}, +b: Nat, +m2: Ws(), +rg: Sp.Regs, +h2: Hp.Eng, +end2: Nat, +ends2: Cr.Ends(h2, end2), +pl2: Cm.Placed(s, n, u, b, end2), +us2: T.Used(m2, u),
  run2: {Ti.Tidy(q, top, Cm.Size(n, u), a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), n, top, Ss.Slots.values(s), u), r1, h), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m2, rg, h2)} : Nt.Res},
  rest: Ends(P, c, q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Nt.Wd.adr{b}), Nt.Wd.num{0n}), Cr.St(Cr.Loaded(m2, Nat.add(n, b), Ss.Slots.values(s), u), Hp.Regs.keep(rg, Nt.Mem.get(m2, Nat.add(n, b))), h2), fs)) ->
  Ends(P, Code.first(j, n, v, d), q, ls, Cr.St(m, r, g), fs):
  (+res, (does, p)) = rest
  +l1 = Nt.Wds.snoc(ls, Nt.Wd.adr{top})
  (res, (two.does(plain, q, j, n, pf, s, room, v, c, d, ls, el, m, r, g, ws, fs, res, u, fine, a, us, l32, es, puts, rooms, top, r1, h, end, ends, pl, run1, Nt.Wd.adr{b}, Cr.St(m2, rg, h2), run2,
    Cm.load.does(plain, q, j, n, pf, s, v, c, l1, len.next(ls, Nt.Wd.adr{top}, j, el), m2, rg, h2, fs, res, u, fine, b, end2, ends2, pl2, us2, does)), p))

# LEMMA: the code of both functions
def both.of(-P: Nt.Res -> Data, +plain: Bool, +k: Nat, +j: Nat, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +pf: Cm.At.fine(plain, Sp.Tree.count(xs)), +y: Rt.Layout, +s: Ss.Slots, +room: Nt.Exp, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +ls: Ws(), +el: {Nv.Wds.length(ls) == j : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ws: Ws(), +fs: Cr.Fs(), +ds: Ck.Arrs(),
  +fine: Cm.Fine(4n+k, fs, s, Sp.Tree.count(vs)), +a: Nat, +us: T.Used(m, Sp.Tree.count(vs)), +l32: Sp.Le(32n, Ss.Slots.values(s)), +es: {Nt.State.exp(Cr.St(m, r, g), Co.Roots.size(Sp.Tree.count(xs)), ls) == Some{Nt.Wd.num{Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs))}} : Maybe<&2, Nt.Wd>},
  puts: Puts(plain, 4n+k, j, Sp.Tree.count(xs), s, room, v, c, d, ls, m, ws, fs), rooms: Rooms(room, a, ls), full: Full(P, y, g, v), goes: Goes(P, y, s, 4n+k, fs, m, g, xs, z, vs, ds, a, ls, c), out: Ck.Out(y, s, k, fs, m, r, g, ws, xs, z, vs, ds, a)) ->
  Ends(P, Code.first(j, Sp.Tree.count(xs), v, d), 4n+k, ls, Cr.St(m, r, g), fs):
  match out:
    case Inl{Tuple{+h, Tuple{+t, Tuple{run, Tuple{e, Tuple{gr, why}}}}}}:
      (Nt.Res.ret{v, t}, (first.none(4n+k, j, Sp.Tree.count(xs), v, d, ls, el, m, r, g, fs, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), es, t, run), full(t, (h, (e, (gr, why))))))
    case Inr{Tuple{+top, Tuple{+r1, Tuple{+h, Tuple{+end, Tuple{run1, Tuple{+ends, Tuple{+pl, Inl{Tuple{+h2, Tuple{+t, Tuple{run2, Tuple{e, Tuple{gr, why}}}}}}}}}}}}}}:
      (Nt.Res.ret{v, t}, (two.does(plain, 4n+k, j, Sp.Tree.count(xs), pf, s, room, v, c, d, ls, el, m, r, g, ws, fs, Nt.Res.ret{v, t}, Sp.Tree.count(vs), fine, a, us, l32, es, puts, rooms, top, r1, h, end, ends, pl, run1, Nt.Wd.none{}, t, run2,
        Cm.none.does(plain, 4n+k, j, Sp.Tree.count(xs), s, v, c, Nt.Wds.snoc(ls, Nt.Wd.adr{top}), len.next(ls, Nt.Wd.adr{top}, j, el), t, fs)), full(t, (h2, (e, (gr, why))))))
    case Inr{Tuple{+top, Tuple{+r1, Tuple{+h, Tuple{+end, Tuple{run1, Tuple{+ends, Tuple{+pl, Inr{Tuple{+b, Tuple{+m2, Tuple{+rg, Tuple{+h2, Tuple{+end2, Tuple{run2, Tuple{+ends2, Tuple{+pl2, Tuple{+us2, new}}}}}}}}}}}}}}}}}}:
      +n = Sp.Tree.count(xs)
      +u = Sp.Tree.count(vs)
      goes.on(P, plain, 4n+k, j, n, pf, s, room, v, c, d, ls, el, m, r, g, ws, fs, u, fine, a, us, l32, es, puts, rooms, top, r1, h, end, ends, pl, run1, b, m2, rg, h2, end2, ends2, pl2, us2, run2,
        goes(top, b, Cr.Loaded(m2, Nat.add(n, b), Ss.Slots.values(s), u), rg, h2, Nt.Mem.get(m2, Nat.add(n, b)), end2, ends2, Cm.placed.first(n, u, b, end2, L.snd(Sp.Le(Nat.add(u, Ss.Slots.values(s)), b), Sp.Le(Nat.add(Cm.Size(n, u), b), end2), pl2)), new))

def heap.engine(-y: Rt.Layout, -r: Sp.Regs, -g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), -k: Nat, h: Ck.Heap(y, r, g, new, old, k)) -> En.Engine(g):
  (_, (_, (_, (ok, _)))) = h
  ok
