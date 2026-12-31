# A fork is noted
# ===============
#
# The proof of Note of ./lanes_jumps.bend: the run of ./lanes_note_run.bend writes the pointer to the frame, and then Top of ./lanes_atop.bend runs with one entry more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_note_run.bend as Nr
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ./lanes_top.bend as Tp
import ./lanes_topped.bend as Td2
import ./lanes_now.bend as Nw
import ./lanes_told.bend as Td

# What the variables hold
# -----------------------

def Kn(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32) -> Le.Sets():
  Nr.Vals(e, k, l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()))

def known(+vs: List<&2, U32>, +e: U32, +k: U32, +l: U32, +h: U32, +r: Le.Room(vs), he: S.Vars.has(vs, G.Ent(), e), hk: S.Vars.has(vs, G.Fc(), k), hl: S.Vars.has(vs, G.KL(), l), hh: S.Vars.has(vs, G.KH(), h), ho: S.Vars.has(vs, G.On(), 1)) -> {Le.Puts(Kn(vs, e, k, l, h), vs) == vs : List<&2, U32>}:
  Le.selfs(Kn(vs, e, k, l, h), vs, (he, (hk, (hl, (hh, (T.held(vs, G.Watch(), r, {==}), (ho, (T.held(vs, G.Mode(), r, {==}), (T.held(vs, G.Aged(), r, {==}), (T.held(vs, G.Ripe(), r, {==}), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Ready(), r, {==}), Unit{}))))))))))))

# The memory with one frame more, before Top
# ------------------------------------------

def Puts(+b: Nat, +c: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  [S.Put{Nl.Spot(b, c), w}]

def Mem(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd) -> H.Mem():
  Nt.Wds.set(m, Nl.Spot(b, c), w)

def Cs(+b: Nat, +c: Nat, +l: U32, +h: U32) -> St.Stores():
  Nr.Cs2(l, h, Ls.At(Nl.Spot(b, c)))

def slots(+v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +hc: Gc.Le(1n+c, 24n), +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +l: U32, +h: U32) -> St.There(Cs(b, c, l, h), v):
  +one = Rf.buf.in.slot(v, 1, q, Nl.Spot(b, c), pg, fq, Nl.long.spot(b, c, q, hc, le))
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  (K.p2.snd(W.In(v, 1, p), W.In(v, 1, U32.add(p, 1)), one), (K.p2.fst(W.In(v, 1, p), W.In(v, 1, U32.add(p, 1)), one), Unit{}))

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +b: Nat, +c: Nat, +q: Nat, +l: U32, +h: U32, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n), +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lw.Is(n, ms, w, l, h), +x: Lw.Words(m, n, ms, v, 1, 0n), +t: St.There(Cs(b, c, l, h), v)) ->
  Lw.Words(Mem(m, b, c, w), n, ms, St.After(Cs(b, c, l, h), v), 1, 0n):
  +p = Ls.At(Nl.Spot(b, c))
  +c2 = {Cs(b, c, l, h) : St.Stores()}
  +u = St.After(c2, v)
  +le1 = {Nl.long.spot(b, c, q, hc, le) : Gc.Le(1n+Nl.Spot(b, c), Q.times2(13n, q))}
  +n2 = Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(Nl.Spot(b, c), Wa.fits31(Nl.Spot(b, c), q, fq, Wa.before(Nl.Spot(b, c), Q.times2(13n, q), le1))))
  Wa.put(m, Nl.Spot(b, c), n, ms, c2, v, q, w, t, fq, pg, (({==}, Inr{{==}}), (({==}, Inl{{==}}), Unit{})), le1,
    (l, (h, (hw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(c2, v, 1, p), Some{l}, St.get(c2, v, 1, p, t), Nl.first(l, h, p, v, n2)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(p, 1)), St.Get(c2, v, 1, U32.add(p, 1)), Some{h}, St.get(c2, v, 1, U32.add(p, 1), t), Nl.second(l, h, p, v)))))), x)

def in.area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +c: Nat, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n)) -> S.Puts.in(Puts(b, c, w), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  (Wa.fst(S.In(Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y}), Nl.Spot(b, c), 1n), S.Puts.in([S.Put{b, Nt.Wd.raw{Nil{}}}], Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})), Nl.in.area(start, lim, b, old, r, y, c, w, hc)), Unit{})

def wrote(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd, +hc: Gc.Le(1n+c, 24n)) -> S.Wrote(m, Mem(m, b, c, w), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n}]):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, At.spot.count(b)) : S.Wrote(m, Mem(m, b, c, w), [Gc.Spot{_, 960n}])
  (Puts(b, c, w), ({==}, (Inl{(Li.le([b, c], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (hc, Unit{}), {==}))}, Unit{})))

def grows(+m: H.Mem(), +b: Nat, +c: Nat, +w: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b, c, w)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Puts(b, c, w), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), Nl.Spot(b, c), Li.le([b, c], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (two, Unit{}), {==})), Unit{}))}

def misses(j: Nat, +b: Nat, +c: Nat, +w: Nt.Wd, +a: Nat, +le: Gc.Le(Nat.add(j, a), Nl.Spot(b, c))) -> Wa.Misses(j, Puts(b, c, w), a):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((Wa.ne.above(a, Nl.Spot(b, c), K.le.trans(1n+a, 1n+Nat.add(p, a), Nl.Spot(b, c), K.le.right(p, a), le)), Unit{}), misses(p, b, c, w, 1n+a, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nl.Spot(b, c)); le)))

def watched(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: H.Mem(), +shown: H.Spots(), +b: Nat, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +w: Nt.Wd, +k: H.Keeps(m, y, shown, Mem(m, b, J.Count(own, es, xs), w), y, shown), +g: Ah.Grows(m, Mem(m, b, J.Count(own, es, xs), w)),
  hh: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), hwa: S.Watched.at(Nl.Watched(own, es, xs), m, y, shown, Nl.Spot(b, 0n))) -> S.Watched.at(Nl.Watched(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), Mem(m, b, J.Count(own, es, xs), w), y, shown, Nl.Spot(b, 0n)):
  +c = J.Count(own, es, xs)
  +L = {Nl.Watched(own, es, xs) : List<&2, S.Frames()>}
  +el = Nl.watched.len(own, es, xs)
  +m2 = {Mem(m, b, c, w) : H.Mem()}
  +len = List.length(&2, S.Frames(), L)
  %Equal.sym(List<&2, S.Frames()>, Nl.Watched(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), List.append(&2, S.Frames(), L, [Con{f, fs}]), Nl.watched.app(own, es, xs, f, fs)) : S.Watched.at(_, m2, y, shown, Nl.Spot(b, 0n))
  Wa.more(L, Con{f, fs}, m2, y, shown, Nl.Spot(b, 0n),
    Wa.stay(L, m, y, shown, Puts(b, c, w), Nl.Spot(b, 0n), k, g, (%Equal.sym(Nat, len, c, el) : Wa.Misses(_, Puts(b, c, w), Nl.Spot(b, 0n));
        misses(c, b, c, w, Nl.Spot(b, 0n), Li.le([b, c], [], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))), hwa),
    (%Equal.sym(Nat, len, c, el) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(m2, Nat.add(_, Nl.Spot(b, 0n))));
      %Equal.sym(Nat, Nat.add(c, Nl.Spot(b, 0n)), Nl.Spot(b, c), Li.eq([b, c], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(m2, _));
      %Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nl.Spot(b, c)), w, M.get.same(m, Nl.Spot(b, c), w)) : S.Holds(m2, y, shown, Re.Frames.tree(Con{f, fs}), _);
      H.keep(m, y, shown, m2, y, shown, Re.Frames.tree(Con{f, fs}), w, k, g, hh)))

# Noted
# -----

# the variables that Note sets
def Zs(+c: Nat, +p: U32) -> Le.Sets():
  [Le.Known{G.Ent(), U32.add(Gr.U(c), 1)}, Le.Known{G.U0(), p}]

def ran(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +w: Nt.Wd, +hc: Gc.Le(1n+J.Count(own, es, xs), 24n), +t1: St.There(Cs(b, J.Count(own, es, xs), l, h), v), +rm: J.Room(own, es, xs),
  +run: {Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Zs(J.Count(own, es, xs), Ls.At(Nl.Spot(b, J.Count(own, es, xs)))), vs), St.After(Cs(b, J.Count(own, es, xs), l, h), v)) : R.End()},
  +t2: St.There(At.Cs(Le.Puts(Zs(J.Count(own, es, xs), Ls.At(Nl.Spot(b, J.Count(own, es, xs)))), vs), b, J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))), St.After(Cs(b, J.Count(own, es, xs), l, h), v)),
  x: At.Tops(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), Le.Puts(Zs(J.Count(own, es, xs), Ls.At(Nl.Spot(b, J.Count(own, es, xs)))), vs), St.After(Cs(b, J.Count(own, es, xs), l, h), v), n, ms, two, Mem(m, b, J.Count(own, es, xs), w), shown, notes, ss, start, lim, b, old, r, y)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = x
  +c = J.Count(own, es, xs)
  +c2 = J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  +zs = {Zs(c, p) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +v1 = St.After(Cs(b, c, l, h), v)
  +m1 = {Mem(m, b, c, w) : H.Mem()}
  +ws = {Le.Puts(us, v2) : List<&2, U32>}
  +u = St.After(At.Cs(v2, b, c2), v1)
  +a = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  (ws, (u, (List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), (At.Mem(v2, m1, b, c2), (Equal.trans(R.End(), Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Some{Me.St{ws, u}}, run, top), (Inr{{==}},
    ((%Equal.sym(Nat, c2, 1n+c, Nl.more(own, es, xs, S.Noted{f, fs})) : Gc.And(Gc.Le(_, 24n), Gc.Le(J.Offered(own, es), 8n)); (hc, K.p2.snd(Gc.Le(c, 24n), Gc.Le(J.Offered(own, es), 8n), rm))), (tr, (now,
      (A.wrote.trans(m, m1, At.Mem(v2, m1, b, c2), [a], wrote(m, b, c, w, hc), At.wrote(m1, v2, b, c2, Nil{})),
        (T.sets.then(vs, v2, ws, [G.Ent(), G.U0()], List.append(&2, U32, J.Top.vars(), [G.Again()]), (zs, ({==}, ({==}, {==}))), (us, ({==}, (ok, T.of.left(us, J.Top.vars(), [G.Again()], so))))),
          T.writes.then(v, v1, u, Nil{}, [p, U32.inc(p)], Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], (Cs(b, c, l, h), ({==}, (t1, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(p)}})}, (Inr{({==}, Inl{{==}})}, Unit{}))))), At.writes(v1, v2, b, c2, t2)))))))))))))

def yes(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == True{} : Bool}) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+e0, (+x0, (+f0, _))) = nu
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, (+x1, (+hx, +ri)))), +hj)))), (_, (+hown, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  +c = J.Count(own, es, xs)
  +c2 = J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))
  +ko = J.Offered(own, es)
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +hc = {Nl.below(c, K.p2.fst(Gc.Le(c, 24n), Gc.Le(ko, 8n), rm), Nl.free(g, Gr.U(c), l, T.D(vs, G.Watch()), T.D(vs, G.Mode()), qq)) : Gc.Le(1n+c, 24n)}
  +ec = {Nl.more(own, es, xs, S.Noted{f, fs}) : {c2 == 1n+c : Nat}}
  +hc2 = {(%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(1n+_, 25n); hc) : Gc.Le(1n+c2, 25n)}
  +cs = {Cs(b, c, l, h) : St.Stores()}
  +t1 = {slots(v, b, c, q, hc, le, fq, pg, l, h) : St.There(cs, v)}
  +i2 = K.p2.fst(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1)
  +i1 = K.p2.fst(W.In(v, 1, p), Unit, K.p2.snd(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1))
  +v1 = St.After(cs, v)
  +m1 = {Mem(m, b, c, w) : H.Mem()}
  +zs = {Zs(c, p) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +e = Wa.same0(cs, v, t1, {==})
  +pg1 = {Td.pages(cs, v, q, t1, pg) : Wa.Pages(v1, q)}
  +r2 = Le.room.puts(zs, vs, room)
  +hsp1 = Wa.space0(n, v, v1, e, s, hsp)
  +hown1 = Wa.own0(own, v, v1, e, two, hown)
  +hoff1 = Wa.offers0(es, v, v1, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff)
  +hr1 = {Le.knows(zs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr) : S.Vars.has(v2, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +he1 = {(%Equal.sym(Nat, c2, 1n+c, ec) : S.Vars.has(v2, G.Ent(), Gr.U(_)); %Nl.next(c) : S.Vars.has(v2, G.Ent(), _); Le.knows(zs, vs, G.Ent(), U32.add(Gr.U(c), 1), room, {==}, {==})) : S.Vars.has(v2, G.Ent(), Gr.U(c2))}
  +kl = {At.split.le(own, es, k, sp) : Gc.Le(k, ko)}
  +rr = {At.ripe.more(c2, ko, c, x1, T.D(vs, G.Ripe()), hc2, (%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(c, _); K.le.right(1n, c)), K.le.add(ko, List.length(&2, S.Noted, xs)), K.some.inj(U32, T.D(vs, G.Ripe()), Gr.U(x1), Equal.trans(Maybe<&2, U32>, Some{T.D(vs, G.Ripe())}, Me.At(U32, vs, G.Ripe(), 0), Some{Gr.U(x1)}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Ripe(), 0), Some{T.D(vs, G.Ripe())}, T.held(vs, G.Ripe(), room, {==})), hx)), ri) : Gc.And({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1))}
  +dv = {(%Equal.sym(U32, T.D(v2, G.Ripe()), T.D(vs, G.Ripe()), At.def.same(zs, vs, G.Ripe(), room, {==}, {==})) : {Tp.Min(Gr.U(c2), _) == Gr.U(x1) : U32}; Wa.fst({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1), rr)) : {Tp.Min(Gr.U(c2), T.D(v2, G.Ripe())) == Gr.U(x1) : U32}}
  +hk = {(%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(ko, _); K.le.succ(ko, c, K.le.add(ko, List.length(&2, S.Noted, xs)))) : Gc.Le(ko, c2)}
  ran(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, w, hc, t1, rm,
    Equal.trans(R.End(), Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, Me.With(U32, v2, G.Again(), 0, 1), v1), Me.Code.run(G.Top(), 0, 0, 0, v2, v1),
      Le.seq(G.Note(), G.Top.late(), 0, vs, v, Me.With(U32, v2, G.Again(), 0, 1), v1,
        (%known(vs, Gr.U(c), Gr.U(k), l, h, room, he, hf, hl, hh, ho) : {Me.Code.run(G.Note(), 0, 0, 0, _, v) == Some{Me.St{Me.With(U32, Le.Puts(zs, _), G.Again(), 0, 1), v1}} : R.End()};
          Nr.writes(Gr.U(c), Gr.U(k), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), p, room, fg, qq, Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), Nl.root(b, c), i1, i2))),
      Nr.late(v2, v1, Le.knows(zs, vs, G.Again(), 0, room, {==}, h84))),
    At.slots(v1, v2, b, c2, q, fq, pg1, le),
    At.tops.of(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), v2, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, q, c, x0, k, x1, r2, hc2, fine, of, fq, pg1, le, hb, hr1, Le.knows(zs, vs, G.On(), 1, room, {==}, ho), he1, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj), sp, dv, Wa.snd({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1), rr), hown1, hoff1,
      watched(own, es, xs, m, shown, b, y, f, fs, w, Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Puts(b, c, w), in.area(start, lim, b, old, r, y, c, w, hc)), grows(m, b, c, w, hb), hho, hwa), hsp1,
      words(m, n, ms, v, b, c, q, l, h, w, hc, le, fq, pg, Fr.held(S.Cells{m, shown, notes, ss}, s, f, fs, n, ms, w, l, h, hw, hho), hwo, t1),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{c}, M.get.other(m, Nl.Spot(b, c), b, w, Wa.ne.above(b, Nl.Spot(b, c), Li.le([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))), e0),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, M.get.other(m, Nl.Spot(b, c), Td2.Late(b), w, K.lt.ne(Nl.Spot(b, c), Td2.Late(b), K.le.lt(Nl.Spot(b, c), Td2.Late(b),
        Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (hc, Unit{}), {==})))), f0),
      At.top(c2, k, k, v2, v1, n, two, start, lim, b, old, r, y, q, r2, hc2, Inl{({==}, K.le.trans(k, ko, c2, kl, hk))}, fq, pg1, le, he1, Le.knows(zs, vs, G.Fc(), Gr.U(k), room, {==}, hf), hr1, hsp1, At.ends(c2, own, es, k, v1, two, kl, hk, hown1, hoff1))))

# Left out
# --------

def no(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == False{} : Bool}) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+k, ((_, (+ho, (+he, ((_, (+hf, _)), _)))), _)) = tr
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  (vs, (v, (xs, (m, ((%known(vs, Gr.U(J.Count(own, es, xs)), Gr.U(k), l, h, room, he, hf, hl, hh, ho) : J.Runs(G.Seq(G.Note(), G.Top.late()), _, v, _, v);
      Nr.left(Gr.U(J.Count(own, es, xs)), Gr.U(k), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, room, h84, fg, qq)),
    (Inl{{==}}, (rm, (tr, (At.now(m, start, lim, b, old, r, y, J.Count(own, es, xs), nu), (A.wrote.refl(m, [J.Watch.spot(s)]), (T.sets.none(vs, J.Note.vars()), T.writes.none(v, Nil{}, J.Note.words(s, J.Count(own, es, xs))))))))))))))

# The law
# -------

def either(a: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == a : Bool}) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  match a:
    case True{}:
      yes(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, fg, qq)
    case False{}:
      no(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, fg, qq)

def cells(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> Lw.Words(m, n, ms, v, 1, 0n):
  (_, (_, (_, (_, (_, (_, (_, x))))))) = tr
  x

def flag(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), fg: Fr.Flags.read(v, l)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+g, +e) = fg
  either(Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())), own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, e, {==})

def opened(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: Nw.Room.now(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Count(own, es, xs)), fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, J.Note.vars()):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  (+w, (+hw, +hho)) = fw
  flag(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, fine, of, fq, pg, le, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, (fine, (of, (q, (fq, (pg, le)))))), At.counts(m, start, lim, b, old, r, y, J.Count(own, es, xs), nu), tr, hw, hho,
    Fr.flags(n, ms, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h, v, q, fq, pg, (w, (hw, hho)), cells(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, tr)))

def Goal(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, es, xs)) -> J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, l, h) ->
    J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, J.Note.vars())

def from(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, Nat.add(960n, b)):
  st => +tr => nu => fw => opened(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, st, tr, nu, fw)

def moved(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, _)
  from(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane)

def all(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s),
  nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), fw: J.Frame.word(n, cs, s, f, fs, l, h)) -> J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, J.Note.vars()):
  match cs s st tr nu fw:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 tr0 nu0 fw0:
      moved(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(nu0)(fw0)

# LEMMA
def note.law() -> J.Note.law():
  +lane => +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +rm => +st => tr => nu => +hl => +hh => +h84 => fw =>
    all(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, lane, T.room(vs, long), rm, hl, hh, h84, st, tr, nu, fw)
