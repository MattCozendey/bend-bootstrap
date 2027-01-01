# lanes: the memory after a turn that shows
# =========================================
#
# Es: the eight records of the turn, of which only those of the new entries xs count (./lanes_shows_pads.bend). The memory after them, the notes, and the cells, for a lane in either kind of memory: what the state says of them after the turn, from what it says at the call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../../../Compiler/Select/proofs/rel.bend as Rf
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_space.bend as Ss
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_shows_holds.bend as Ho
import ./lanes_shows_list.bend as Ll
import ./lanes_shows_watched.bend as Wt
import ./lanes_shows_records.bend as Re
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_pads.bend as Pa
import ./lanes_shows_lists.bend as Ls
import ./lanes_shows_keeps.bend as Kp
import ./lanes_shows_places.bend as Pl
import ./lanes_shows_free.bend as Fe
import ./lanes_sees.bend as Se
import ./lanes_shows_next.bend as Nx
import ./lanes_next_call.bend as Nc

def Es(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones()) -> Rs.Ones():
  Pa.Pads(ps, Rl.Ones(xs), qs)

# the word of the first watched frame
def First(+base: Nat) -> Nat:
  Nat.add(Nat.sub(base, 959n), 0n)

def Mem(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat, +base: Nat, +m: H.Mem()) -> H.Mem():
  Ra.All.mem(Es(ps, xs, qs), hp, First(base), m, m)

def Notes(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat) -> H.Spots():
  Rk.All.notes(Es(ps, xs, qs), hp, Nil{})

def End(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat) -> Nat:
  Rs.All.end(Es(ps, xs, qs), hp)

# the number of the first new entry, from the place of the first word
def up.at(+ps: Rs.Ones(), +j: Nat, +b: Nat, +e: {j == Pa.Up(ps, 0n) : Nat}) -> {Pa.Up(ps, b) == Nat.add(j, b) : Nat}:
  +n = List.length(&2, Rs.One, ps)
  Equal.trans(Nat, Pa.Up(ps, b), Nat.add(n, b), Nat.add(j, b), Pa.up.is(ps, b), Equal.cong(Nat, Nat, z => Nat.add(z, b), n, j,
    Equal.sym(Nat, j, n, Equal.trans(Nat, j, Pa.Up(ps, 0n), n, e, Equal.trans(Nat, Pa.Up(ps, 0n), Nat.add(n, 0n), n, Pa.up.is(ps, 0n), K.add.zero(n))))))

# the records of the new entries are where the state looks for them
def records(+own: Maybe<&2, S.Own>, +io: Bool, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +hp: Nat, +base: Nat, +m: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +w: Nt.Wd, +n: Nat,
  +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +fk: H.Flat.none(Mem(ps, xs, qs, hp, base, m)), +kb: H.Keeps(m, Ho.none(), shown, Mem(ps, xs, qs, hp, base, m), Ho.none(), shown2), +g: Ah.Grows(m, Mem(ps, xs, qs, hp, base, m)), +sn: Hp.Spots.same(notes, m, Mem(ps, xs, qs, hp, base, m)),
  sa: Wt.Same.words(List.length(&2, S.Frames(), S.Watched.noted(Ta.All(xs, zs))), m, Mem(ps, xs, qs, hp, base, m), Nat.add(Nat.add(S.Own.count(own), Ls.Len(os)), First(base))),
  hw: N.Watched.at(S.Watched.own(own, io, S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), Mem(ps, xs, qs, hp, base, m), Ho.none(), shown2, First(base), w, n), old: S.Records.at(os, S.Cells{m, shown, notes, ss})) ->
  S.Records.at(Ta.Es(os, xs, hp), S.Cells{Mem(ps, xs, qs, hp, base, m), shown2, Ap.app(Notes(ps, xs, qs, hp), notes), ss2}):
  +k = Mem(ps, xs, qs, hp, base, m)
  +j = Nat.add(S.Own.count(own), Ls.Len(os))
  +b = Nat.add(j, First(base))
  +es = Rl.Ones(xs)
  +ek = {(%up.at(ps, j, First(base), ej) : {k == Ra.All.mem(es, hp, _, m, m) : H.Mem()}; Pa.mem(ps, es, qs, hp, First(base), m, m, hq, hr)) : {k == Ra.All.mem(es, hp, b, m, m) : H.Mem()}}
  +ns = Notes(ps, xs, qs, hp)
  Re.both(os, Rl.Entries(xs, hp), S.Cells{k, shown2, Ap.app(ns, notes), ss2}, Re.old(os, m, k, shown, shown2, ns, notes, ss, ss2, kb, g, sn, old),
    (%Equal.sym(H.Spots(), ns, Rk.All.notes(es, hp, Nil{}), Pa.notes(ps, es, qs, hp, Nil{}, hq, hr)) : S.Records.at(Rl.Entries(xs, hp), S.Cells{k, shown2, Ap.app(_, notes), ss2});
      Re.new(xs, hp, b, m, m, k, Nil{}, notes, shown2, ss2, zs, w, n, ek, fk, sa, Ls.tail(own, io, os, S.Watched.noted(Ta.All(xs, zs)), k, Ho.none(), shown2, First(base), w, n, hw))))

# From the clauses of the state
# -----------------------------

def base.le(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old),
  fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) -> Gc.Le(base, hp):
  match fit:
    case Tuple{_, Inl{Tuple{_, Tuple{+fn, _}}}}:
      K.le.trans(base, start, hp, bs, Ap.fit.le(new, start, hp, fn))
    case Tuple{_, Inr{Tuple{_, Tuple{+ns0, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +fo}}, _}}}}}}}:
      K.le.trans(base, old, hp, K.le.trans(base, Sh.Near(y, lim), old, K.le.trans(base, start, Sh.Near(y, lim), bs, ns0), od), Ap.aged.le(olds, old, hp, fr, fo))

# how long the list is
def long(+own: Maybe<&2, S.Own>, +io: Bool, +os: Ta.Entries(), +zs: Ta.Noteds()) -> {List.length(&2, S.Frames(), S.Watched.own(own, io, S.Watched.entries(os, S.Watched.noted(zs)))) == N.Task.count(own, os, zs) : Nat}:
  +n = List.length(&2, S.Frames(), S.Watched.noted(zs))
  +j = Nat.add(S.Own.count(own), Ls.Len(os))
  Equal.trans(Nat, List.length(&2, S.Frames(), S.Watched.own(own, io, S.Watched.entries(os, S.Watched.noted(zs)))), Nat.add(j, n), N.Task.count(own, os, zs), Ls.own.len(own, io, os, S.Watched.noted(zs)),
    Equal.cong(Nat, Nat, z => Nat.add(j, z), n, List.length(&2, S.Noted, zs), Ls.noted.len(zs)))

def rest.le(+j: Nat, +n: Nat, +k: Nat, +c: Nat, +f: Nat, +base: Nat, +hp: Nat, +en: {n == k : Nat}, +ec: {c == Nat.add(j, k) : Nat}, +l: Gc.Le(Nat.add(c, f), base), +bh: Gc.Le(base, hp)) -> Gc.Le(Nat.add(n, Nat.add(j, f)), hp):
  %Equal.sym(Nat, n, k, en) : Gc.Le(Nat.add(_, Nat.add(j, f)), hp)
  Li.le([j, k, f, base, hp], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.v{4n}, ((%ec : Gc.Le(Nat.add(_, f), base); l), (bh, Unit{})), {==})

# what the state says of the memory after the turn. k: the memory, fs: the watched frames, n: how many
def After(+y: Rt.Layout, +l: Nat, +m0: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s2: S.Space, +fs: Ls.Frs(), +n: Nat, +w: Nt.Wd, +c: Ssp.Call, +es: Ta.Entries()) -> Data:
  K.P2(K.P2(K.P2(H.Flat.none(k), S.Holds(k, S.Space.lay(s2), shown2, Rf.Frames.tree(S.Call.frames(c)), w)), K.P2(N.Room.now(k, s2, n), N.Watched.at(fs, k, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))))),
    K.P2(S.Records.at(es, S.Cells{k, shown2, Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}), K.P2(S.Cells.fine(y, S.Cells{k, shown2, Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, k, m0), N.Stay(notes, k, m0)))))

# LAW. m0: the memory of the state, m: that at the call c, whose frames the word w has. t: where the registers to and full point after the turn
def shows(+b: Bool, +q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat,
  +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +l9: Gc.Le(964n, base), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr), +a4: Gc.Le(4n, hp), +fm: H.Flat.none(m),
  +hl: Mn.Near(lr), +hm: Mn.Near(lim), +eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +le: Gc.Le(End(ps, xs, qs, hp), Nat.add(48n, hp)), +far: Gc.Le(64n, Ss.Far(np, Ss.At(b, tp, End(ps, xs, qs, hp)))), +f: Fe.Fits(q, g, l, Ss.At(b, tp, End(ps, xs, qs, hp)), en, np), +cn: Gc.Le(N.Task.count(own, os, Ta.All(xs, zs)), 24n),
  +hw: S.Holds(m, S.Lay{new, olds}, shown, Rf.Frames.tree(S.Call.frames(c)), w), +stay: N.Stay(Se.Open(S.Cells{m0, shown, notes, ss}), m, m0), recs: S.Records.at(os, S.Cells{m, shown, notes, ss}), room: N.Room.now(m, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, N.Task.count(own, os, Ta.All(xs, zs))),
  +watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), m, S.Lay{new, olds}, shown, First(base), w, List.length(&2, Fl.Frame, S.Call.frames(c)))) ->
  After(y, l, m0, Mem(ps, xs, qs, hp, base, m), shown, H.Show.of(S.Lay{new, olds}, shown), notes, Notes(ps, xs, qs, hp), ss, Ss.Showed(b, q, g, t, End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), N.Task.count(own, os, Ta.All(xs, zs)), w, c, Ta.Es(os, xs, hp)):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Ss.Showed(b, q, g, t, End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)
  +lay = {S.Lay{new, olds} : S.Lay}
  +r = {Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next} : Gc.Regs}
  +shown2 = H.Show.of(lay, shown)
  +es = Es(ps, xs, qs)
  +p = End(ps, xs, qs, hp)
  +f0 = First(base)
  +k = Mem(ps, xs, qs, hp, base, m)
  +ns = Notes(ps, xs, qs, hp)
  +fs = S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))
  +n = N.Task.count(own, os, Ta.All(xs, zs))
  +oh = Sh.own(y, m, shown, notes, ss, l, s, e, fine)
  +are = L.fst(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), oh)
  +fit = L.snd(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), oh)
  +l6 = K.le.trans(960n, 964n, base, {==}, l9)
  +h4 = Li.le([Nat.sub(base, 960n), base], [Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}, Li.Two{Li.E.k{964n}, Li.E.v{1n}}], Li.E.k{4n}, Li.E.v{0n}, ((%Equal.sym(Nat, Nat.add(960n, Nat.sub(base, 960n)), base, K.le.sub(960n, base, l6)) : Gc.Le(base, _); K.le.refl(base)), (l9, Unit{})), {==})
  +bh = base.le(y, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, bs, od, fit)
  +hs = Rk.end.le(es, hp)
  +kp = Kp.keeps(y, m, shown, notes, ss, l, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, es, f0, e, fine, sp, ti, le, are, fit)
  +ef = Ho.flat(es, hp, f0, m, a4)
  +fk = Ho.flat.none(m, k, ef, fm)
  +g0 = {Inl{ef} : Ah.Grows(m, k)}
  +vs = Rk.All.puts(es, hp, f0, m)
  +ls = Rk.Free(hp, p)
  +ek = Rk.all.is(es, hp, f0, m, m)
  +cv = Kp.cover(y, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, p, sp, ti, hs, le, fit)
  +gi = Rk.all.in(es, hp, p, hp, f0, m, hs, K.le.refl(hp), K.le.refl(p))
  +sn = {(%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), ek) : Hp.Spots.same(notes, m, _); Re.notes.same(y, m, shown, notes, ss, l, s, e, fine, ls, cv, vs, gi)) : Hp.Spots.same(notes, m, k)}
  +c9 = K.le.trans(n, 24n, 959n, cn, {==})
  +j = Nat.add(S.Own.count(own), Ls.Len(os))
  +ft = List.length(&2, S.Frames(), S.Watched.noted(Ta.All(xs, zs)))
  +sa = Ll.words(ft, es, hp, f0, m, Nat.add(j, f0), rest.le(j, ft, List.length(&2, S.Noted, Ta.All(xs, zs)), n, f0, base, hp, Ls.noted.len(Ta.All(xs, zs)), {==}, Ll.place(base, 0n, n, l6, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Gc.Le(_, 959n); c9)), bh))
  +ws = Ll.list(List.length(&2, S.Frames(), fs), es, hp, f0, m, start, lim, base, old, r, lay, l6, bh, (%Equal.sym(Nat, List.length(&2, S.Frames(), fs), n, long(own, S.Call.is_own(own, c), os, Ta.All(xs, zs))) : Gc.Le(_, 959n); c9))
  +wt = Wt.watched(fs, S.Call.frames(c), m, k, lay, shown, f0, w, kp, g0, fm, fk, hw, ws, watch)
  +f2 = Pl.shows(b, q, g, l, y, t, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, p, ns, np, e, fine, sp, h4, bs, od, ti, hl, hm, eb, Rk.fit(es, hp), le, far, f, are, fit)
  (((fk, H.show(k, lay, shown, Rf.Frames.tree(S.Call.frames(c)), w, fk, Rp.frames(S.Call.frames(c)), H.keep(m, lay, shown, k, lay, shown, Rf.Frames.tree(S.Call.frames(c)), w, kp, g0, hw))), (Ll.room(es, hp, f0, m, start, lim, base, old, r, lay, start, lim, old, r, lay, n, l6, bh, room), wt)),
    (records(own, S.Call.is_own(own, c), os, xs, zs, ps, qs, hp, base, m, shown, shown2, notes, ss, P.Lanes.put(ss, l, s2), w, List.length(&2, Fl.Frame, S.Call.frames(c)), hq, hr, ej, fk, Re.bare(m, k, lay, shown, kp), g0, sn, sa, wt, recs),
      (f2, (%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), ek) : Gc.And(N.Stay(Con{Se.Bottom(), shown}, _, m0), N.Stay(notes, _, m0)); Nx.stays(l, y, m0, m, shown, notes, ss, s, ls, vs, e, fine, cv, gi, Nx.order(m0, m, shown, notes, ss, stay))))))
