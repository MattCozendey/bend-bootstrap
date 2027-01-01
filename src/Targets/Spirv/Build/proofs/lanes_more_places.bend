# Roomy.law: the places of a lane after Show
# =========================================
# The cells that it shows and the notes of its records are in the room that it had. A lane from 1 on stays in its places, and the first lane goes up (Later of ./lanes_more_first.bend). The premises are those of ./lanes_shows_places.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/slice_view.bend as Vw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_fresh.bend as Fr
import ./lanes_show.bend as Sh
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_show_space.bend as Ss
import ./lanes_records.bend as Rs
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_cells.bend as Ce
import ./lanes_shows_free.bend as Fe
import ./lanes_shows_spans.bend as Sp
import ./lanes_shows_places.bend as Pl
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_enter_step.bend as Es
import ./lanes_more_first.bend as Mf

def in.wide(qs: H.Spots(), +x: Nat, +k: Nat, +a: Nat, +n: Nat, +l: Gc.Le(x, a), +r: Gc.Le(Nat.add(n, a), Nat.add(k, x)), i: S.In(qs, x, k)) -> S.In(qs, a, n):
  match qs i:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+z, +j}, _} Inl{Tuple{p, q}}:
      Inl{(K.le.trans(z, x, a, p, l), K.le.trans(Nat.add(n, a), Nat.add(k, x), Nat.add(j, z), r, q))}
    case Con{Gc.Spot{_, _}, rest} Inr{t}:
      Inr{in.wide(rest, x, k, a, n, l, r, t)}

def cover.more(ps: H.Spots(), +x: Gc.Spot, +qs: H.Spots(), h: P.Cover(ps, qs)) -> P.Cover(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Gc.Spot{+a, +n} Tuple{i, t}:
      (Inr{i}, cover.more(rest, Gc.Spot{a, n}, qs, t))

def cover.refl(ps: H.Spots()) -> P.Cover(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{(K.le.refl(a), K.le.refl(Nat.add(n, a)))}, cover.more(rest, Gc.Spot{a, n}, rest, cover.refl(rest)))

def later.start(+a: Nat, +o: Nat, +a1: Nat, +o1: Nat, +a2: Nat, x: Gc.Alt(Gc.Le(a, a1), Gc.Le(o, a1)), +y: Gc.Le(o, o1), h: Gc.Alt(Gc.Le(a1, a2), Gc.Le(o1, a2))) -> Gc.Alt(Gc.Le(a, a2), Gc.Le(o, a2)):
  match x h:
    case Inl{p} Inl{q}:
      Inl{K.le.trans(a, a1, a2, p, q)}
    case Inr{p} Inl{q}:
      Inr{K.le.trans(o, a1, a2, p, q)}
    case _ Inr{q}:
      Inr{K.le.trans(o, o1, a2, y, q)}

def later.same(s: S.Space) -> Mf.Later(s, s):
  match s:
    case S.Space{+a, +l, +b, +o, _, _}:
      ((Inl{K.le.refl(a)}, K.le.refl(o)), (K.le.refl(l), {==}))

def le.back(k: Nat, +a: Nat, +b: Nat, h: Gc.Le(Nat.add(k, a), Nat.add(k, b))) -> Gc.Le(a, b):
  match k:
    case 0n:
      h
    case 1n+p:
      le.back(p, a, b, h)

def in.trans(qs: H.Spots(), +rs: H.Spots(), +a: Nat, +n: Nat, h: S.In(qs, a, n), c: P.Cover(qs, rs)) -> S.In(rs, a, n):
  match qs h c:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+l, +r}} Tuple{i, _}:
      in.wide(rs, x, k, a, n, l, r, i)
    case Con{Gc.Spot{+x, +k}, rest} Inr{t} Tuple{_, c}:
      in.trans(rest, rs, a, n, t, c)

def trans(ps: H.Spots(), +qs: H.Spots(), +rs: H.Spots(), h: P.Cover(ps, qs), +c: P.Cover(qs, rs)) -> P.Cover(ps, rs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, t}:
      (in.trans(qs, rs, a, n, i, c), trans(rest, qs, rs, t, c))

def later.trans(s: S.Space, z: S.Space, u: S.Space, h: Mf.Later(s, z), g: Mf.Later(z, u)) -> Mf.Later(s, u):
  match s z u h g:
    case S.Space{+a, +l, +b, +o, _, _} S.Space{+a1, +l1, +b1, +o1, _, _} S.Space{+a2, +l2, +b2, +o2, _, _} Tuple{Tuple{+x, +y}, Tuple{+l3, +e}} Tuple{Tuple{x2, +y2}, Tuple{+l4, +e2}}:
      ((later.start(a, o, a1, o1, a2, x, y, x2), K.le.trans(o, o1, o2, y, y2)), (K.le.trans(l, l1, l2, l3, l4), Equal.trans(Nat, b2, b1, b, e2, e)))

# the lane is in its places, or goes up
def Right(l: Nat, +y: Rt.Layout, +s: S.Space, +s2: S.Space) -> Data:
  match l:
    case 0n:
      Mf.Later(s, s2)
    case 1n+_:
      Gc.And(P.Cover(S.Space.spans(y, s2), S.Space.spans(y, s)), P.Cover(Wa.Room(y, s2), Wa.Room(y, s)))

def right.trans(l: Nat, +y: Rt.Layout, +s: S.Space, +z: S.Space, +u: S.Space, h: Right(l, y, s, z), g: Right(l, y, z, u)) -> Right(l, y, s, u):
  match l h g:
    case 0n h g:
      later.trans(s, z, u, h, g)
    case 1n+_ Tuple{a, b} Tuple{+c, +d}:
      (trans(S.Space.spans(y, u), S.Space.spans(y, z), S.Space.spans(y, s), c, a), trans(Wa.Room(y, u), Wa.Room(y, z), Wa.Room(y, s), d, b))

# the nursery behind the cells
def same(l: Nat, +y: Rt.Layout, +s: S.Space) -> Right(l, y, s, s):
  match l:
    case 0n:
      later.same(s)
    case 1n+_:
      (cover.refl(S.Space.spans(y, s)), cover.refl(Wa.Room(y, s)))

def then(q: Bool, g: Bool, l: Nat, +y: Rt.Layout, +t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +en: Nat, +np: Nat, +next: Nt.Wd, +sp: {Rt.Layout.spare(y) == 64n : Nat}, +sn: Gc.Le(64n, Ss.Far(np, a)), +bh: Gc.Le(base, hp), +ba: Gc.Le(base, a), +la: Gc.Le(Sh.Near(y, lim), a), f: Fe.Fits(q, g, l, a, en, np)) ->
  Gc.And(Es.Order(y, Fe.Then(q, g, t, hp, lim, base, a, en, np, next)), Right(l, y, Sh.Space.slack(t, hp, lim, base, a, en, next), Fe.Then(q, g, t, hp, lim, base, a, en, np, next))):
  match q g l f:
    case False{} _ +l _:
      ((bh, la), same(l, y, Sh.Space.slack(t, hp, lim, base, a, en, next)))
    case True{} +g 0n _:
      +u = Ss.Far(np, a)
      +eq = {(%Equal.sym(Nat, Rt.Layout.spare(y), 64n, sp) : {Nat.add(_, Nat.sub(u, 64n)) == u : Nat}; K.le.sub(64n, u, sn)) : {Nat.add(Rt.Layout.spare(y), Nat.sub(u, 64n)) == u : Nat}}
      +au = {K.le.right(Mn.W(np), a) : Gc.Le(a, u)}
      +ll = {(%sp : Gc.Le(Nat.add(_, lim), a); la) : Gc.Le(Nat.add(64n, lim), a)}
      ((ba, (%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(u, 64n)), u, eq) : Gc.Le(_, u); K.le.refl(u))),
        ((Inr{K.le.refl(a)}, au), (le.back(64n, lim, Nat.sub(u, 64n), (%Equal.sym(Nat, Nat.add(64n, Nat.sub(u, 64n)), u, K.le.sub(64n, u, sn)) : Gc.Le(Nat.add(64n, lim), _); K.le.trans(Nat.add(64n, lim), a, u, ll, au))), {==})))
    case True{} True{} 1n+(+i) Tuple{e, _}:
      K.ft(Gc.And(Es.Order(y, Fe.Then(True{}, True{}, t, hp, lim, base, a, en, np, next)), Right(1n+i, y, Sh.Space.slack(t, hp, lim, base, a, en, next), Fe.Then(True{}, True{}, t, hp, lim, base, a, en, np, next))), e)
    case True{} False{} 1n+(+i) Tuple{_, +le}:
      +u = Ss.Far(np, a)
      +s1 = {(%Equal.sym(Nat, Rt.Layout.spare(y), 64n, sp) : Gc.Le(_, u); sn) : Gc.Le(Rt.Layout.spare(y), u)}
      %sp : Gc.And(Es.Order(y, Sh.Space.slack(t, a, Nat.sub(u, _), base, u, en, next)), Right(1n+i, y, Sh.Space.slack(t, hp, lim, base, a, en, next), Sh.Space.slack(t, a, Nat.sub(u, _), base, u, en, next)))
      ((ba, (%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(u, Rt.Layout.spare(y))), u, K.le.sub(Rt.Layout.spare(y), u, s1)) : Gc.Le(_, u); K.le.refl(u))),
        (Sp.helper.spans(y, t, t, hp, lim, base, a, en, next, Mn.W(np), s1, le), Sp.helper.room(y, t, t, hp, lim, base, a, en, next, Mn.W(np), s1, le)))

def small(l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, tp, fr), +te: Gc.Le(tp, en), +fs: Gc.Spots.fit(ns, hp, p), +pn: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old),
  +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), +sp: Gc.Le(start, p), +ot: Gc.Le(old, tp)) -> Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Sh.Space.slack(t, p, lim, base, tp, en, next)):
  match l e:
    case 0n _:
      ((Inl{sp}, ot), (K.le.refl(lim), {==}))
    case 1n+(+i) +e:
      (Sp.small.spans(y, t, m, shown, notes, ss, 1n+i, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, pn, od, own), Sp.small.room(y, t, m, shown, notes, ss, 1n+i, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, pn, od, own))

def nursery(+q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lim),
  +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, tp)), +f: Fe.Fits(q, g, l, tp, en, np), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})),
  +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, tp, fr), +te: Gc.Le(tp, en)) ->
  Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}))), Gc.And(Es.Order(y, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next)))):
  +nr = Sh.Near(y, lim)
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}} : S.Space}
  +z = {Sh.Space.slack(t, p, lim, base, tp, en, next) : S.Space}
  +s2 = {Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next) : S.Space}
  +ln = Pl.near.of(y, lim, sp)
  +ot = Ap.aged.le(olds, old, tp, fr, fo)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hn = K.le.trans(hp, Nat.add(64n, lim), nr, K.le.trans(hp, lim, Nat.add(64n, lim), ti, K.le.right(64n, lim)), ln)
  +bn = K.le.trans(base, hp, nr, K.le.trans(base, start, hp, bs, sh), hn)
  +hp2 = Ap.fit.le(ns, hp, p, fs)
  +pn = Pl.after(hp, lim, p, nr, ti, le, ln)
  +bt = K.le.trans(base, old, tp, K.le.trans(base, nr, old, bn, od), ot)
  +th = {then(q, g, l, y, t, p, lim, base, tp, en, np, next, sp, sn, K.le.trans(base, hp, p, K.le.trans(base, start, hp, bs, sh), hp2), bt, K.le.trans(nr, old, tp, od, ot), f) : Gc.And(Es.Order(y, s2), Right(l, y, z, s2))}
  ((Sp.small.shown(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, pn, od, own), Sp.small.notes(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, pn, od, own)),
    (L.fst(Es.Order(y, s2), Right(l, y, z, s2), th), right.trans(l, y, s, z, s2, small(l, y, t, m, shown, notes, ss, start, lim, base, old, hp, fr, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, pn, od, own, K.le.trans(start, hp, p, sh, hp2), ot), L.snd(Es.Order(y, s2), Right(l, y, z, s2), th))))

def large(l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +ns0: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, fr), +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, en),
  +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}})), +ot: Gc.Le(old, p)) -> Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}, Sh.Space.slack(t, start, lim, base, p, en, next)):
  match l e:
    case 0n _:
      ((Inl{K.le.refl(start)}, ot), (K.le.refl(lim), {==}))
    case 1n+(+i) +e:
      (Sp.room.spans(y, t, m, shown, notes, ss, 1n+i, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, pe, own), Sp.room.room(y, t, m, shown, notes, ss, 1n+i, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, pe, own))

def in.room(+q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr),
  +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, p)), +f: Fe.Fits(q, g, l, p, en, np), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}})),
  +low: Gc.Le(Rt.Layout.start(y), base), +ns0: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, fr), +te: Gc.Le(Sh.Near(y, lr), en)) ->
  Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(Nil{}), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}))), Gc.And(Es.Order(y, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next)))):
  +nr = Sh.Near(y, lim)
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}} : S.Space}
  +z = {Sh.Space.slack(t, start, lim, base, p, en, next) : S.Space}
  +s2 = {Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next) : S.Space}
  +ot = K.le.trans(old, hp, p, Ap.aged.le(olds, old, hp, fr, fo), Ap.fit.le(ns, hp, p, fs))
  +pe = Pl.after(hp, lr, p, en, ti, le, K.le.trans(Nat.add(64n, lr), Sh.Near(y, lr), en, Pl.near.of(y, lr, sp), te))
  +bt = K.le.trans(base, old, p, K.le.trans(base, nr, old, K.le.trans(base, start, nr, bs, ns0), od), ot)
  +th = {then(q, g, l, y, t, start, lim, base, p, en, np, next, sp, sn, bs, bt, K.le.trans(nr, old, p, od, ot), f) : Gc.And(Es.Order(y, s2), Right(l, y, z, s2))}
  ((Sp.room.shown(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, pe, own), Sp.room.notes(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, pe, own)),
    (L.fst(Es.Order(y, s2), Right(l, y, z, s2), th), right.trans(l, y, s, z, s2, large(l, y, t, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, pe, own, ot), L.snd(Es.Order(y, s2), Right(l, y, z, s2), th))))

# LAW
def shows(b: Bool, +q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr), +hl: Mn.Near(lr), +hm: Mn.Near(lim),
  eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, Ss.At(b, tp, p))), +f: Fe.Fits(q, g, l, Ss.At(b, tp, p), en, np),
  +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}))), Gc.And(Es.Order(y, Ss.Showed(b, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(b, q, g, t, p, start, lim, tp, en, base, np, next)))):
  match b eb fit:
    case True{} _ Tuple{+low, Inl{Tuple{+el, Tuple{+fn, Tuple{_, Tuple{Tuple{_, Tuple{_, +fo}}, +te}}}}}}:
      %Equal.sym(Nat, lr, lim, el) : Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}))), Gc.And(Es.Order(y, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next))))
      nursery(q, g, l, y, t, m, shown, notes, ss, start, lim, base, old, hp, fr, to, tp, full, en, next, new, olds, p, ns, np,
        (%el : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}); e), fine, sp, h4, bs, od, (%el : Gc.Le(hp, _); ti), fs, le, sn, f, own, low, fn, fo, te)
    case False{} eb Tuple{_, Inl{Tuple{+el, _}}}:
      Pl.same.no(Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}))), Gc.And(Es.Order(y, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next)))), S.Bytes(lim), (%el : {U32.is_eq(S.Bytes(_), S.Bytes(lim)) == False{} : Bool}; eb))
    case True{} eb Tuple{_, Inr{Tuple{ne, _}}}:
      K.ff(Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}))), Gc.And(Es.Order(y, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next)))), Equal.trans(Bool, False{}, U32.is_eq(S.Bytes(lr), S.Bytes(lim)), True{}, Equal.sym(Bool, U32.is_eq(S.Bytes(lr), S.Bytes(lim)), False{}, Pl.bytes.side(lr, lim, hl, hm, Pl.side(lr, lim, ne))), eb))
    case False{} _ Tuple{+low, Inr{Tuple{_, Tuple{+ns0, Tuple{_, Tuple{+en0, Tuple{Tuple{_, Tuple{_, +fo}}, Tuple{_, Tuple{+te, _}}}}}}}}}:
      %Equal.sym(H.Spots(), new, Nil{}, en0) : Gc.And(Gc.And(P.Cover(Ap.app(H.Spots.cells(_), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}})), P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}}))), Gc.And(Es.Order(y, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next)), Right(l, y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}}, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next))))
      in.room(q, g, l, y, t, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, olds, p, ns, np,
        (%en0 : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}}); e), fine, sp, h4, bs, od, ti, fs, le, sn, f, own, low, ns0, fo, te)
