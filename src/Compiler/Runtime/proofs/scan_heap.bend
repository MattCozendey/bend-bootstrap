# collector: a right heap and the steps of a scan
# ===============================================
#
# While a scan runs, the memory is as In.Inv says. So each step finds a word that does not stop the code (S.Fine), the memory is so after
# it too, and the steps come to an end.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_soon.bend as So
import ./gc_inv.bend as In
import ./gc_fresh.bend as Fr
import ./gc_look.bend as Lk
import ./gc_ops.bend as O
import ./gc_scan.bend as Sc
import ./scan_steps.bend as S
import ./scan_code.bend as Co

# What a step finds
# -----------------

# the memory after a step that has written the word b: it is right, and this word has moved
def Next(+z: In.Zone, +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Hp.Ex(S.Ws(), h => Hp.Ex(List<&2, Sp.Spot>, ns => Hp.Ex(Sp.Tree, q => Hp.Ex(List<&2, Bool>, es => Hp.Ex(Sp.Tree, zs =>
    Sp.And(In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b))))))))

def Old(+z: In.Zone, +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat) -> Data:
  Hp.Ex(Nat, to => Sp.And({Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, Sp.And(Sp.Le(1n+to, top), Next(z, Nt.Wds.set(m, b, Nt.Wd.ptr{t, d, to, o}), top, i, j, b))))

def New(+z: In.Zone, +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat) -> Data:
  Hp.Ex(Nat, k => Sp.And(Sp.And({Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}),
    Sp.And(Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(Nat.add(k, a), In.Zone.hi(z)), Sp.Le(Nat.add(k, a), top))), Next(z, Nt.Wds.set(Mv.Mem.moved(k, m, a, top), b, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), i, j, b))))

def Goes(+z: In.Zone, +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(m, b) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(In.Zone.in(z, a), Sp.Alt(Old(z, m, top, i, j, b, t, d, o, a), New(z, m, top, i, j, b, t, d, o, a))))))))

def Seen(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Sp.Alt(Lk.Plain(z, h, m, b), Sp.Alt(Lk.Out(z, h, m, top, b), Goes(z, m, top, i, j, b)))

# These follow look.* of gc_look.bend, which say what the call of Rt.move gives
def goes.old(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a), +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +lto: Sp.Le(1n+to, top)) ->
  Goes(z, m, top, i, j, Nat.add(c, i)):
  +b = Nat.add(c, i)
  +x = {Nt.Wd.ptr{t, d, to, o} : Nt.Wd}
  +ea = Lk.early.of(z, m, Nt.Mem.get(h, b), t, d, o, a, to, w, mark, r)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, Inl{(to, (mark, (lto, (h, (ns, (q, (So.Flags.set(es, c), (zs,
    (In.early(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, x, Lk.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc), ea), Lk.moved.now(z, h, m, b, x, Lk.high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea))))))))))}))))))

def goes.new(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a), +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree},
  +cell: Fr.Cell.fine(z, h, m, a, ks), +some: Sp.Le(1n, Sp.Tree.count(ks)), +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>},
  +lh: Sp.Le(Nat.add(Sp.Tree.count(ks), a), In.Zone.hi(z)), +la: Sp.Le(Nat.add(Sp.Tree.count(ks), a), top)) -> Goes(z, m, top, i, j, Nat.add(c, i)):
  +b = Nat.add(c, i)
  +k = Sp.Tree.count(ks)
  +x = {Nt.Wd.ptr{t, d, top, o} : Nt.Wd}
  +h1 = Cp.Copied(k, h, a, top)
  +m1 = Mv.Mem.moved(k, m, a, top)
  +ns1 = {Con{Sp.Spot{top, k}, ns} : List<&2, Sp.Spot>}
  +q1 = Li.Tree.app(q, ks)
  +e1 = So.Flags.app(es, So.Flags.no(k))
  +z1 = Li.Tree.app(zs, ks)
  +inv1 = Fr.fresh(z, h, m, top, ns, i, j, q, es, zs, c, lc, fine, inv, a, ks, cell, t, d, ex)
  +ub = Lk.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +w1 = Equal.trans(Nt.Wd, Nt.Mem.get(h1, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, M.get.low(Hp.Mem.words(k, h, a), h, top, b, ub), w)
  +ea = Lk.early.of(z, m1, Nt.Mem.get(h1, b), t, d, o, a, top, w1, M.get.same(Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}), r)
  +inv2 = In.early(z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, c, fine, inv1, x, K.le.trans(1n+b, top, Nat.add(k, top), ub, L.le.up(k, top)), ea)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, Inr{(k, ((quiet, size), ((some, (lh, la)), (h1, (ns1, (q1, (So.Flags.set(e1, c), (z1, (inv2, Lk.moved.now(z, h1, m1, b, x, Lk.high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea))))))))))}))))))

def places(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +a: Nat, +k: Nat, +has: Sp.Spots.has(In.Zone.new(z), a, k)) -> Lk.Places(z, top, a, k):
  Lk.new.places(z, top, i, K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), Lk.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)), a, k, fine, L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), Lk.order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has)

def look.moved(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +hb: Sp.Spots.has(ns, to, Sp.Tree.count(ks)),
  e: Bool, sw: So.Waits(e, In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i)))) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  match e:
    case True{}:
      Inr{Inl{Lk.look.early(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, t, d, o, a, w, to, Sp.Tree.count(ks), mark, hb, sw)}}
    case False{}:
      +k = Sp.Tree.count(ks)
      Inr{Inr{goes.old(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, a, w, Lk.in.of(z, top, a, k, places(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, a, k, has)), sw, to, mark, L.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), Lk.past(z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, hb)))}}

def look.new(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +ws: {Hp.Mem.words(Sp.Tree.count(ks), m, a) == Hp.Mem.words(Sp.Tree.count(ks), h, a) : List<&2, Nt.Wd>}) -> Goes(z, m, top, i, j, Nat.add(c, i)):
  +k = Sp.Tree.count(ks)
  +b = Nat.add(c, i)
  +pl = places(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, a, k, has)
  +g = Kp.words.first(k, h, m, a, some, ws)
  +qu = Lk.quiet.of(m, h, a, g, Hd.first.quiet(ks, h, In.Zone.new(z), In.Zone.old(z), a, some, kids))
  +q1 = L.fst({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu)
  +fl = Lk.flag.no(So.Flags.at(es, c), In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), t, d, o, a, w, q1, So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, Lk.soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))
  goes.new(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, a, w, Lk.in.of(z, top, a, k, pl), L.fst({Nt.Mem.get(m, b) == Nt.Mem.get(h, b) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl), ks, ex, Lk.cell.fine(z, h, m, a, ks, has, some, ws, q1, kids), some,
    L.snd({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), Lk.size.at(t, m, h, a, k, g, size), Lk.fits.of(z, top, a, k, pl), Lk.ends.of(z, top, a, k, pl))

def look.in(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, ca: Mk.Cell.at(a, Sp.Tree.count(ks), m, h, ns)) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  match ca:
    case Inl{ws}:
      Inr{Inr{look.new(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, ks, ex, a, w, has, some, kids, size, ws)}}
    case Inr{(+to, (mark, (hb, _)))}:
      look.moved(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, ks, a, w, has, to, mark, hb, So.Flags.at(es, c), So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, Lk.soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

def look.where(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(ks)), +it: Sp.Le(i, top), +ai: Sp.Le(In.Zone.at(z), i),
  wh: Kp.Where(t, ks, h, In.Zone.new(z), In.Zone.old(z), a)) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  match wh:
    case Inl{(+has, kids)}:
      look.in(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, ks, ex, a, w, has, some, kids, size, Mk.cells.at(In.Zone.new(z), a, Sp.Tree.count(ks), m, h, ns, Lk.cells.of(z, h, m, top, ns, i, j, q, es, zs, inv), has))
    case Inr{Inl{(has, _)}}:
      Inr{Inl{Lk.look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, Lk.stays.old(z, a, Sp.Tree.count(ks), some, i, top, fine, has, ai, it))}}
    case Inr{Inr{(_, (g, _))}}:
      Inr{Inl{Lk.look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, Lk.stays.frame(z, a, i, top, fine, g, ai, it))}}

def look.cell(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree},
  cl: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, h, In.Zone.new(z), In.Zone.old(z), a))))) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  (+a, (+o, (+w, (+size, (+some, wh))))) = cl
  +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), Lk.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc))
  +ai = L.snd(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), Lk.order(z, h, m, top, ns, i, j, q, es, zs, fine, inv)))
  look.where(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, o, ks, ex, a, w, size, some, it, ai, wh)

def look.tree(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), x: Sp.Tree, +ex: {So.Tree.at(q, c) == x : Sp.Tree}, hx: Sp.Holds(x, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)))) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  match x:
    case Sp.Tree.leaf{+u}:
      Inl{Lk.look.leaf(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, L.snd({u == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, Nat.add(c, i))) == True{} : Bool}, hx))}
    case Sp.Tree.cell{+t, +d, +ks}:
      look.cell(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, t, d, ks, ex, Kp.cell.inv(t, d, ks, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)), hx))
    case Sp.Tree.nil{}:
      Empty.absurd(Seen(z, h, m, top, i, j, Nat.add(c, i)), hx)
    case Sp.Tree.con{_, _}:
      Empty.absurd(Seen(z, h, m, top, i, j, Nat.add(c, i)), hx)

def look(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q))) -> Seen(z, h, m, top, i, j, Nat.add(c, i)):
  look.tree(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, lc, So.Tree.at(q, c), {==}, So.holds.at(q, c, h, In.Zone.new(z), In.Zone.old(z), i, lc, Lk.list.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

# One step
# --------

# the memory between two steps
def Held(+z: In.Zone, s: S.Pass) -> Data:
  match s:
    case S.Pass{+m, +top, +x, last}:
      Hp.Ex(S.Ws(), h => Hp.Ex(List<&2, Sp.Spot>, ns => Hp.Ex(Nat, j => Hp.Ex(Sp.Tree, q => Hp.Ex(List<&2, Bool>, es => Hp.Ex(Sp.Tree, zs => Sp.And(In.Inv(z, In.Phase{h, m, top, ns, x, j, q, es, zs}), S.If(last, Sp.Le(1n+x, top)))))))))

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# after a look with the old space's end at top and the local x: the old space is longer when the last word comes next
def Grew(s: S.Pass, +top: Nat, +x: Nat) -> Data:
  match s:
    case S.Pass{_, +top2, +x2, +last}:
      Sp.And({x2 == x : Nat}, Sp.Le(Nat.add(One(last), top), top2))

def Looked(+z: In.Zone, +end: Nat, +m: S.Ws(), +a: Nat, +top: Nat, +x: Nat) -> Data:
  Sp.And(S.Word.fine(Nt.Mem.get(m, a), m, top, In.Zone.lo(z), In.Zone.hi(z), end), Sp.And(Held(z, S.Pass.at(Nt.Mem.get(m, a), m, a, top, x, In.Zone.lo(z), In.Zone.hi(z))), Grew(S.Pass.at(Nt.Mem.get(m, a), m, a, top, x, In.Zone.lo(z), In.Zone.hi(z)), top, x)))

# what the memory after the look is for the next step
def Onward(+z: In.Zone, +i: Nat, +j: Nat, +b: Nat, +top: Nat, +x: Nat) -> Type:
  @+m2: S.Ws() -> @+top2: Nat -> @+last: Bool -> @+g: Sp.Le(Nat.add(One(last), top), top2) -> @n: Next(z, m2, top2, i, j, b) -> Held(z, S.Pass{m2, top2, x, last})

def in.at(z: In.Zone, +a: Nat, h: In.Zone.in(z, a)) -> Sp.And(Sp.Le(In.Zone.lo(z), a), Sp.Le(1n+a, In.Zone.hi(z))):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      h

def out.at(z: In.Zone, +a: Nat, h: In.Zone.out(z, a)) -> Sp.Alt(Sp.Le(1n+a, In.Zone.lo(z)), Sp.Le(In.Zone.hi(z), a)):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      h

def near(+a: Nat, +top: Nat, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +te: Sp.Le(top, end), n: Lk.Near(a, top)) -> {Nt.Nat.fits(a) == True{} : Bool}:
  match n:
    case Inl{e}:
      Ft.below(a, end, cap, K.le.trans(a, top, end, e, te))
    case Inr{f}:
      f

def next.room(+z: In.Zone, +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat, +end: Nat, +room: Sp.Le(In.Zone.ens(z), end), h: Next(z, m, top, i, j, b)) -> Sp.Le(top, end):
  (+hh, (+ns, (+q, (+es, (+zs, (inv, _)))))) = h
  Lk.within(z, hh, m, top, ns, i, j, q, es, zs, end, inv, room)

def looked(+z: In.Zone, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +room: Sp.Le(In.Zone.ens(z), end), +h: S.Ws(), +m: S.Ws(), +top: Nat, +i: Nat, +j: Nat, +b: Nat, +x: Nat, +te: Sp.Le(top, end), here: @+mv: In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b)) -> Next(z, m, top, i, j, b), on: Onward(z, i, j, b, top, x), s: Seen(z, h, m, top, i, j, b)) -> Looked(z, end, m, b, top, x):
  match s:
    case Inl{(+no, mv)}:
      (Inl{no}, (%Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(m, b), m, b, top, x, In.Zone.lo(z), In.Zone.hi(z)), S.Pass{m, top, x, False{}}, Co.at.plain(Nt.Mem.get(m, b), m, b, top, x, In.Zone.lo(z), In.Zone.hi(z), no)) : Sp.And(Held(z, _), Grew(_, top, x));
        (on(m, top, False{}, K.le.refl(top), here(mv)), ({==}, K.le.refl(top)))))
    case Inr{Inl{(+t, (+d, (+a, (+o, (+w, (ot, (nr, mv)))))))}}:
      +out = out.at(z, a, ot)
      (Inr{(t, (d, (a, (o, (w, Inl{(near(a, top, end, cap, te, nr), out)})))))},
        (%Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(m, b), m, b, top, x, In.Zone.lo(z), In.Zone.hi(z)), S.Pass{m, top, x, False{}}, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, b), Nt.Wd.ptr{t, d, a, o}, w) : {S.Pass.at(_, m, b, top, x, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{m, top, x, False{}} : S.Pass}; Co.at.past(t, d, a, o, m, b, top, x, In.Zone.lo(z), In.Zone.hi(z), out))) : Sp.And(Held(z, _), Grew(_, top, x));
          (on(m, top, False{}, K.le.refl(top), here(mv)), ({==}, K.le.refl(top)))))
    case Inr{Inr{(+t, (+d, (+a, (+o, (+w, (r, Inl{(+to, (+mark, (lto, nx)))}))))))}}:
      +rr = in.at(z, a, r)
      +l = L.fst(Sp.Le(In.Zone.lo(z), a), Sp.Le(1n+a, In.Zone.hi(z)), rr)
      +u = L.snd(Sp.Le(In.Zone.lo(z), a), Sp.Le(1n+a, In.Zone.hi(z)), rr)
      (Inr{(t, (d, (a, (o, (w, Inr{((l, u), Inl{(to, (mark, K.le.trans(1n+to, top, end, lto, te)))})})))))},
        (%Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(m, b), m, b, top, x, In.Zone.lo(z), In.Zone.hi(z)), S.Pass{Nt.Wds.set(m, b, Nt.Wd.ptr{t, d, to, o}), top, x, False{}}, Co.at.old(Nt.Mem.get(m, b), t, d, a, o, to, m, b, top, x, In.Zone.lo(z), In.Zone.hi(z), w, l, u, mark)) : Sp.And(Held(z, _), Grew(_, top, x));
          (on(Nt.Wds.set(m, b, Nt.Wd.ptr{t, d, to, o}), top, False{}, K.le.refl(top), nx), ({==}, K.le.refl(top)))))
    case Inr{Inr{(+t, (+d, (+a, (+o, (+w, (r, Inr{(+k, ((+quiet, +size), ((+some, (+lh, +la)), +nx)))}))))))}}:
      +rr = in.at(z, a, r)
      +l = L.fst(Sp.Le(In.Zone.lo(z), a), Sp.Le(1n+a, In.Zone.hi(z)), rr)
      +u = L.snd(Sp.Le(In.Zone.lo(z), a), Sp.Le(1n+a, In.Zone.hi(z)), rr)
      +m3 = Nt.Wds.set(Mv.Mem.moved(k, m, a, top), b, Nt.Wd.ptr{t, d, top, o})
      +g = L.le.both(1n, k, top, top, some, K.le.refl(top))
      (Inr{(t, (d, (a, (o, (w, Inr{((l, u), Inr{(k, ((quiet, size), (some, (lh, (la, next.room(z, m3, Nat.add(k, top), i, j, b, end, room, nx))))))})})))))},
        (%Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(m, b), m, b, top, x, In.Zone.lo(z), In.Zone.hi(z)), S.Pass{m3, Nat.add(k, top), x, True{}}, Co.at.new(Nt.Mem.get(m, b), t, d, a, o, k, m, b, top, x, In.Zone.lo(z), In.Zone.hi(z), w, l, u, quiet, size)) : Sp.And(Held(z, _), Grew(_, top, x));
          (on(m3, Nat.add(k, top), True{}, g, nx), ({==}, g))))

def if.last(b: Bool, +i: Nat, +top: Nat, +top2: Nat, +it: Sp.Le(1n+i, 1n+top), +g: Sp.Le(Nat.add(One(b), top), top2)) -> S.If(b, Sp.Le(1n+i, top2)):
  match b:
    case True{}:
      K.le.trans(1n+i, 1n+top, top2, it, g)
    case False{}:
      Unit{}

def stay.of(+z: In.Zone, +i: Nat, +j: Nat, +b: Nat, +top: Nat, +it: Sp.Le(i, top), +m2: S.Ws(), +top2: Nat, +last: Bool, +g: Sp.Le(Nat.add(One(last), top), top2), n: Next(z, m2, top2, i, j, b)) -> Held(z, S.Pass{m2, top2, i, last}):
  (+h, (+ns, (+q, (+es, (+zs, (inv, _)))))) = n
  (h, (ns, (j, (q, (es, (zs, (inv, if.last(last, i, top, top2, it, g))))))))

def skip.of(+z: In.Zone, +i: Nat, +j: Nat, +top: Nat, +it: Sp.Le(1n+i, top), +m2: S.Ws(), +top2: Nat, +last: Bool, +g: Sp.Le(Nat.add(One(last), top), top2), n: Next(z, m2, top2, i, j, i)) -> Held(z, S.Pass{m2, top2, 1n+i, last}):
  (+h, (+ns, (+q, (+es, (+zs, (inv, mv)))))) = n
  (h, (ns, (1n+j, (So.Tree.tail(q), (So.Flags.tail(es), (zs, (In.skip(z, h, m2, top2, ns, i, j, q, es, zs, inv, K.le.trans(1n+i, top, top2, it, K.le.trans(top, Nat.add(One(last), top), top2, L.le.up(One(last), top), g)), mv), if.last(last, 1n+i, top, top2, it, g))))))))

def on.stay(+z: In.Zone, +i: Nat, +j: Nat, +b: Nat, +top: Nat, +it: Sp.Le(i, top)) -> Onward(z, i, j, b, top, i):
  +m2 => +top2 => +last => +g => n => stay.of(z, i, j, b, top, it, m2, top2, last, g, n)

def on.skip(+z: In.Zone, +i: Nat, +j: Nat, +top: Nat, +it: Sp.Le(1n+i, top)) -> Onward(z, i, j, i, top, 1n+i):
  +m2 => +top2 => +last => +g => n => skip.of(z, i, j, top, it, m2, top2, last, g, n)

def Count(s: S.Pass, +ens: Nat, +n: Nat) -> Data:
  match s:
    case S.Pass{_, +top, +x, last}:
      Sp.Le(Nat.add(One(last), Nat.add(ens, ens)), Nat.add(n, Nat.add(top, x)))

def count.next(s: S.Pass, +ens: Nat, +p: Nat, +l: Nat, +top: Nat, +x: Nat, +x1: Nat, +ex: Sp.Le(1n+x, Nat.add(l, x1)), +h: Sp.Le(Nat.add(l, Nat.add(ens, ens)), 1n+Nat.add(p, Nat.add(top, x))), g: Grew(s, top, x1)) -> Count(s, ens, p):
  match s g:
    case S.Pass{_, +top2, +x2, +last} Tuple{+e, +le}:
      %Equal.sym(Nat, x2, x1, e) : Sp.Le(Nat.add(One(last), Nat.add(ens, ens)), Nat.add(p, Nat.add(top2, _)))
      L.lin([One(last), ens, p, top, x, l, top2, x1], L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{2n}, L.P{L.V{6n}, L.V{7n}}},
        [L.F{L.P{L.V{5n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}}, L.F{L.P{L.V{0n}, L.V{3n}}, L.V{6n}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.P{L.V{5n}, L.V{7n}}}], (h, (le, (ex, Unit{}))), {==})

# the step from s finds a word that does not stop the code, and leaves the memory right. p: the steps that are left
def Stepped(+z: In.Zone, +end: Nat, +s: S.Pass, +p: Nat) -> Data:
  Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), Sp.And(Held(z, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z))), Count(S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.ens(z), p)))

def stepped.of(+z: In.Zone, +end: Nat, +m: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +x1: Nat, +l: Nat, +p: Nat, +ex: Sp.Le(1n+x, Nat.add(l, x1)), +n: Sp.Le(Nat.add(l, Nat.add(In.Zone.ens(z), In.Zone.ens(z))), 1n+Nat.add(p, Nat.add(top, x))), h: Looked(z, end, m, a, top, x1)) ->
  Sp.And(S.Word.fine(Nt.Mem.get(m, a), m, top, In.Zone.lo(z), In.Zone.hi(z), end), Sp.And(Held(z, S.Pass.at(Nt.Mem.get(m, a), m, a, top, x1, In.Zone.lo(z), In.Zone.hi(z))), Count(S.Pass.at(Nt.Mem.get(m, a), m, a, top, x1, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.ens(z), p))):
  (f, (hd, g)) = h
  (f, (hd, count.next(S.Pass.at(Nt.Mem.get(m, a), m, a, top, x1, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.ens(z), p, l, top, x, x1, ex, n, g)))

def seen.at(+z: In.Zone, +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +y: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), l: Sc.Last(Sp.Tree.count(q), i, y)) -> Seen(z, h, m, top, i, j, y):
  (+c, (n, e)) = l
  %e : Seen(z, h, m, top, i, j, _)
  look(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, L.eq.le(1n+c, Sp.Tree.count(q), n))

def step.last(+z: In.Zone, +end: Nat, +fine: In.Zone.fine(z), +cap: Ft.Cap(Sp.Pages.most(), end), +room: Sp.Le(In.Zone.ens(z), end), +h: S.Ws(), +m: S.Ws(), top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +p: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +it: Sp.Le(1n+i, top),
  +n: Sp.Le(1n+Nat.add(In.Zone.ens(z), In.Zone.ens(z)), 1n+Nat.add(p, Nat.add(top, i)))) -> Stepped(z, end, S.Pass{m, top, i, True{}}, p):
  match top:
    case 0n:
      K.ff(Stepped(z, end, S.Pass{m, 0n, i, True{}}, p), it)
    case 1n+(+y):
      stepped.of(z, end, m, y, 1n+y, i, i, 1n, p, K.le.refl(1n+i), n,
        looked(z, end, cap, room, h, m, 1n+y, i, j, y, i, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, end, inv, room), mv => (h, (ns, (q, (es, (zs, (inv, mv)))))), on.stay(z, i, j, y, 1n+y, K.le.succ(i, y, it)),
          seen.at(z, h, m, 1n+y, ns, i, j, q, es, zs, y, fine, inv, Sc.last.of(Sp.Tree.count(q), i, y, Sc.ends.at(z, h, m, 1n+y, ns, i, j, q, es, zs, inv), it))))

def step.next(+z: In.Zone, +end: Nat, +fine: In.Zone.fine(z), +cap: Ft.Cap(Sp.Pages.most(), end), +room: Sp.Le(In.Zone.ens(z), end), +h: S.Ws(), +m: S.Ws(), +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +p: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +it: Sp.Le(1n+i, top),
  +n: Sp.Le(Nat.add(In.Zone.ens(z), In.Zone.ens(z)), 1n+Nat.add(p, Nat.add(top, i)))) -> Stepped(z, end, S.Pass{m, top, i, False{}}, p):
  stepped.of(z, end, m, i, top, i, 1n+i, 0n, p, K.le.refl(1n+i), n,
    looked(z, end, cap, room, h, m, top, i, j, i, 1n+i, Lk.within(z, h, m, top, ns, i, j, q, es, zs, end, inv, room), mv => (h, (ns, (q, (es, (zs, (inv, mv)))))), on.skip(z, i, j, top, it),
      look(z, h, m, top, ns, i, j, q, es, zs, 0n, fine, inv, L.lin([Sp.Tree.count(q), i, top], L.C{1n}, L.V{0n}, [L.F{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (L.eq.le(top, Nat.add(Sp.Tree.count(q), i), Sc.ends.at(z, h, m, top, ns, i, j, q, es, zs, inv)), (it, Unit{})), {==}))))

def step(s: S.Pass, +z: In.Zone, +end: Nat, +fine: In.Zone.fine(z), +cap: Ft.Cap(Sp.Pages.most(), end), +room: Sp.Le(In.Zone.ens(z), end), +p: Nat, held: Held(z, s), +n: Count(s, In.Zone.ens(z), 1n+p), +more: {S.Pass.more(s) == True{} : Bool}) -> Stepped(z, end, s, p):
  match s held:
    case S.Pass{+m, +top, +i, True{}} Tuple{+h, Tuple{+ns, Tuple{+j, Tuple{+q, Tuple{+es, Tuple{+zs, Tuple{+inv, +it}}}}}}}:
      step.last(z, end, fine, cap, room, h, m, top, ns, i, j, q, es, zs, p, inv, it, n)
    case S.Pass{+m, +top, +i, False{}} Tuple{+h, Tuple{+ns, Tuple{+j, Tuple{+q, Tuple{+es, Tuple{+zs, Tuple{+inv, _}}}}}}}:
      step.next(z, end, fine, cap, room, h, m, top, ns, i, j, q, es, zs, p, inv, K.lt.le(i, top, more), n)

# All steps
# ---------

# no step is left
def over(s: S.Pass, +z: In.Zone, held: Held(z, s), +n: Count(s, In.Zone.ens(z), 0n)) -> {S.Pass.more(s) == False{} : Bool}:
  match s held:
    case S.Pass{+m, +top, +i, True{}} Tuple{+h, Tuple{+ns, Tuple{+j, Tuple{+q, Tuple{+es, Tuple{+zs, Tuple{+inv, +it}}}}}}}:
      K.ff({True{} == False{} : Bool}, L.lin([In.Zone.ens(z), top, i], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}],
        (n, (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), (it, Unit{})))), {==}))
    case S.Pass{+m, +top, +i, False{}} Tuple{+h, Tuple{+ns, Tuple{+j, Tuple{+q, Tuple{+es, Tuple{+zs, Tuple{+inv, _}}}}}}}:
      O.not.lt(i, top, L.lin([In.Zone.ens(z), top, i], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.V{1n}, L.V{0n}}],
        (n, (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), Unit{}))), {==}))

def Fines(+z: In.Zone, +end: Nat, +n: Nat, +s: S.Pass) -> Data:
  Sp.And(S.Fine(n, s, In.Zone.lo(z), In.Zone.hi(z), end), {S.Pass.more(S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool})

def Fines.no(+z: In.Zone, +end: Nat, +p: Nat, +s: S.Pass, +e: {S.Pass.more(s) == False{} : Bool}) -> S.Fine(1n+p, s, In.Zone.lo(z), In.Zone.hi(z), end):
  %Equal.sym(Bool, S.Pass.more(s), False{}, e) : S.If(_, Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), S.Fine(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), end)))
  Unit{}

def fines.on(+z: In.Zone, +end: Nat, +p: Nat, +s: S.Pass, +e: {S.Pass.more(s) == True{} : Bool}, h: Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), Fines(z, end, p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z))))) -> Fines(z, end, 1n+p, s):
  (f, (g, w)) = h
  %Equal.sym(Bool, S.Pass.more(s), True{}, e) : Sp.And(S.If(_, Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), S.Fine(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), end))), {S.Pass.more(Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), s)) == False{} : Bool})
  ((f, g), w)

def fines.if(b: Bool, +z: In.Zone, +end: Nat, +p: Nat, +s: S.Pass, +e: {S.Pass.more(s) == b : Bool}, go: {S.Pass.more(s) == True{} : Bool} -> Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), Fines(z, end, p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z))))) -> Fines(z, end, 1n+p, s):
  match b:
    case True{}:
      fines.on(z, end, p, s, e, go(e))
    case False{}:
      (Fines.no(z, end, p, s, e), (%Equal.sym(Bool, S.Pass.more(s), False{}, e) : {S.Pass.more(Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), s)) == False{} : Bool}; e))

def fines.then(+z: In.Zone, +end: Nat, +p: Nat, +s: S.Pass, h: Stepped(z, end, s, p), rest: Held(z, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z))) -> Count(S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.ens(z), p) -> Fines(z, end, p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)))) -> Sp.And(S.Pass.fine(s, In.Zone.lo(z), In.Zone.hi(z), end), Fines(z, end, p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)))):
  (f, (hd, n)) = h
  (f, rest(hd)(n))

# LAW: while a scan runs on a right heap, each step finds a word that does not stop the code; and after n steps the scan is over, when n is as large as
# what the old space can still get, two times, with the words that wait
def fines(n: Nat, +z: In.Zone, +end: Nat, +fine: In.Zone.fine(z), +cap: Ft.Cap(Sp.Pages.most(), end), +room: Sp.Le(In.Zone.ens(z), end), +s: S.Pass, +held: Held(z, s), +c: Count(s, In.Zone.ens(z), n)) -> Fines(z, end, n, s):
  match n:
    case 0n:
      (Unit{}, over(s, z, held, c))
    case 1n+(+p):
      fines.if(S.Pass.more(s), z, end, p, s, {==}, +e => fines.then(z, end, p, s, step(s, z, end, fine, cap, room, p, held, c, e), hd => k => fines(p, z, end, fine, cap, room, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), hd, k)))
