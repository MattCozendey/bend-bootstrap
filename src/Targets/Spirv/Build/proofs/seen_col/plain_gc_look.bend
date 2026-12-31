# gc_look.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./plain_gc_inv.bend as In0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./plain_gc_move.bend as Mv0
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ../../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ./plain_gc_fresh.bend as Fr0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../../Compiler/Runtime/proofs/gc_fresh.bend as Fr
import ../../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm

def Env.call(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +u: Nat, +k: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, [w], Me0.Env.state(v, z, m, top), Me0.Env.fs(v))

def Went(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat, +h2: List<&2, Nt.Wd>, +ns2: List<&2, Sp.Spot>, +q2: Sp.Tree, +es2: List<&2, Bool>, +zs2: Sp.Tree) -> Data:
  +m3 = Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, o})
  Sp.And({Env.call(own9, v, z, Rt.Rt.move(), k, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Me0.Env.state(v, z, m2, top2)} : Nt.Res},
    Sp.And(In.Inv(z, In.Phase{h2, m3, top2, ns2, i, j, q2, es2, zs2}), Sp.And(Sp.Le(Nat.add(So.Due(q2, es2), top2), most), In.Moved.at(z, m3, Nt.Mem.get(h2, b), Nt.Mem.get(m3, b)))))

def Goes(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(m, b) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(In.Zone.in(z, a), Sp.And(Sp.Le(a, top),
    Hp.Ex(Nat, to => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, q2 => Hp.Ex(List<&2, Bool>, es2 => Hp.Ex(Sp.Tree, zs2 =>
      Sp.Alt(Went(own9, v, z, most, k, m, top, i, j, b, t, d, o, a, to, m2, top, h2, ns2, q2, es2, zs2),
        Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(own9, v, z, most, k, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))))))))))))))))))

def Case(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +k: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Sp.Alt(Me0.Plain(z, h, m, b), Sp.Alt(Me0.Out(z, h, m, top, b), Goes(own9, v, z, most, k, m, top, i, j, b)))

def order(+own9: Gv9.Low, z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In0.Zone.fine(own9, z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.And(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i))):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, _}, Tuple{fn, Tuple{fo, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}:
      In0.order(own9, lo, hi, at, ens, i, j, new, old, four, fn, fo, e)

def past(+own9: Gv9.Low, z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In0.Zone.fine(own9, z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +to: Nat, +k: Nat, +has: Sp.Spots.has(ns, to, k)) -> Sp.And(In.Zone.out(z, to), Sp.Le(1n+to, top)):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{_, Tuple{_, Tuple{Tuple{ha, _}, ab}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fit, _}}}}}:
      (Inr{K.le.trans(hi, at, to, ha, K.le.trans(at, base, to, ab, Wr.has.start(ns, base, top, to, k, fit, has)))}, Wr.has.below(ns, base, top, to, k, fit, has))

def look.early(+own9: Gv9.Low, +z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +to: Nat, +k: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +has: Sp.Spots.has(ns, to, k),
  +s: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i)))) -> Me0.Out(z, h, m, top, Nat.add(c, i)):
  (+u, (+e, (+x, (+y, (+uo, (g, (+v, (mk, _)))))))) = s
  +b = Nat.add(c, i)
  +ax = Equal.trans(Nat, a, Me0.Wd.adr(Nt.Mem.get(h, b)), x, Equal.sym(Nat, Me0.Wd.adr(Nt.Mem.get(h, b)), a, Equal.cong(Nt.Wd, Nat, r => Me0.Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, w)), Equal.cong(Nt.Wd, Nat, r => Me0.Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{u, e, x, uo}, g))
  +m1 = {(%Equal.sym(Nat, a, x, ax) : {Nt.Mem.get(m, _) == Nt.Wd.fwd{y} : Nt.Wd}; mk) : {Nt.Mem.get(m, a) == Nt.Wd.fwd{y} : Nt.Wd}}
  +ty = Equal.trans(Nat, to, Me0.Wd.adr(Nt.Mem.get(m, a)), y, Equal.sym(Nat, Me0.Wd.adr(Nt.Mem.get(m, a)), to, Equal.cong(Nt.Wd, Nat, r => Me0.Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{to}, mark)), Equal.cong(Nt.Wd, Nat, r => Me0.Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{y}, m1))
  +pa = past(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, has)
  (u, (e, (y, (uo, (v, ((%ty : In.Zone.out(z, _); L.fst(In.Zone.out(z, to), Sp.Le(1n+to, top), pa)), (Inl{(%ty : Sp.Le(_, top); K.le.trans(to, 1n+to, top, K.le.succ(to, to, K.le.refl(to)), L.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), pa)))}, Me0.moved.early(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), s))))))))

def run.old(+own9: Gv9.Low, v: Me0.Env, z: In.Zone, +s: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, fv: Me0.Env.fine(v), +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +la: Sp.Le(1n+a, Me0.Env.end(v)), +lb: Sp.Le(1n+to, Me0.Env.end(v)), +low9: Sp.Le(Gv9.Lo(own9), a)) ->
  {Env.call(own9, v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Me0.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Me0.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{f2, _}}}}:
      Mv0.move.old(own9, s, t, d, o, a, to, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx}, g, fs, f2, end, e, c, mark, la, lb, low9)

def run.new(+own9: Gv9.Low, v: Me0.Env, z: In.Zone, +s: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +k: Nat, fv: Me0.Env.fine(v), +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +la: Sp.Le(Nat.add(k, a), top), +hi1: Sp.Le(Nat.add(k, top), Me0.Env.end(v)), +two: Sp.Le(Gv9.Lo(own9), a), +lp: Sp.Le(k, s), +fr9: Gv9.Free(own9, top, k), +fa9: Gv9.Free(own9, a, 1n)) ->
  {Env.call(own9, v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Me0.Env.state(v, z, Mv.Mem.moved(k, m, a, top), Nat.add(k, top))} : Nt.Res}:
  match v z fv:
    case Me0.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{f2, Tuple{f3, _}}}}}:
      Mv0.move.cell(own9, s, t, d, o, a, k, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f2, f3, end, e, c, quiet, size, some, la, hi1, two, lp, fr9, fa9)

def high(+own9: Gv9.Low, +z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, fine: In0.Zone.fine(own9, z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.Le(In.Zone.hi(z), Nat.add(c, i)):
  K.le.trans(In.Zone.hi(z), i, Nat.add(c, i), L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv))), L.le.up(c, i))

def goes.old(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a), +la: Sp.Le(1n+a, top),
  +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +lto: Sp.Le(1n+to, top), +low9: Sp.Le(Gv9.Lo(own9), a)) -> Goes(own9, v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
  +b = Nat.add(c, i)
  +x = {Nt.Wd.ptr{t, d, to, o} : Nt.Wd}
  +le = Me0.within(z, h, m, top, ns, i, j, q, es, zs, Me0.Env.end(v), inv, room)
  +ea = Me0.early.of(z, m, Nt.Mem.get(h, b), t, d, o, a, to, w, mark, r)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), la),
    (to, (m, (h, (ns, (q, (So.Flags.set(es, c), (zs, Inl{(run.old(own9, v, z, s, m, top, t, d, o, a, to, fv, mark, K.le.trans(1n+a, top, Me0.Env.end(v), la, le), K.le.trans(1n+to, top, Me0.Env.end(v), lto, le), low9),
      (In0.early(own9, z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, x, Me0.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc), ea),
        (K.le.trans(Nat.add(So.Due(q, So.Flags.set(es, c)), top), Nat.add(So.Due(q, es), top), most, L.le.right(So.Due(q, So.Flags.set(es, c)), So.Due(q, es), top, So.due.set(q, es, c)), few),
          Me0.moved.now(z, h, m, b, x, high(own9, z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea))))}))))))))))))))

def longer(+own9: Gv9.Low, k: Nat, +v: Me0.Env, +z: In.Zone, +most: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, +m2: List<&2, Nt.Wd>, +h2: List<&2, Nt.Wd>, +ns2: List<&2, Sp.Spot>, +q2: Sp.Tree, +es2: List<&2, Bool>, +zs2: Sp.Tree, some: Sp.Le(1n, k),
  g: Went(own9, v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, Nat.add(k, top), h2, ns2, q2, es2, zs2)) -> Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(own9, v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))):
  match k:
    case 0n:
      K.ff(Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(own9, v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))), some)
    case 1n+(+p):
      (Nat.add(p, top), (L.le.up(p, top), g))

def goes.new(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a),
  +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +no: {So.Flags.at(es, c) == False{} : Bool}, +cell: Fr.Cell.fine(z, h, m, a, ks), +some: Sp.Le(1n, Sp.Tree.count(ks)),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +la: Sp.Le(Nat.add(Sp.Tree.count(ks), a), top), +lt: Sp.Le(1n+a, top),
  +two: Sp.Le(Gv9.Lo(own9), a), +lp: Sp.Le(Sp.Tree.count(ks), s), +zf9: Gv9.Far(own9, z)) -> Goes(own9, v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
  +b = Nat.add(c, i)
  +k = Sp.Tree.count(ks)
  +x = {Nt.Wd.ptr{t, d, top, o} : Nt.Wd}
  +h1 = Cp.Copied(k, h, a, top)
  +m1 = Mv.Mem.moved(k, m, a, top)
  +ns1 = {Con{Sp.Spot{top, k}, ns} : List<&2, Sp.Spot>}
  +q1 = Li.Tree.app(q, ks)
  +e1 = So.Flags.app(es, So.Flags.no(k))
  +z1 = Li.Tree.app(zs, ks)
  +inv1 = Fr0.fresh(own9, z, h, m, top, ns, i, j, q, es, zs, c, lc, fine, inv, a, ks, cell, t, d, ex)
  +ub = Me0.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +w1 = Equal.trans(Nt.Wd, Nt.Mem.get(h1, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, M.get.low(Hp.Mem.words(k, h, a), h, top, b, ub), w)
  +ea = Me0.early.of(z, m1, Nt.Mem.get(h1, b), t, d, o, a, top, w1, M.get.same(Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}), r)
  +inv2 = In0.early(own9, z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, c, fine, inv1, x, K.le.trans(1n+b, top, Nat.add(k, top), ub, L.le.up(k, top)), ea)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), lt),
    (top, (m1, (h1, (ns1, (q1, (So.Flags.set(e1, c), (z1, Inr{longer(own9, k, v, z, most, 1n+s, m, top, i, j, b, t, d, o, a, top, m1, h1, ns1, q1, So.Flags.set(e1, c), z1, some,
      (run.new(own9, v, z, s, m, top, t, d, o, a, k, fv, quiet, size, some, la, Me0.within(z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, Me0.Env.end(v), inv1, room), two, lp, Gv9.zone.slot(own9, z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, top, k, zf9, inv1, K.le.trans(i, 1n+b, top, L.le.up(1n+c, i), ub), K.le.refl(Nat.add(k, top))), Gv9.zone.cell(own9, z, a, zf9, r)),
        (inv2, (L.lin([k, Sp.Tree.words(ks), So.Due(q1, So.Flags.set(e1, c)), So.Due(q, es), top, most], L.P{L.V{2n}, L.P{L.V{0n}, L.V{4n}}}, L.V{5n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.P{L.V{3n}, L.V{1n}}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}],
            (So.due.early(q, es, c, ks, Sp.Tree.cell{t, d, ks}, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, ex, no, Me0.soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)), (few, Unit{})), {==}),
          Me0.moved.now(z, h1, m1, b, x, high(own9, z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea)))))}))))))))))))))

def Places(+own9: Gv9.Low, +z: In.Zone, +top: Nat, +a: Nat, +k: Nat) -> Data:
  Sp.And(In.Zone.in(z, a), Sp.And(Sp.Le(Nat.add(k, a), In.Zone.hi(z)), Sp.And(Sp.Le(Nat.add(k, a), top), Sp.And(Sp.Le(1n+a, top), Sp.Le(Gv9.Lo(own9), a)))))

def in.of(+own9: Gv9.Low, +z: In.Zone, -top: Nat, +a: Nat, -k: Nat, p: Places(own9, z, top, a, k)) -> In.Zone.in(z, a):
  (r, _) = p
  r

def fits.of(+own9: Gv9.Low, +z: In.Zone, -top: Nat, +a: Nat, +k: Nat, p: Places(own9, z, top, a, k)) -> Sp.Le(Nat.add(k, a), In.Zone.hi(z)):
  (_, (r, _)) = p
  r

def ends.of(+own9: Gv9.Low, +z: In.Zone, +top: Nat, +a: Nat, +k: Nat, p: Places(own9, z, top, a, k)) -> Sp.Le(Nat.add(k, a), top):
  (_, (_, (r, _))) = p
  r

def below.of(+own9: Gv9.Low, +z: In.Zone, +top: Nat, +a: Nat, -k: Nat, p: Places(own9, z, top, a, k)) -> Sp.Le(1n+a, top):
  (_, (_, (_, (r, _)))) = p
  r

def above.of(+own9: Gv9.Low, +z: In.Zone, -top: Nat, +a: Nat, -k: Nat, p: Places(own9, z, top, a, k)) -> Sp.Le(Gv9.Lo(own9), a):
  (_, (_, (_, (_, r)))) = p
  r

def new.places(+own9: Gv9.Low, z: In.Zone, +top: Nat, +i: Nat, +it: Sp.Le(i, top), +a: Nat, +k: Nat, +fine: In0.Zone.fine(own9, z), +hh: Sp.Le(In.Zone.hi(z), i), +has: Sp.Spots.has(In.Zone.new(z), a, k)) -> Places(own9, z, top, a, k):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _, _} Tuple{Tuple{four, _}, Tuple{fn, _}}:
      +e = Wr.has.end(new, lo, hi, a, k, fn, has)
      +st = Wr.has.start(new, lo, hi, a, k, fn, has)
      +be = Wr.has.below(new, lo, hi, a, k, fn, has)
      +ht = K.le.trans(hi, i, top, hh, it)
      ((st, be), (e, (K.le.trans(Nat.add(k, a), hi, top, e, ht), (K.le.trans(1n+a, hi, top, be, ht), K.le.trans(Gv9.Lo(own9), lo, a, four, st)))))

def look.moved(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +hb: Sp.Spots.has(ns, to, Sp.Tree.count(ks)),
  e: Bool, sw: So.Waits(e, In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i)))) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match e:
    case True{}:
      Inr{Inl{look.early(own9, z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, t, d, o, a, w, to, Sp.Tree.count(ks), mark, hb, sw)}}
    case False{}:
      +k = Sp.Tree.count(ks)
      +ub = Me0.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
      +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub)
      +pl = new.places(own9, z, top, i, it, a, k, fine, L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has)
      Inr{Inr{goes.old(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, a, w, in.of(own9, z, top, a, k, pl), below.of(own9, z, top, a, k, pl), sw, to, mark, L.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), past(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, hb)), above.of(own9, z, top, a, k, pl))}}

def look.new(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +ws: {Hp.Mem.words(Sp.Tree.count(ks), m, a) == Hp.Mem.words(Sp.Tree.count(ks), h, a) : List<&2, Nt.Wd>}, +zf9: Gv9.Far(own9, z)) -> Goes(own9, v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
  +k = Sp.Tree.count(ks)
  +b = Nat.add(c, i)
  +ub = Me0.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +it = K.le.trans(i, 1n+b, top, L.le.up(1n+c, i), ub)
  +pl = new.places(own9, z, top, i, it, a, k, fine, L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has)
  +g = Kp.words.first(k, h, m, a, some, ws)
  +qu = Me0.quiet.of(m, h, a, g, Hd.first.quiet(ks, h, In.Zone.new(z), In.Zone.old(z), a, some, kids))
  +q1 = L.fst({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu)
  +fl = Me0.flag.no(So.Flags.at(es, c), In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), t, d, o, a, w, q1, So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, Me0.soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))
  goes.new(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, a, w, in.of(own9, z, top, a, k, pl), L.fst({Nt.Mem.get(m, b) == Nt.Mem.get(h, b) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl), ks, ex, L.snd({Nt.Mem.get(m, b) == Nt.Mem.get(h, b) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl),
    Me0.cell.fine(z, h, m, a, ks, has, some, ws, q1, kids), some, L.snd({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), Me0.size.at(t, m, h, a, k, g, size), ends.of(own9, z, top, a, k, pl), below.of(own9, z, top, a, k, pl), above.of(own9, z, top, a, k, pl),
    K.le.trans(k, In.Zone.hi(z), s, K.le.trans(k, Nat.add(k, a), In.Zone.hi(z), (%K.add.comm(a, k) : Sp.Le(k, _); L.le.up(a, k)), fits.of(own9, z, top, a, k, pl)), deep), zf9)

def look.in(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, ca: Mk.Cell.at(a, Sp.Tree.count(ks), m, h, ns), +zf9: Gv9.Far(own9, z)) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match ca:
    case Inl{ws}:
      Inr{Inr{look.new(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, has, some, kids, size, ws, zf9)}}
    case Inr{(+to, (mark, (hb, _)))}:
      look.moved(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, ks, a, w, has, to, mark, hb, So.Flags.at(es, c), So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, Me0.soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

def stays.old(+own9: Gv9.Low, z: In.Zone, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +i: Nat, +top: Nat, fine: In0.Zone.fine(own9, z), +has: Sp.Spots.has(In.Zone.old(z), a, k), ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Me0.Near(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, +ens, _, +old, _, +fl, _} Tuple{_, Tuple{_, Tuple{+fo, _}}}:
      +out = L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo)
      (Sm.out.first(lo, hi, a, k, some, Sm.off.has(old, lo, hi, a, k, Sm.off.far(old, lo, hi, at, ens, out), has)), Me0.near.up(a, at, top, K.le.trans(at, i, top, ai, it), Sm.far.end(old, lo, hi, at, ens, a, k, out, has)))

def stays.frame(+own9: Gv9.Low, z: In.Zone, -a: Nat, +i: Nat, +top: Nat, +fine: In0.Zone.fine(own9, z), g: {a == Rt.Bottom.frame() : Nat}, ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Me0.Near(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, +ens, +new, +old, _, +fl, _} Tuple{Tuple{four, _}, Tuple{fn, Tuple{fo, _}}}:
      +fr9 = Gv9.four(own9, lo, four)
      %Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.And(Sp.Alt(Sp.Le(1n+_, lo), Sp.Le(hi, _)), Me0.Near(_, top))
      (Inl{K.le.trans(3n, 4n, lo, {==}, fr9)}, Inl{K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, lo, top, fr9, K.le.trans(lo, hi, top, Wr.fit.le(new, lo, hi, fn), K.le.trans(hi, at, top, L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), K.le.trans(at, i, top, ai, it)))))})

def look.where(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(ks)), +it: Sp.Le(i, top), +ai: Sp.Le(In.Zone.at(z), i),
  wh: Kp.Where(t, ks, h, In.Zone.new(z), In.Zone.old(z), a), +zf9: Gv9.Far(own9, z)) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match wh:
    case Inl{(+has, kids)}:
      look.in(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, has, some, kids, size, Mk.cells.at(In.Zone.new(z), a, Sp.Tree.count(ks), m, h, ns, Me0.cells.of(z, h, m, top, ns, i, j, q, es, zs, inv), has), zf9)
    case Inr{Inl{(has, _)}}:
      Inr{Inl{Me0.look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, stays.old(own9, z, a, Sp.Tree.count(ks), some, i, top, fine, has, ai, it))}}
    case Inr{Inr{(_, (g, _))}}:
      Inr{Inl{Me0.look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, stays.frame(own9, z, a, i, top, fine, g, ai, it))}}

def look.cell(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree},
  cl: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, h, In.Zone.new(z), In.Zone.old(z), a)))), +zf9: Gv9.Far(own9, z)) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  (+a, (+o, (+w, (+size, (+some, wh))))) = cl
  +ub = Me0.under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub)
  +ai = L.snd(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(own9, z, h, m, top, ns, i, j, q, es, zs, fine, inv)))
  look.where(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, size, some, it, ai, wh, zf9)

def look.tree(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), x: Sp.Tree, +ex: {So.Tree.at(q, c) == x : Sp.Tree}, hx: Sp.Holds(x, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i))), +zf9: Gv9.Far(own9, z)) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match x:
    case Sp.Tree.leaf{+u}:
      Inl{Me0.look.leaf(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, L.snd({u == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, Nat.add(c, i))) == True{} : Bool}, hx))}
    case Sp.Tree.cell{+t, +d, +ks}:
      look.cell(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, ks, ex, Kp.cell.inv(t, d, ks, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)), hx), zf9)
    case Sp.Tree.nil{}:
      Empty.absurd(Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx)
    case Sp.Tree.con{_, _}:
      Empty.absurd(Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx)

def look(+own9: Gv9.Low, +v: Me0.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Me0.Env.fine(v), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Me0.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +zf9: Gv9.Far(own9, z)) -> Case(own9, v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  look.tree(own9, v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, So.Tree.at(q, c), {==}, So.holds.at(q, c, h, In.Zone.new(z), In.Zone.old(z), i, lc, Me0.list.of(z, h, m, top, ns, i, j, q, es, zs, inv)), zf9)
