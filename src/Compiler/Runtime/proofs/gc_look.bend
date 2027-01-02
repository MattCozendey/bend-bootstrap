# collector: what a word that waits is
# ====================================
#
# A word that waits is no pointer; or one to a cell that stays, or has moved with the word
# already; or its cell moves now, or has moved. Rt.scan and Rt.follow both look at one so.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_marks.bend as Mk
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_soon.bend as So
import ./gc_inv.bend as In
import ./gc_fresh.bend as Fr
import ../../../Shared/proofs/split.bend as By

# The machine around a scan
# -------------------------

# the registers that a scan does not read, the engine, the program, and the end of the
# memory
type Env is Data:
  Env{hp: Nat, lim: Nat, full: Nat, en: Nat, next: Nt.Wd, g: Hp.Eng, fs: List<&2, Nt.Fun>, end: Nat}

def Env.fine(v: Env) -> Data:
  match v:
    case Env{_, _, _, _, _, +g, +fs, +end}:
      Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>},
        Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
          {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>})))))

def Env.end(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, _, end}:
      end

# the state with the memory m while the cells between lo and hi move, up to top
def Env.state(v: Env, z: In.Zone, m: List<&2, Nt.Wd>, top: Nat) -> Nt.State:
  match v z:
    case Env{hp, lim, full, en, next, +g, _, _} In.Zone{lo, hi, _, _, _, _, _, _, _}:
      Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)

# a call of the runtime's function u with one word
def Env.call(+v: Env, +z: In.Zone, +u: Nat, +k: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{u}, [w], Env.state(v, z, m, top), {\{Env: _ => _ => _ => _ => _ => _ => fs => _ => fs; \{}} : @v2: Env -> List<&2, Nt.Fun>}(v))

# Cases
# -----

# the word at b, once it is w and its cell has moved with the word, and the old space ends at top2
def Went(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat, +h2: List<&2, Nt.Wd>, +ns2: List<&2, Sp.Spot>, +q2: Sp.Tree, +es2: List<&2, Bool>, +zs2: Sp.Tree) -> Data:
  +m3 = Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, o})
  Sp.And({Env.call(v, z, Rt.Rt.move(), k, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Env.state(v, z, m2, top2)} : Nt.Res},
    Sp.And(In.Inv(z, In.Phase{h2, m3, top2, ns2, i, j, q2, es2, zs2}), Sp.And(Sp.Le(Nat.add(So.Due(q2, es2), top2), most), In.Moved.at(z, m3, Nt.Mem.get(h2, b), Nt.Mem.get(m3, b)))))

def Plain(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +b: Nat) -> Data:
  Sp.And({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, b), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b)))

def Out(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +b: Nat) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(m, b) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(In.Zone.out(z, a), Sp.And(Sp.Le(a, top), In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b)))))))))

def Goes(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(m, b) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(In.Zone.in(z, a), Sp.And(Sp.Le(a, top),
    Hp.Ex(Nat, to => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, q2 => Hp.Ex(List<&2, Bool>, es2 => Hp.Ex(Sp.Tree, zs2 =>
      Sp.Alt(Went(v, z, most, k, m, top, i, j, b, t, d, o, a, to, m2, top, h2, ns2, q2, es2, zs2),
        Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(v, z, most, k, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))))))))))))))))))

def Case(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat) -> Data:
  Sp.Alt(Plain(z, h, m, b), Sp.Alt(Out(z, h, m, top, b), Goes(v, z, most, k, m, top, i, j, b)))

# Places
# ------

# the word c of those that wait is below top
def under(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q))) -> Sp.Le(1n+Nat.add(c, i), top):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      L.le([c, i, top, Sp.Tree.count(q)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (lc, (L.eq.le(Nat.add(Sp.Tree.count(q), i), top, n), {==})))

def order(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.And(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i))):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, _, _, +new, +old, _, _} Tuple{four, Tuple{fn, Tuple{fo, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}:
      In.order(lo, hi, at, i, j, new, old, four, fn, fo, e)

# top is in the memory
def within(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +end: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), room: Sp.Le(In.Zone.ens(z), end)) -> Sp.Le(top, end):
  match z inv:
    case In.Zone{_, _, _, _, +ens, +new, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, _}}}}}}:
      K.le.trans(top, ens, end, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), room)

def soon.of(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> So.Soon(q, es, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}:
      s

def list.of(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.Holds.list(q, h, In.Zone.new(z), In.Zone.old(z), i):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{hq, _}}}}}}}}}}}:
      hq

# a new place is past the cells that move, and below top
def past(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +to: Nat, +k: Nat, +has: Sp.Spots.has(ns, to, k)) -> Sp.And(In.Zone.out(z, to), Sp.Le(1n+to, top)):
  match z fine inv:
    case In.Zone{_, +hi, +at, +base, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{ha, _}, ab}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fit, _}}}}}:
      (Inr{K.le.trans(hi, at, to, ha, K.le.trans(at, base, to, ab, Wr.has.start(ns, base, top, to, k, fit, has)))}, Wr.has.below(ns, base, top, to, k, fit, has))

# Words that are as they were
# ---------------------------

def Wd.adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case Nt.Wd.fwd{a}:
      a
    case _:
      0n

def waits.still(e: Bool, +lo: Nat, +hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, still: Hd.Still(lo, hi, w), s: So.Waits(e, lo, hi, f, w, v)) -> {v == w : Nt.Wd}:
  match e:
    case False{}:
      s
    case True{}:
      (+t, (+d, (+a, (+b, (+o, (g, (_, (_, (from, to))))))))) = s
      Empty.absurd({v == w : Nt.Wd}, {\{Inl: h => K.ff(Empty, L.le([a], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], L.C{1n}, L.C{0n}, (K.le.trans(1n+a, lo, a, h, from), {==}))); \{Inr: h => K.ff(Empty, L.le([a], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], L.C{1n}, L.C{0n}, (K.le.trans(1n+a, hi, a, to, h), {==}))); \{}}} : @still2: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)) -> Empty}((%g : Hd.Still(lo, hi, _); still)))

# what a word that waits holds
def same.at(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), still: Hd.Still(In.Zone.lo(z), In.Zone.hi(z), Nt.Mem.get(h, Nat.add(c, i)))) -> {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}:
  +b = Nat.add(c, i)
  waits.still(So.Flags.at(es, c), In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), still, So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

def moved.still(z: In.Zone, -m: List<&2, Nt.Wd>, +w: Nt.Wd, -v: Nt.Wd, e: {v == w : Nt.Wd}, s: Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w)) -> In.Moved.at(z, m, w, v):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _}:
      Inl{(e, s)}

def moved.early(z: In.Zone, -m: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, e: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, w, v)) -> In.Moved.at(z, m, w, v):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _}:
      Inr{e}

# a pointer to a cell that stays
def look.out(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, two: Sp.And(In.Zone.out(z, a), Sp.Le(a, top))) -> Out(z, h, m, top, Nat.add(c, i)):
  (+zo, la) = two
  +b = Nat.add(c, i)
  +still = {(%Equal.sym(Nt.Wd, Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, w) : Hd.Still(In.Zone.lo(z), In.Zone.hi(z), _); {\{In.Zone: _ => _ => _ => _ => _ => _ => _ => _ => _ => o2 => o2; \{}} : @z2: In.Zone -> @o2: In.Zone.out(z2, a) -> Hd.Still(In.Zone.lo(z2), In.Zone.hi(z2), Nt.Wd.ptr{t, d, a, o})}(z, zo)) : Hd.Still(In.Zone.lo(z), In.Zone.hi(z), Nt.Mem.get(h, b))}
  +e = same.at(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, still)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, e, w), (zo, (la, moved.still(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), e, still))))))))

# Cells that move
# ---------------

# the word at b, just after it was written
def moved.now(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +b: Nat, +v: Nt.Wd, +hb: Sp.Le(In.Zone.hi(z), b), +w: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), v)) -> In.Moved.at(z, Nt.Wds.set(m, b, v), Nt.Mem.get(h, b), Nt.Mem.get(Nt.Wds.set(m, b, v), b)):
  +m2 = Nt.Wds.set(m, b, v)
  moved.early(z, m2, Nt.Mem.get(h, b), Nt.Mem.get(m2, b), (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, b), v, M.get.same(m, b, v)) : So.Early(In.Zone.lo(z), In.Zone.hi(z), m2, Nt.Mem.get(h, b), _); So.early.put(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), v, [v], b, hb, w)))

def early.of(z: In.Zone, -m: List<&2, Nt.Wd>, -w: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, r: In.Zone.in(z, a)) -> So.Early(In.Zone.lo(z), In.Zone.hi(z), m, w, Nt.Wd.ptr{t, d, to, o}):
  match z r:
    case In.Zone{_, _, _, _, _, _, _, _, _} r0:
      (t, (d, (a, (to, (o, (e, ({==}, (mark, r0))))))))

def high(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.Le(In.Zone.hi(z), Nat.add(c, i)):
  K.le.trans(In.Zone.hi(z), i, Nat.add(c, i), K.p2.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), K.p2.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), L.le.up(c, i))

# the places of a cell that moves
def Places(+z: In.Zone, +top: Nat, +a: Nat, +k: Nat) -> Data:
  Sp.And(In.Zone.in(z, a), Sp.And(Sp.Le(Nat.add(k, a), In.Zone.hi(z)), Sp.And(Sp.Le(Nat.add(k, a), top), Sp.And(Sp.Le(1n+a, top), Sp.Le(2n, a)))))

def in.of(+z: In.Zone, -top: Nat, +a: Nat, -k: Nat, p: Places(z, top, a, k)) -> In.Zone.in(z, a):
  (r, _) = p
  r

def below.of(+z: In.Zone, +top: Nat, +a: Nat, -k: Nat, p: Places(z, top, a, k)) -> Sp.Le(1n+a, top):
  (_, (_, (_, (r, _)))) = p
  r

def new.places(z: In.Zone, +top: Nat, +i: Nat, +it: Sp.Le(i, top), +a: Nat, +k: Nat, +fine: In.Zone.fine(z), +hh: Sp.Le(In.Zone.hi(z), i), +has: Sp.Spots.has(In.Zone.new(z), a, k)) -> Places(z, top, a, k):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _} Tuple{four, Tuple{fn, _}}:
      +e = Wr.has.end(new, lo, hi, a, k, fn, has)
      +st = Wr.has.start(new, lo, hi, a, k, fn, has)
      +be = Wr.has.below(new, lo, hi, a, k, fn, has)
      +ht = K.le.trans(hi, i, top, hh, it)
      ((st, be), (e, (K.le.trans(Nat.add(k, a), hi, top, e, ht), (K.le.trans(1n+a, hi, top, be, ht), K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, lo, a, four, st))))))

# FACT
def look(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s)) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  {\{Sp.Tree.leaf: +u => +ex2 => hx2 => Inl{(+w = Nt.Mem.get(h, Nat.add(c, i)); +v2 = Nt.Mem.get(m, Nat.add(c, i)); +pl = Hd.plain.still(In.Zone.lo(z), In.Zone.hi(z), w, K.p2.snd({u == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, Nat.add(c, i))) == True{} : Bool}, hx2)); +still = K.p2.snd({Nt.Test.run(Nt.Test.ptr{}, w, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w), pl); +e = same.at(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, still); ((%Equal.sym(Nt.Wd, v2, w, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}; K.p2.fst({Nt.Test.run(Nt.Test.ptr{}, w, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w), pl) : {Nt.Test.run(Nt.Test.ptr{}, v2, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}), moved.still(z, m, w, v2, e, still)))}; \{Sp.Tree.cell: +t => +d => +ks => +ex2 => hx2 => {\{Tuple: +a => \{Tuple: +o => \{Tuple: +w2 => \{Tuple: +size => \{Tuple: +some => wh => (+ub = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc); +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub); +ai = K.p2.snd(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), K.p2.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))); {\{Inl: \{Tuple: +has => +kids => {\{Inl: +ws => Inr{Inr{(+k5 = Sp.Tree.count(ks); +b3 = Nat.add(c, i); +ub3 = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc); +it2 = K.le.trans(i, 1n+b3, top, L.le.up(1n+c, i), ub3); +pl2 = new.places(z, top, i, it2, a, k5, fine, K.p2.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), K.p2.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has); +g4 = Kp.words.first(k5, h, m, a, some, ws); +qu = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), g4) : Hd.Quiet(_); Hd.first.quiet(ks, h, In.Zone.new(z), In.Zone.old(z), a, some, kids)) : Hd.Quiet(Nt.Mem.get(m, a))}; +q1 = K.p2.fst({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu); +fl = {\{False: s22 => (s22, {==}); \{True: \{Tuple: +u2 => \{Tuple: +f => \{Tuple: +x22 => \{Tuple: +y2 => \{Tuple: +uo2 => \{Tuple: +k4 => \{Tuple: _ => \{Tuple: +mk2 => _ => (+ax2 = Equal.trans(Nat, a, Wd.adr(Nt.Mem.get(h, b3)), x22, Equal.sym(Nat, Wd.adr(Nt.Mem.get(h, b3)), a, Equal.cong(Nt.Wd, Nat, r5 => Wd.adr(r5), Nt.Mem.get(h, b3), Nt.Wd.ptr{t, d, a, o}, w2)), Equal.cong(Nt.Wd, Nat, r5 => Wd.adr(r5), Nt.Mem.get(h, b3), Nt.Wd.ptr{u2, f, x22, uo2}, k4)); K.ft(Sp.And({Nt.Mem.get(m, b3) == Nt.Mem.get(h, b3) : Nt.Wd}, {True{} == False{} : Bool}), (%mk2 : {Hd.Wd.is_fwd(_) == False{} : Bool}; (%ax2 : {Hd.Wd.is_fwd(Nt.Mem.get(m, _)) == False{} : Bool}; q1) : {Hd.Wd.is_fwd(Nt.Wd.fwd{y2}) == False{} : Bool}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @e22: Bool -> @s22: So.Waits(e22, In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b3), Nt.Mem.get(m, b3)) -> Sp.And({Nt.Mem.get(m, b3) == Nt.Mem.get(h, b3) : Nt.Wd}, {e22 == False{} : Bool})}(So.Flags.at(es, c), So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv))); +b22 = Nat.add(c, i); +k3 = Sp.Tree.count(ks); +x3 = {Nt.Wd.ptr{t, d, top, o} : Nt.Wd}; +h1 = Cp.Copied(k3, h, a, top); +m12 = Mv.Mem.moved(k3, m, a, top); +ns1 = {Con{Sp.Spot{top, k3}, ns} : List<&2, Sp.Spot>}; +q12 = Li.Tree.app(q, ks); +e1 = So.Flags.app(es, So.Flags.no(k3)); +z1 = Li.Tree.app(zs, ks); +inv1 = Fr.fresh(z, h, m, top, ns, i, j, q, es, zs, c, lc, fine, inv, a, ks, {\{In.Zone: _ => _ => _ => _ => _ => _ => _ => _ => _ => has2 => kids2 => (has2, (some, (ws, (q1, kids2)))); \{}} : @z3: In.Zone -> @has2: Sp.Spots.has(In.Zone.new(z3), a, Sp.Tree.count(ks)) -> @kids2: Sp.Holds.list(ks, h, In.Zone.new(z3), In.Zone.old(z3), a) -> Fr.Cell.fine(z3, h, m, a, ks)}(z, has, kids), t, d, ex2); +ub2 = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc); +w1 = Equal.trans(Nt.Wd, Nt.Mem.get(h1, b22), Nt.Mem.get(h, b22), Nt.Wd.ptr{t, d, a, o}, M.get.low(Hp.Mem.words(k3, h, a), h, top, b22, ub2), w2); +ea2 = early.of(z, m12, Nt.Mem.get(h1, b22), t, d, o, a, top, w1, M.get.same(Cp.Copied(k3, m, a, top), a, Nt.Wd.fwd{top}), in.of(z, top, a, k5, pl2)); +inv22 = In.early(z, h1, m12, Nat.add(k3, top), ns1, i, j, q12, e1, z1, c, fine, inv1, x3, K.le.trans(1n+b22, top, Nat.add(k3, top), ub2, L.le.up(k3, top)), ea2); (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b22), Nt.Mem.get(h, b22), Nt.Wd.ptr{t, d, a, o}, K.p2.fst({Nt.Mem.get(m, b3) == Nt.Mem.get(h, b3) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl), w2), (in.of(z, top, a, k5, pl2), (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), below.of(z, top, a, k5, pl2)), (top, (m12, (h1, (ns1, (q12, (So.Flags.set(e1, c), (z1, Inr{By.nat(k3, k2 => @some2: Sp.Le(1n, k2) -> @g3: Went(v, z, most, 1n+s, m, top, i, j, b22, t, d, o, a, top, m12, Nat.add(k2, top), h1, ns1, q12, So.Flags.set(e1, c), z1) -> Hp.Ex(Nat, y3 => Sp.And(Sp.Le(top, y3), Went(v, z, most, 1n+s, m, top, i, j, b22, t, d, o, a, top, m12, 1n+y3, h1, ns1, q12, So.Flags.set(e1, c), z1))), some2 => g3 => K.ff(Hp.Ex(Nat, y3 => Sp.And(Sp.Le(top, y3), Went(v, z, most, 1n+s, m, top, i, j, b22, t, d, o, a, top, m12, 1n+y3, h1, ns1, q12, So.Flags.set(e1, c), z1))), some2), +p => some2 => g3 => (Nat.add(p, top), (L.le.up(p, top), g3)))(some)(({\{Env: +hp2 => +lim2 => +full2 => +en2 => +nx2 => +g22 => +fs2 => +end2 => \{In.Zone: +lo2 => +hi2 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e4 => \{Tuple: +c22 => \{Tuple: _ => \{Tuple: f22 => \{Tuple: f3 => _ => +hi12 => Mv.move.cell(s, t, d, o, a, k3, m, hp2, lim2, Nt.Wd.adr{lo2}, Nt.Wd.adr{hi2}, top, full2, en2, nx2, g22, fs2, f22, f3, end2, e4, c22, K.p2.snd({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), g4) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k5}} : Maybe<&2, Nt.Wd>}; size), some, {\{Tuple: _ => \{Tuple: _ => \{Tuple: r3 => _ => r3; \{}}; \{}}; \{}} : @p3: Places(z, top, a, k5) -> Sp.Le(Nat.add(k5, a), top)}(pl2), hi12, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => r4 => r4; \{}}; \{}}; \{}}; \{}} : @p4: Places(z, top, a, k5) -> Sp.Le(2n, a)}(pl2), K.le.trans(k5, In.Zone.hi(z), s, K.le.trans(k5, Nat.add(k5, a), In.Zone.hi(z), (%K.add.comm(a, k5) : Sp.Le(k5, _); L.le.up(a, k5)), {\{Tuple: _ => \{Tuple: r2 => _ => r2; \{}}; \{}} : @p2: Places(z, top, a, k5) -> Sp.Le(Nat.add(k5, a), In.Zone.hi(z))}(pl2)), deep)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v23: Env -> @z22: In.Zone -> @fv22: Env.fine(v23) -> @+hi12: Sp.Le(Nat.add(k3, top), Env.end(v23)) -> {Env.call(v23, z22, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Env.state(v23, z22, Mv.Mem.moved(k3, m, a, top), Nat.add(k3, top))} : Nt.Res}}(v, z, fv, within(z, h1, m12, Nat.add(k3, top), ns1, i, j, q12, e1, z1, Env.end(v), inv1, room)), (inv22, (L.le([k3, Sp.Tree.words(ks), So.Due(q12, So.Flags.set(e1, c)), So.Due(q, es), top, most], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.P{L.V{3n}, L.V{1n}}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}], L.P{L.V{2n}, L.P{L.V{0n}, L.V{4n}}}, L.V{5n}, (So.due.early(q, es, c, ks, Sp.Tree.cell{t, d, ks}, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, ex2, K.p2.snd({Nt.Mem.get(m, b3) == Nt.Mem.get(h, b3) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl), soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)), (few, {==}))), moved.now(z, h1, m12, b22, x3, high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea2)))))})))))))))))))))}}; \{Inr: \{Tuple: +to => \{Tuple: +mark => \{Tuple: +hb => _ => By.bool(So.Flags.at(es, c), e5 => @sw: So.Waits(e5, In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), +sw => Inr{Inl{{\{Tuple: +u3 => \{Tuple: +e2 => \{Tuple: +x4 => \{Tuple: +y => \{Tuple: +uo => \{Tuple: +g5 => \{Tuple: +v24 => \{Tuple: +mk => +w1698 => (+b = Nat.add(c, i); +ax = Equal.trans(Nat, a, Wd.adr(Nt.Mem.get(h, b)), x4, Equal.sym(Nat, Wd.adr(Nt.Mem.get(h, b)), a, Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, w2)), Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{u3, e2, x4, uo}, g5)); +m1 = {(%Equal.sym(Nat, a, x4, ax) : {Nt.Mem.get(m, _) == Nt.Wd.fwd{y} : Nt.Wd}; mk) : {Nt.Mem.get(m, a) == Nt.Wd.fwd{y} : Nt.Wd}}; +ty = Equal.trans(Nat, to, Wd.adr(Nt.Mem.get(m, a)), y, Equal.sym(Nat, Wd.adr(Nt.Mem.get(m, a)), to, Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{to}, mark)), Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{y}, m1)); +pa = past(z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, Sp.Tree.count(ks), hb); (u3, (e2, (y, (uo, (v24, ((%ty : In.Zone.out(z, _); K.p2.fst(In.Zone.out(z, to), Sp.Le(1n+to, top), pa)), ((%ty : Sp.Le(_, top); K.le.trans(to, 1n+to, top, K.le.succ(to, to, K.le.refl(to)), K.p2.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), pa))), moved.early(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), (u3, (e2, (x4, (y, (uo, (g5, (v24, (mk, w1698))))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+s2: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i))) -> Out(z, h, m, top, Nat.add(c, i))}(sw)}}, sw => (+k = Sp.Tree.count(ks); +ub4 = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc); +it3 = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub4); +pl3 = new.places(z, top, i, it3, a, k, fine, K.p2.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), K.p2.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has); Inr{Inr{(+b2 = Nat.add(c, i); +x2 = {Nt.Wd.ptr{t, d, to, o} : Nt.Wd}; +le = within(z, h, m, top, ns, i, j, q, es, zs, Env.end(v), inv, room); +ea = early.of(z, m, Nt.Mem.get(h, b2), t, d, o, a, to, w2, mark, in.of(z, top, a, k, pl3)); (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b2), Nt.Mem.get(h, b2), Nt.Wd.ptr{t, d, a, o}, sw, w2), (in.of(z, top, a, k, pl3), (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), below.of(z, top, a, k, pl3)), (to, (m, (h, (ns, (q, (So.Flags.set(es, c), (zs, Inl{({\{Env: +hp => +lim => +full => +en => +nx => +g2 => +fs => +end => \{In.Zone: +lo => +hi => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e3 => \{Tuple: +c23 => \{Tuple: _ => \{Tuple: f2 => _ => +la2 => +lb2 => Mv.move.old(s, t, d, o, a, to, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx}, g2, fs, f2, end, e3, c23, mark, la2, lb2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v22: Env -> @z23: In.Zone -> @fv2: Env.fine(v22) -> @+la2: Sp.Le(1n+a, Env.end(v22)) -> @+lb2: Sp.Le(1n+to, Env.end(v22)) -> {Env.call(v22, z23, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Env.state(v22, z23, m, top)} : Nt.Res}}(v, z, fv, K.le.trans(1n+a, top, Env.end(v), below.of(z, top, a, k, pl3), le), K.le.trans(1n+to, top, Env.end(v), K.p2.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), past(z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, hb)), le)), (In.early(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, x2, under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc), ea), (K.le.trans(Nat.add(So.Due(q, So.Flags.set(es, c)), top), Nat.add(So.Due(q, es), top), most, L.le.right(So.Due(q, So.Flags.set(es, c)), So.Due(q, es), top, So.due.set(q, es, c)), few), moved.now(z, h, m, b2, x2, high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea))))})))))))))))))))}}))(So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv))); \{}}; \{}}; \{}}; \{}}} : @ca2: Mk.Cell.at(a, Sp.Tree.count(ks), m, h, ns) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i))}(Mk.cells.at(In.Zone.new(z), a, Sp.Tree.count(ks), m, h, ns, {\{In.Zone: _ => _ => _ => _ => _ => _ => _ => _ => _ => \{Tuple: c2 => _ => c2; \{}}; \{}} : @z2: In.Zone -> @inv2: In.Inv(z2, In.Phase{h, m, top, ns, i, j, q, es, zs}) -> Mk.Cells(In.Zone.new(z2), m, h, ns)}(z, inv), has)); \{}}; \{Inr: \{Inl: \{Tuple: +has => _ => Inr{Inl{look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w2, {\{In.Zone: +lo3 => +hi3 => +at => _ => _ => _ => +old => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: +fo => _ => +has3 => ai2 => (+out = K.p2.snd(Sp.Le(hi3, at), Sm.Spots.out(old, lo3, hi3, at), fo); (Sm.out.first(lo3, hi3, a, Sp.Tree.count(ks), some, Sm.out.has(old, lo3, hi3, at, a, Sp.Tree.count(ks), out, has3)), K.le.trans(a, at, top, K.le.trans(a, Nat.add(Sp.Tree.count(ks), a), at, L.le.up(Sp.Tree.count(ks), a), Sm.out.end(old, lo3, hi3, at, a, Sp.Tree.count(ks), out, has3)), K.le.trans(at, i, top, ai2, it)))); \{}}; \{}}; \{}}; \{}} : @z4: In.Zone -> @fine2: In.Zone.fine(z4) -> @+has3: Sp.Spots.has(In.Zone.old(z4), a, Sp.Tree.count(ks)) -> @ai2: Sp.Le(In.Zone.at(z4), i) -> Sp.And(In.Zone.out(z4, a), Sp.Le(a, top))}(z, fine, has, ai))}}; \{}}; \{Inr: \{Tuple: _ => \{Tuple: g => _ => Inr{Inl{look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w2, {\{In.Zone: +lo4 => +hi4 => +at2 => _ => _ => +new => +old2 => _ => _ => \{Tuple: four => \{Tuple: fn => \{Tuple: fo2 => _ => ai3 => (%Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.And(Sp.Alt(Sp.Le(1n+_, lo4), Sp.Le(hi4, _)), Sp.Le(_, top)); (Inl{K.le.trans(3n, 4n, lo4, {==}, four)}, K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, lo4, top, four, K.le.trans(lo4, hi4, top, Wr.fit.le(new, lo4, hi4, fn), K.le.trans(hi4, at2, top, K.p2.fst(Sp.Le(hi4, at2), Sm.Spots.out(old2, lo4, hi4, at2), fo2), K.le.trans(at2, i, top, ai3, it))))))); \{}}; \{}}; \{}}; \{}} : @z5: In.Zone -> @+fine3: In.Zone.fine(z5) -> @ai3: Sp.Le(In.Zone.at(z5), i) -> Sp.And(In.Zone.out(z5, a), Sp.Le(a, top))}(z, fine, ai))}}; \{}}; \{}}; \{}}}; \{}}} : @wh2: Kp.Where(t, ks, h, In.Zone.new(z), In.Zone.old(z), a) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i))}(wh)); \{}}; \{}}; \{}}; \{}}; \{}} : @cl2: Hp.Ex(Nat, a2 => Hp.Ex(Bool, o2 => Sp.And({Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a2, o2} : Nt.Wd}, Kp.Cell.in(t, ks, h, In.Zone.new(z), In.Zone.old(z), a2)))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i))}(Kp.cell.inv(t, d, ks, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)), hx2)); \{Sp.Tree.nil: +ex2 => hx2 => Empty.absurd(Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx2); \{Sp.Tree.con: _ => _ => +ex2 => hx2 => Empty.absurd(Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx2); \{}}}}} : @x5: Sp.Tree -> @+ex2: {So.Tree.at(q, c) == x5 : Sp.Tree} -> @hx2: Sp.Holds(x5, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i))}(So.Tree.at(q, c), {==}, So.holds.at(q, c, h, In.Zone.new(z), In.Zone.old(z), i, lc, list.of(z, h, m, top, ns, i, j, q, es, zs, inv)))
