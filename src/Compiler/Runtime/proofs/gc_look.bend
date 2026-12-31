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
import ./gc_lin.bend as L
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
    case Env{hp, lim, full, en, next, +g, _, _} In.Zone{lo, hi, _, _, _, _, _, _, _, _}:
      Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)

def Env.fs(v: Env) -> List<&2, Nt.Fun>:
  match v:
    case Env{_, _, _, _, _, _, fs, _}:
      fs

# a call of the runtime's function u with one word
def Env.call(+v: Env, +z: In.Zone, +u: Nat, +k: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{u}, [w], Env.state(v, z, m, top), Env.fs(v))

# Cases
# -----

# the word at b, once it is w and its cell has moved with the word, and the old space ends at top2
def Went(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat, +h2: List<&2, Nt.Wd>, +ns2: List<&2, Sp.Spot>, +q2: Sp.Tree, +es2: List<&2, Bool>, +zs2: Sp.Tree) -> Data:
  +m3 = Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, o})
  Sp.And({Env.call(v, z, Rt.Rt.move(), k, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Env.state(v, z, m2, top2)} : Nt.Res},
    Sp.And(In.Inv(z, In.Phase{h2, m3, top2, ns2, i, j, q2, es2, zs2}), Sp.And(Sp.Le(Nat.add(So.Due(q2, es2), top2), most), In.Moved.at(z, m3, Nt.Mem.get(h2, b), Nt.Mem.get(m3, b)))))

def Plain(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +b: Nat) -> Data:
  Sp.And({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, b), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b)))

# the address a is at top or below it, or it has 32 bits
def Near(+a: Nat, +top: Nat) -> Data:
  Sp.Alt(Sp.Le(a, top), {Nt.Nat.fits(a) == True{} : Bool})

def near.fits(v: Env, +a: Nat, +top: Nat, fv: Env.fine(v), +te: Sp.Le(top, Env.end(v)), n: Near(a, top)) -> {Nt.Nat.fits(a) == True{} : Bool}:
  match v fv n:
    case Env{_, _, _, _, _, _, _, +end} Tuple{_, Tuple{+c, _}} Inl{e}:
      Ft.below(a, end, c, K.le.trans(a, top, end, e, te))
    case Env{_, _, _, _, _, _, _, _} _ Inr{f}:
      f

def Out(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +b: Nat) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(m, b) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And(In.Zone.out(z, a), Sp.And(Near(a, top), In.Moved.at(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b)))))))))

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
    case In.Zone{_, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      L.lin([c, i, top, Sp.Tree.count(q)], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}], (lc, (L.le.eq(Nat.add(Sp.Tree.count(q), i), top, n), Unit{})), {==})

def order(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.And(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i))):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, _}, Tuple{fn, Tuple{fo, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}:
      In.order(lo, hi, at, ens, i, j, new, old, four, fn, fo, e)

# top is in the memory
def within(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +end: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), room: Sp.Le(In.Zone.ens(z), end)) -> Sp.Le(top, end):
  match z inv:
    case In.Zone{_, _, _, _, +ens, +new, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, _}}}}}}:
      K.le.trans(top, ens, end, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), room)

def soon.of(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> So.Soon(q, es, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}:
      s

def cells.of(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Mk.Cells(In.Zone.new(z), m, h, ns):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _, _} Tuple{c, _}:
      c

def list.of(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.Holds.list(q, h, In.Zone.new(z), In.Zone.old(z), i):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{hq, _}}}}}}}}}}}:
      hq

# a new place is past the cells that move, and below top
def past(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +to: Nat, +k: Nat, +has: Sp.Spots.has(ns, to, k)) -> Sp.And(In.Zone.out(z, to), Sp.Le(1n+to, top)):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{_, Tuple{_, Tuple{Tuple{ha, _}, ab}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fit, _}}}}}:
      (Inr{K.le.trans(hi, at, to, ha, K.le.trans(at, base, to, ab, Wr.has.start(ns, base, top, to, k, fit, has)))}, Wr.has.below(ns, base, top, to, k, fit, has))

# Words that are as they were
# ---------------------------

def Wd.adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, uw1737}:
      a
    case Nt.Wd.fwd{a}:
      a
    case _:
      0n

# a word that does not point between lo and hi has not moved
def not.early(+lo: Nat, +hi: Nat, +a: Nat, still: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)), from: Sp.Le(lo, a), to: Sp.Le(1n+a, hi)) -> Empty:
  match still:
    case Inl{h}:
      K.ff(Empty, L.le.cycle(a, a, K.le.trans(1n+a, lo, a, h, from), K.le.refl(a)))
    case Inr{h}:
      K.ff(Empty, L.le.cycle(a, a, K.le.trans(1n+a, hi, a, to, h), K.le.refl(a)))

def waits.still(e: Bool, +lo: Nat, +hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, still: Hd.Still(lo, hi, w), s: So.Waits(e, lo, hi, f, w, v)) -> {v == w : Nt.Wd}:
  match e:
    case False{}:
      s
    case True{}:
      (+t, (+d, (+a, (+b, (+o, (g, (_, (_, (from, to))))))))) = s
      Empty.absurd({v == w : Nt.Wd}, not.early(lo, hi, a, (%g : Hd.Still(lo, hi, _); still), from, to))

# what a word that waits holds
def same.at(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), still: Hd.Still(In.Zone.lo(z), In.Zone.hi(z), Nt.Mem.get(h, Nat.add(c, i)))) -> {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}:
  +b = Nat.add(c, i)
  waits.still(So.Flags.at(es, c), In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), still, So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

def moved.still(z: In.Zone, -m: List<&2, Nt.Wd>, +w: Nt.Wd, -v: Nt.Wd, e: {v == w : Nt.Wd}, s: Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w)) -> In.Moved.at(z, m, w, v):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      Inl{(e, s)}

def moved.early(z: In.Zone, -m: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, e: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, w, v)) -> In.Moved.at(z, m, w, v):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      Inr{e}

def out.still(z: In.Zone, -t: Nt.Cell, -d: Bool, -u: Bool, -a: Nat, o: In.Zone.out(z, a)) -> Hd.Still(In.Zone.lo(z), In.Zone.hi(z), Nt.Wd.ptr{t, d, a, u}):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      o

def look.leaf(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +plain: {Sp.Wd.is_plain(Nt.Mem.get(h, Nat.add(c, i))) == True{} : Bool}) -> Plain(z, h, m, Nat.add(c, i)):
  +w = Nt.Mem.get(h, Nat.add(c, i))
  +v = Nt.Mem.get(m, Nat.add(c, i))
  +pl = Hd.plain.still(In.Zone.lo(z), In.Zone.hi(z), w, plain)
  +still = L.snd({Nt.Test.run(Nt.Test.ptr{}, w, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w), pl)
  +e = same.at(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, still)
  ((%Equal.sym(Nt.Wd, v, w, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}; L.fst({Nt.Test.run(Nt.Test.ptr{}, w, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(In.Zone.lo(z), In.Zone.hi(z), w), pl)
      : {Nt.Test.run(Nt.Test.ptr{}, v, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}), moved.still(z, m, w, v, e, still))

# a pointer to a cell that stays
def look.out(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, two: Sp.And(In.Zone.out(z, a), Near(a, top))) -> Out(z, h, m, top, Nat.add(c, i)):
  (+zo, la) = two
  +b = Nat.add(c, i)
  +still = {(%Equal.sym(Nt.Wd, Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, w) : Hd.Still(In.Zone.lo(z), In.Zone.hi(z), _); out.still(z, t, d, o, a, zo)) : Hd.Still(In.Zone.lo(z), In.Zone.hi(z), Nt.Mem.get(h, b))}
  +e = same.at(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, still)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, e, w), (zo, (la, moved.still(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), e, still))))))))

# one to a cell that has moved, and the word with it
def look.early(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +to: Nat, +k: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +has: Sp.Spots.has(ns, to, k),
  +s: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i)))) -> Out(z, h, m, top, Nat.add(c, i)):
  (+u, (+e, (+x, (+y, (+uo, (g, (+v, (mk, _)))))))) = s
  +b = Nat.add(c, i)
  +ax = Equal.trans(Nat, a, Wd.adr(Nt.Mem.get(h, b)), x, Equal.sym(Nat, Wd.adr(Nt.Mem.get(h, b)), a, Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, w)), Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(h, b), Nt.Wd.ptr{u, e, x, uo}, g))
  +m1 = {(%Equal.sym(Nat, a, x, ax) : {Nt.Mem.get(m, _) == Nt.Wd.fwd{y} : Nt.Wd}; mk) : {Nt.Mem.get(m, a) == Nt.Wd.fwd{y} : Nt.Wd}}
  +ty = Equal.trans(Nat, to, Wd.adr(Nt.Mem.get(m, a)), y, Equal.sym(Nat, Wd.adr(Nt.Mem.get(m, a)), to, Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{to}, mark)), Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), Nt.Mem.get(m, a), Nt.Wd.fwd{y}, m1))
  +pa = past(z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, has)
  (u, (e, (y, (uo, (v, ((%ty : In.Zone.out(z, _); L.fst(In.Zone.out(z, to), Sp.Le(1n+to, top), pa)), (Inl{(%ty : Sp.Le(_, top); K.le.trans(to, 1n+to, top, K.le.succ(to, to, K.le.refl(to)), L.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), pa)))}, moved.early(z, m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), s))))))))

# Cells that move
# ---------------

# the word at b, just after it was written
def moved.now(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +b: Nat, +v: Nt.Wd, +hb: Sp.Le(In.Zone.hi(z), b), +w: So.Early(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), v)) -> In.Moved.at(z, Nt.Wds.set(m, b, v), Nt.Mem.get(h, b), Nt.Mem.get(Nt.Wds.set(m, b, v), b)):
  +m2 = Nt.Wds.set(m, b, v)
  moved.early(z, m2, Nt.Mem.get(h, b), Nt.Mem.get(m2, b), (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, b), v, M.get.same(m, b, v)) : So.Early(In.Zone.lo(z), In.Zone.hi(z), m2, Nt.Mem.get(h, b), _); So.early.put(In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), v, [v], b, hb, w)))

def early.of(z: In.Zone, -m: List<&2, Nt.Wd>, -w: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, r: In.Zone.in(z, a)) -> So.Early(In.Zone.lo(z), In.Zone.hi(z), m, w, Nt.Wd.ptr{t, d, to, o}):
  match z r:
    case In.Zone{_, _, _, _, _, _, _, _, _, _} r0:
      (t, (d, (a, (to, (o, (e, ({==}, (mark, r0))))))))

def run.old(v: Env, z: In.Zone, +s: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, fv: Env.fine(v), +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +la: Sp.Le(1n+a, Env.end(v)), +lb: Sp.Le(1n+to, Env.end(v))) ->
  {Env.call(v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{f2, _}}}}:
      Mv.move.old(s, t, d, o, a, to, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx}, g, fs, f2, end, e, c, mark, la, lb)

def run.new(v: Env, z: In.Zone, +s: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +k: Nat, fv: Env.fine(v), +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +la: Sp.Le(Nat.add(k, a), top), +hi1: Sp.Le(Nat.add(k, top), Env.end(v)), +two: Sp.Le(2n, a), +lp: Sp.Le(k, s)) ->
  {Env.call(v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Env.state(v, z, Mv.Mem.moved(k, m, a, top), Nat.add(k, top))} : Nt.Res}:
  match v z fv:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{f2, Tuple{f3, _}}}}}:
      Mv.move.cell(s, t, d, o, a, k, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f2, f3, end, e, c, quiet, size, some, la, hi1, two, lp)

def high(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> Sp.Le(In.Zone.hi(z), Nat.add(c, i)):
  K.le.trans(In.Zone.hi(z), i, Nat.add(c, i), L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), L.le.up(c, i))

# the cell has moved before
def goes.old(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a), +la: Sp.Le(1n+a, top),
  +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +lto: Sp.Le(1n+to, top)) -> Goes(v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
  +b = Nat.add(c, i)
  +x = {Nt.Wd.ptr{t, d, to, o} : Nt.Wd}
  +le = within(z, h, m, top, ns, i, j, q, es, zs, Env.end(v), inv, room)
  +ea = early.of(z, m, Nt.Mem.get(h, b), t, d, o, a, to, w, mark, r)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), la),
    (to, (m, (h, (ns, (q, (So.Flags.set(es, c), (zs, Inl{(run.old(v, z, s, m, top, t, d, o, a, to, fv, mark, K.le.trans(1n+a, top, Env.end(v), la, le), K.le.trans(1n+to, top, Env.end(v), lto, le)),
      (In.early(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, x, under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc), ea),
        (K.le.trans(Nat.add(So.Due(q, So.Flags.set(es, c)), top), Nat.add(So.Due(q, es), top), most, L.le.right(So.Due(q, So.Flags.set(es, c)), So.Due(q, es), top, So.due.set(q, es, c)), few),
          moved.now(z, h, m, b, x, high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea))))}))))))))))))))

def longer(k: Nat, +v: Env, +z: In.Zone, +most: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +i: Nat, +j: Nat, +b: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +to: Nat, +m2: List<&2, Nt.Wd>, +h2: List<&2, Nt.Wd>, +ns2: List<&2, Sp.Spot>, +q2: Sp.Tree, +es2: List<&2, Bool>, +zs2: Sp.Tree, some: Sp.Le(1n, k),
  g: Went(v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, Nat.add(k, top), h2, ns2, q2, es2, zs2)) -> Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))):
  match k:
    case 0n:
      K.ff(Hp.Ex(Nat, y => Sp.And(Sp.Le(top, y), Went(v, z, most, u, m, top, i, j, b, t, d, o, a, to, m2, 1n+y, h2, ns2, q2, es2, zs2))), some)
    case 1n+(+p):
      (Nat.add(p, top), (L.le.up(p, top), g))

# it moves now
def goes.new(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +r: In.Zone.in(z, a),
  +same: {Nt.Mem.get(m, Nat.add(c, i)) == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +no: {So.Flags.at(es, c) == False{} : Bool}, +cell: Fr.Cell.fine(z, h, m, a, ks), +some: Sp.Le(1n, Sp.Tree.count(ks)),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +la: Sp.Le(Nat.add(Sp.Tree.count(ks), a), top), +lt: Sp.Le(1n+a, top),
  +two: Sp.Le(2n, a), +lp: Sp.Le(Sp.Tree.count(ks), s)) -> Goes(v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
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
  +ub = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +w1 = Equal.trans(Nt.Wd, Nt.Mem.get(h1, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, M.get.low(Hp.Mem.words(k, h, a), h, top, b, ub), w)
  +ea = early.of(z, m1, Nt.Mem.get(h1, b), t, d, o, a, top, w1, M.get.same(Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}), r)
  +inv2 = In.early(z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, c, fine, inv1, x, K.le.trans(1n+b, top, Nat.add(k, top), ub, L.le.up(k, top)), ea)
  (t, (d, (a, (o, (Equal.trans(Nt.Wd, Nt.Mem.get(m, b), Nt.Mem.get(h, b), Nt.Wd.ptr{t, d, a, o}, same, w), (r, (K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), lt),
    (top, (m1, (h1, (ns1, (q1, (So.Flags.set(e1, c), (z1, Inr{longer(k, v, z, most, 1n+s, m, top, i, j, b, t, d, o, a, top, m1, h1, ns1, q1, So.Flags.set(e1, c), z1, some,
      (run.new(v, z, s, m, top, t, d, o, a, k, fv, quiet, size, some, la, within(z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, Env.end(v), inv1, room), two, lp),
        (inv2, (L.lin([k, Sp.Tree.words(ks), So.Due(q1, So.Flags.set(e1, c)), So.Due(q, es), top, most], L.P{L.V{2n}, L.P{L.V{0n}, L.V{4n}}}, L.V{5n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.P{L.V{3n}, L.V{1n}}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}],
            (So.due.early(q, es, c, ks, Sp.Tree.cell{t, d, ks}, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, ex, no, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)), (few, Unit{})), {==}),
          moved.now(z, h1, m1, b, x, high(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv), ea)))))}))))))))))))))

# A word that waits
# -----------------

def quiet.of(-m: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, e: {Nt.Mem.get(m, a) == Nt.Mem.get(h, a) : Nt.Wd}, q: Hd.Quiet(Nt.Mem.get(h, a))) -> Hd.Quiet(Nt.Mem.get(m, a)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), e) : Hd.Quiet(_)
  q

def size.at(+t: Nt.Cell, -m: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, +k: Nat, e: {Nt.Mem.get(m, a) == Nt.Mem.get(h, a) : Nt.Wd}, q: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), e) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  q

# the flag says whether the word at b has moved; when its cell has not, it cannot have
def flag.no(e: Bool, -lo: Nat, -hi: Nat, +m: List<&2, Nt.Wd>, +w: Nt.Wd, -v: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +g: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, quiet: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, s: So.Waits(e, lo, hi, m, w, v)) -> Sp.And({v == w : Nt.Wd}, {e == False{} : Bool}):
  match e:
    case False{}:
      (s, {==})
    case True{}:
      (+u, (+f, (+x, (+y, (+uo, (+k, (_, (+mk, _)))))))) = s
      +ax = Equal.trans(Nat, a, Wd.adr(w), x, Equal.sym(Nat, Wd.adr(w), a, Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), w, Nt.Wd.ptr{t, d, a, o}, g)), Equal.cong(Nt.Wd, Nat, r => Wd.adr(r), w, Nt.Wd.ptr{u, f, x, uo}, k))
      K.ft(Sp.And({v == w : Nt.Wd}, {True{} == False{} : Bool}), (%mk : {Hd.Wd.is_fwd(_) == False{} : Bool}; (%ax : {Hd.Wd.is_fwd(Nt.Mem.get(m, _)) == False{} : Bool}; quiet) : {Hd.Wd.is_fwd(Nt.Wd.fwd{y}) == False{} : Bool}))

# the places of a cell that moves
def Places(+z: In.Zone, +top: Nat, +a: Nat, +k: Nat) -> Data:
  Sp.And(In.Zone.in(z, a), Sp.And(Sp.Le(Nat.add(k, a), In.Zone.hi(z)), Sp.And(Sp.Le(Nat.add(k, a), top), Sp.And(Sp.Le(1n+a, top), Sp.Le(2n, a)))))

def in.of(+z: In.Zone, -top: Nat, +a: Nat, -k: Nat, p: Places(z, top, a, k)) -> In.Zone.in(z, a):
  (r, _) = p
  r

def fits.of(+z: In.Zone, -top: Nat, +a: Nat, +k: Nat, p: Places(z, top, a, k)) -> Sp.Le(Nat.add(k, a), In.Zone.hi(z)):
  (_, (r, _)) = p
  r

def ends.of(+z: In.Zone, +top: Nat, +a: Nat, +k: Nat, p: Places(z, top, a, k)) -> Sp.Le(Nat.add(k, a), top):
  (_, (_, (r, _))) = p
  r

def below.of(+z: In.Zone, +top: Nat, +a: Nat, -k: Nat, p: Places(z, top, a, k)) -> Sp.Le(1n+a, top):
  (_, (_, (_, (r, _)))) = p
  r

def above.of(+z: In.Zone, -top: Nat, +a: Nat, -k: Nat, p: Places(z, top, a, k)) -> Sp.Le(2n, a):
  (_, (_, (_, (_, r)))) = p
  r

def new.places(z: In.Zone, +top: Nat, +i: Nat, +it: Sp.Le(i, top), +a: Nat, +k: Nat, +fine: In.Zone.fine(z), +hh: Sp.Le(In.Zone.hi(z), i), +has: Sp.Spots.has(In.Zone.new(z), a, k)) -> Places(z, top, a, k):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _, _} Tuple{Tuple{four, _}, Tuple{fn, _}}:
      +e = Wr.has.end(new, lo, hi, a, k, fn, has)
      +st = Wr.has.start(new, lo, hi, a, k, fn, has)
      +be = Wr.has.below(new, lo, hi, a, k, fn, has)
      +ht = K.le.trans(hi, i, top, hh, it)
      ((st, be), (e, (K.le.trans(Nat.add(k, a), hi, top, e, ht), (K.le.trans(1n+a, hi, top, be, ht), K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, lo, a, four, st))))))

def cell.fine(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +ks: Sp.Tree, has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), some: Sp.Le(1n, Sp.Tree.count(ks)), ws: {Hp.Mem.words(Sp.Tree.count(ks), m, a) == Hp.Mem.words(Sp.Tree.count(ks), h, a) : List<&2, Nt.Wd>},
  quiet: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a)) -> Fr.Cell.fine(z, h, m, a, ks):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      (has, (some, (ws, (quiet, kids))))

def look.moved(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +hb: Sp.Spots.has(ns, to, Sp.Tree.count(ks)),
  e: Bool, sw: So.Waits(e, In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), Nt.Mem.get(m, Nat.add(c, i)))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match e:
    case True{}:
      Inr{Inl{look.early(z, h, m, top, ns, i, j, q, es, zs, c, fine, inv, t, d, o, a, w, to, Sp.Tree.count(ks), mark, hb, sw)}}
    case False{}:
      +k = Sp.Tree.count(ks)
      +ub = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
      +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub)
      +pl = new.places(z, top, i, it, a, k, fine, L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has)
      Inr{Inr{goes.old(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, a, w, in.of(z, top, a, k, pl), below.of(z, top, a, k, pl), sw, to, mark, L.snd(In.Zone.out(z, to), Sp.Le(1n+to, top), past(z, h, m, top, ns, i, j, q, es, zs, fine, inv, to, k, hb)))}}

def look.new(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +ws: {Hp.Mem.words(Sp.Tree.count(ks), m, a) == Hp.Mem.words(Sp.Tree.count(ks), h, a) : List<&2, Nt.Wd>}) -> Goes(v, z, most, 1n+s, m, top, i, j, Nat.add(c, i)):
  +k = Sp.Tree.count(ks)
  +b = Nat.add(c, i)
  +ub = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +it = K.le.trans(i, 1n+b, top, L.le.up(1n+c, i), ub)
  +pl = new.places(z, top, i, it, a, k, fine, L.fst(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv))), has)
  +g = Kp.words.first(k, h, m, a, some, ws)
  +qu = quiet.of(m, h, a, g, Hd.first.quiet(ks, h, In.Zone.new(z), In.Zone.old(z), a, some, kids))
  +q1 = L.fst({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu)
  +fl = flag.no(So.Flags.at(es, c), In.Zone.lo(z), In.Zone.hi(z), m, Nt.Mem.get(h, b), Nt.Mem.get(m, b), t, d, o, a, w, q1, So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))
  goes.new(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, a, w, in.of(z, top, a, k, pl), L.fst({Nt.Mem.get(m, b) == Nt.Mem.get(h, b) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl), ks, ex, L.snd({Nt.Mem.get(m, b) == Nt.Mem.get(h, b) : Nt.Wd}, {So.Flags.at(es, c) == False{} : Bool}, fl),
    cell.fine(z, h, m, a, ks, has, some, ws, q1, kids), some, L.snd({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), size.at(t, m, h, a, k, g, size), ends.of(z, top, a, k, pl), below.of(z, top, a, k, pl), above.of(z, top, a, k, pl),
    K.le.trans(k, In.Zone.hi(z), s, K.le.trans(k, Nat.add(k, a), In.Zone.hi(z), (%K.add.comm(a, k) : Sp.Le(k, _); L.le.up(a, k)), fits.of(z, top, a, k, pl)), deep))

# a cell between lo and hi
def look.in(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, ca: Mk.Cell.at(a, Sp.Tree.count(ks), m, h, ns)) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match ca:
    case Inl{ws}:
      Inr{Inr{look.new(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, has, some, kids, size, ws)}}
    case Inr{(+to, (mark, (hb, _)))}:
      look.moved(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, t, d, o, ks, a, w, has, to, mark, hb, So.Flags.at(es, c), So.soon.at(q, es, c, In.Zone.lo(z), In.Zone.hi(z), m, h, m, i, lc, soon.of(z, h, m, top, ns, i, j, q, es, zs, inv)))

def near.up(+a: Nat, +at: Nat, +top: Nat, +le: Sp.Le(at, top), n: Near(a, at)) -> Near(a, top):
  match n:
    case Inl{e}:
      Inl{K.le.trans(a, at, top, e, le)}
    case Inr{f}:
      Inr{f}

# The cells that stay, between hi and at or from ens on, and the bottom frame
def stays.old(z: In.Zone, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +i: Nat, +top: Nat, fine: In.Zone.fine(z), +has: Sp.Spots.has(In.Zone.old(z), a, k), ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Near(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, +ens, _, +old, _, +fl, _} Tuple{_, Tuple{_, Tuple{+fo, _}}}:
      +out = L.snd(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo)
      (Sm.out.first(lo, hi, a, k, some, Sm.off.has(old, lo, hi, a, k, Sm.off.far(old, lo, hi, at, ens, out), has)), near.up(a, at, top, K.le.trans(at, i, top, ai, it), Sm.far.end(old, lo, hi, at, ens, a, k, out, has)))

def stays.frame(z: In.Zone, -a: Nat, +i: Nat, +top: Nat, +fine: In.Zone.fine(z), g: {a == Rt.Bottom.frame() : Nat}, ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Near(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, +ens, +new, +old, _, +fl, _} Tuple{Tuple{four, _}, Tuple{fn, Tuple{fo, _}}}:
      %Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.And(Sp.Alt(Sp.Le(1n+_, lo), Sp.Le(hi, _)), Near(_, top))
      (Inl{K.le.trans(3n, 4n, lo, {==}, four)}, Inl{K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, lo, top, four, K.le.trans(lo, hi, top, Wr.fit.le(new, lo, hi, fn), K.le.trans(hi, at, top, L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo), K.le.trans(at, i, top, ai, it)))))})

def look.where(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +o: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree}, +a: Nat, +w: {Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(ks)), +it: Sp.Le(i, top), +ai: Sp.Le(In.Zone.at(z), i),
  wh: Kp.Where(t, ks, h, In.Zone.new(z), In.Zone.old(z), a)) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match wh:
    case Inl{(+has, kids)}:
      look.in(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, has, some, kids, size, Mk.cells.at(In.Zone.new(z), a, Sp.Tree.count(ks), m, h, ns, cells.of(z, h, m, top, ns, i, j, q, es, zs, inv), has))
    case Inr{Inl{(has, _)}}:
      Inr{Inl{look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, stays.old(z, a, Sp.Tree.count(ks), some, i, top, fine, has, ai, it))}}
    case Inr{Inr{(_, (g, _))}}:
      Inr{Inl{look.out(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, t, d, o, a, w, stays.frame(z, a, i, top, fine, g, ai, it))}}

def look.cell(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t, d, ks} : Sp.Tree},
  cl: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({Nt.Mem.get(h, Nat.add(c, i)) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, h, In.Zone.new(z), In.Zone.old(z), a))))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  (+a, (+o, (+w, (+size, (+some, wh))))) = cl
  +ub = under(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc)
  +it = K.le.trans(i, 1n+Nat.add(c, i), top, L.le.up(1n+c, i), ub)
  +ai = L.snd(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i), L.snd(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), order(z, h, m, top, ns, i, j, q, es, zs, fine, inv)))
  look.where(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, o, ks, ex, a, w, size, some, it, ai, wh)

def look.tree(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), x: Sp.Tree, +ex: {So.Tree.at(q, c) == x : Sp.Tree}, hx: Sp.Holds(x, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)))) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  match x:
    case Sp.Tree.leaf{+u}:
      Inl{look.leaf(z, h, m, top, ns, i, j, q, es, zs, c, inv, lc, L.snd({u == Nt.Mem.get(h, Nat.add(c, i)) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, Nat.add(c, i))) == True{} : Bool}, hx))}
    case Sp.Tree.cell{+t, +d, +ks}:
      look.cell(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, t, d, ks, ex, Kp.cell.inv(t, d, ks, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, Nat.add(c, i)), hx))
    case Sp.Tree.nil{}:
      Empty.absurd(Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx)
    case Sp.Tree.con{_, _}:
      Empty.absurd(Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)), hx)

# FACT
def look(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fv: Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +room: Sp.Le(In.Zone.ens(z), Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s)) -> Case(v, z, most, 1n+s, h, m, top, i, j, Nat.add(c, i)):
  look.tree(v, z, most, s, h, m, top, ns, i, j, q, es, zs, c, fv, fine, inv, few, lc, room, deep, So.Tree.at(q, c), {==}, So.holds.at(q, c, h, In.Zone.new(z), In.Zone.old(z), i, lc, list.of(z, h, m, top, ns, i, j, q, es, zs, inv)))
