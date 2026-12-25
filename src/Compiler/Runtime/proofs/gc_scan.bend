# collector: Rt.scan
# ==================

import Base
import ../../shared/wasm/kit.bend as K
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
import ./gc_inv.bend as In
import ./gc_fresh.bend as Fr
import ./gc_pass.bend as Ps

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
        Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}))))

def Env.end(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, _, end}:
      end

# the state with the memory m while the cells between lo and hi move, up to top
def Env.state(v: Env, z: In.Zone, m: List<&2, Nt.Wd>, top: Nat) -> Nt.State:
  match v z:
    case Env{hp, lim, full, en, next, +g, _, _} In.Zone{lo, hi, _, _, _, _, _, _, _}:
      Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)

def Env.fs(v: Env) -> List<&2, Nt.Fun>:
  match v:
    case Env{_, _, _, _, _, _, fs, _}:
      fs

def Env.scan(+v: Env, +z: In.Zone, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Env.state(v, z, m, top), Env.fs(v))

# the run from the position u on; q: the steps of its calls
def Env.run(v: Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match v z:
    case Env{+hp, +lim, +full, +en, +next, +g, +fs, _} In.Zone{+lo, +hi, _, _, _, _, _, _, +fl}:
      Ps.Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs)

# r is how a scan ends: all words up to top have become the new ones, and top is at most most
def Ends(+v: Env, +z: In.Zone, +most: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Nat, j2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, z, m2, top2)} : Nt.Res},
      Sp.And(In.Inv(z, In.Phase{h2, m2, top2, ns2, top2, j2, Sp.Tree.nil{}, zs2}), Sp.Le(top2, most)))))))))

def Scanned(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Data:
  Ends(v, z, most, Env.scan(v, z, k, i, m, top))

# a run that goes on as another one ends as it does
def onward(+v: Env, +z: In.Zone, +most: Nat, +r: Nt.Res, +r1: Nt.Res, e: {r == r1 : Nt.Res}, s: Ends(v, z, most, r1)) -> Ends(v, z, most, r):
  (+h2, (+m2, (+top2, (+ns2, (+j2, (+zs2, (g, rest))))))) = s
  (h2, (m2, (top2, (ns2, (j2, (zs2, (Equal.trans(Nt.Res, r, r1, Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, z, m2, top2)}, e, g), rest)))))))

# Where the scan is
# -----------------

# there are enough steps, and the memory reaches ens
def Fuel(z: In.Zone, +k: Nat, +i: Nat, +end: Nat) -> Data:
  match z:
    case In.Zone{_, +hi, _, _, +ens, _, _, _, +fl}:
      Sp.And(Sp.Le(ens, end), Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, i)))

# the scan goes on at 1 + i
def Next(+v: Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +j: Nat) -> Type:
  @+h2: List<&2, Nt.Wd> -> @+m2: List<&2, Nt.Wd> -> @+top2: Nat -> @+ns2: List<&2, Sp.Spot> -> @+q2: Sp.Tree -> @+zs2: Sp.Tree -> In.Inv(z, In.Phase{h2, m2, top2, ns2, 1n+i, 1n+j, q2, zs2}) ->
    Sp.Le(Nat.add(Sp.Tree.words(q2), top2), most) -> Scanned(v, z, most, k, 1n+i, m2, top2)

# i is below top, and top is in the memory
def Below(+i: Nat, +top: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(1n+i, top), Sp.Le(top, end))

def below(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +k: Nat, +end: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs}), fuel: Fuel(z, k, i, end)) ->
  Below(i, top, end):
  match z inv fuel:
    case In.Zone{_, _, _, _, +ens, +new, _, _, +fl} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, Tuple{_, Tuple{n, _}}}}}}}} Tuple{e, _}:
      ((%n : Sp.Le(1n+i, _); L.le.up(Sp.Tree.count(q), i) : Sp.Le(1n+i, top)), K.le.trans(top, ens, end, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), e))

def within(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +zs: Sp.Tree, +k: Nat, +end: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs}), fuel: Fuel(z, k, i, end)) -> Sp.Le(top, end):
  match z inv fuel:
    case In.Zone{_, _, _, _, +ens, +new, _, _, +fl} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, _}}}}}} Tuple{e, _}:
      K.le.trans(top, ens, end, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), e)

# i is above the words that no cell has
def above(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +zs: Sp.Tree, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs})) -> Sp.Le(2n, i):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, _, _, +new, +old, _, _} Tuple{four, Tuple{fn, Tuple{fo, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}:
      K.le.trans(2n, 4n, i, {==}, L.fst(Sp.Le(4n, i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), In.order(lo, hi, at, i, j, new, old, four, fn, fo, e)))

def above.in(z: In.Zone, +a: Nat, fine: In.Zone.fine(z), r: In.Zone.in(z, a)) -> Sp.Le(2n, a):
  match z fine r:
    case In.Zone{+lo, _, _, _, _, _, _, _, _} Tuple{+four, _} Tuple{r1, _}:
      K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, lo, a, four, r1))

# The cases
# ---------

def scan.nil(v: Env, z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +zs: Sp.Tree, fv: Env.fine(v), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, zs}), few: Sp.Le(top, most), +te: Sp.Le(top, Env.end(v))) ->
  Ends(v, z, most, Env.run(v, z, u, s, m, top)):
  match v z fv inv te:
    case Env{+hp, +lim, +full, +en, +next, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{+e, Tuple{+c, Tuple{f, _}}} Tuple{i1, Tuple{i2, Tuple{i3, Tuple{i4, Tuple{i5, Tuple{i6, Tuple{i7, Tuple{n, Tuple{i8, Tuple{i9, Tuple{_, Tuple{i10, i11}}}}}}}}}}}} +te0:
      (h, (m, (top, (ns, (j, (zs, (Ps.pass.end(u, s, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, f, end, e, c, (%Equal.sym(Nat, Ps.At.at(u), top, n) : Sp.Le(_, end); te0 : Sp.Le(Ps.At.at(u), end)), (%n : Sp.Le(_, Ps.At.at(u)); K.le.refl(Ps.At.at(u)) : Sp.Le(top, Ps.At.at(u)))),
        ((i1, (i2, (i3, ({==}, (i5, (i6, (Equal.trans(Nat, Nat.add(j, at), Ps.At.at(u), top, i7, n), ({==}, (i8, (i9, (Unit{}, (i10, i11)))))))))))), few))))))))

def scan.skip(+v: Env, +z: In.Zone, +most: Nat, +r: Nt.Res, +r1: Nt.Res, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree,
  inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs}), few: Sp.Le(Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(q)), top), most), w: In.Moved.at(z, m, Nt.Mem.get(h, i), Nt.Mem.get(m, i)),
  e: {r == r1 : Nt.Res}, next: In.Inv(z, In.Phase{h, m, top, ns, 1n+i, 1n+j, q, zs}) -> Sp.Le(Nat.add(Sp.Tree.words(q), top), most) -> Ends(v, z, most, r1)) -> Ends(v, z, most, r):
  onward(v, z, most, r, r1, e, next(In.skip(z, h, m, top, ns, i, j, x, q, zs, inv, w),
    L.lin([Sp.Tree.words(x), Sp.Tree.words(q), top, most], L.P{L.V{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (few, Unit{}), {==})))

# the word at i, in both memories
def word.at(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs})) ->
  {Nt.Mem.get(m, i) == Nt.Mem.get(h, i) : Nt.Wd}:
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{same, _}}}}:
      W.same.first(Sp.Tree.count(q), h, i, m, i, same)

# a word that is no pointer: the first one of a call, and the second one
def leaf.first(v: Env, z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +u: Nt.Wd, +q: Sp.Tree, +zs: Sp.Tree, fv: Env.fine(v),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, Sp.Tree.con{Sp.Tree.leaf{u}, q}, zs}), few: Sp.Le(Nat.add(Sp.Tree.words(q), top), most), b: Below(i, top, Env.end(v)), plain: {Sp.Wd.is_plain(Nt.Mem.get(h, i)) == True{} : Bool},
  next: In.Inv(z, In.Phase{h, m, top, ns, 1n+i, 1n+j, q, zs}) -> Sp.Le(Nat.add(Sp.Tree.words(q), top), most) -> Ends(v, z, most, Env.run(v, z, Ps.At.second{i, Nt.Mem.get(m, i)}, s, m, top))) ->
  Ends(v, z, most, Env.run(v, z, Ps.At.first{i}, s, m, top)):
  match v z fv b:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{e, Tuple{c, Tuple{f, _}}} Tuple{+lt, le}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +w = word.at(z0, h, m, top, ns, i, j, Sp.Tree.leaf{u}, q, zs, inv)
      +pl = Hd.plain.still(lo, hi, Nt.Mem.get(h, i), plain)
      +no = L.fst({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(h, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(lo, hi, Nt.Mem.get(h, i)), pl)
      scan.skip(Env{hp, lim, full, en, nx, g, fs, end}, z0, most, Env.run(Env{hp, lim, full, en, nx, g, fs, end}, z0, Ps.At.first{i}, s, m, top), Env.run(Env{hp, lim, full, en, nx, g, fs, end}, z0, Ps.At.second{i, Nt.Mem.get(m, i)}, s, m, top), h, m, top, ns, i, j, Sp.Tree.leaf{u}, q, zs, inv, few,
        Inl{(w, L.snd({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(h, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(lo, hi, Nt.Mem.get(h, i)), pl))},
        Ps.plain.first(s, i, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, K.le.trans(1n+i, top, end, lt, le),
          (%Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Mem.get(h, i), w) : {Nt.Test.run(Nt.Test.ptr{}, _, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}; no : {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>})), next)

def leaf.second(v: Env, z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +b0: Nat, +w0: Nt.Wd, +j: Nat, +u: Nt.Wd, +q: Sp.Tree, +zs: Sp.Tree, fv: Env.fine(v),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, 1n+b0, j, Sp.Tree.con{Sp.Tree.leaf{u}, q}, zs}), few: Sp.Le(Nat.add(Sp.Tree.words(q), top), most), b: Below(1n+b0, top, Env.end(v)), plain: {Sp.Wd.is_plain(Nt.Mem.get(h, 1n+b0)) == True{} : Bool},
  next: In.Inv(z, In.Phase{h, m, top, ns, 2n+b0, 1n+j, q, zs}) -> Sp.Le(Nat.add(Sp.Tree.words(q), top), most) -> Ends(v, z, most, Env.scan(v, z, s, 2n+b0, m, top))) ->
  Ends(v, z, most, Env.run(v, z, Ps.At.second{b0, w0}, s, m, top)):
  match v z fv b:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{e, Tuple{c, Tuple{f, _}}} Tuple{+lt, le}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +w = word.at(z0, h, m, top, ns, 1n+b0, j, Sp.Tree.leaf{u}, q, zs, inv)
      +pl = Hd.plain.still(lo, hi, Nt.Mem.get(h, 1n+b0), plain)
      +no = L.fst({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(h, 1n+b0), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(lo, hi, Nt.Mem.get(h, 1n+b0)), pl)
      scan.skip(Env{hp, lim, full, en, nx, g, fs, end}, z0, most, Env.run(Env{hp, lim, full, en, nx, g, fs, end}, z0, Ps.At.second{b0, w0}, s, m, top), Env.scan(Env{hp, lim, full, en, nx, g, fs, end}, z0, s, 2n+b0, m, top), h, m, top, ns, 1n+b0, j, Sp.Tree.leaf{u}, q, zs, inv, few,
        Inl{(w, L.snd({Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(h, 1n+b0), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.Still(lo, hi, Nt.Mem.get(h, 1n+b0)), pl))},
        Ps.plain.second(s, b0, w0, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, K.le.trans(2n+b0, top, end, lt, le),
          (%Equal.sym(Nt.Wd, Nt.Mem.get(m, 1n+b0), Nt.Mem.get(h, 1n+b0), w) : {Nt.Test.run(Nt.Test.ptr{}, _, Hd.any()) == Some{False{}} : Maybe<&2, Bool>}; no : {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, 1n+b0), Hd.any()) == Some{False{}} : Maybe<&2, Bool>})), next)

# a pointer to a cell that stays
def scan.out(v: Env, z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, fv: Env.fine(v), fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs}), few: Sp.Le(Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(q)), top), most), b: Below(Ps.At.at(u), top, Env.end(v)), +t: Nt.Cell, +d: Bool, +a: Nat,
  +w: {Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, +still: In.Zone.out(z, a), +la: Sp.Le(a, top), next: Next(v, z, most, s, Ps.At.at(u), j)) -> Ends(v, z, most, Env.run(v, z, u, s, m, top)):
  match v z fv fine b:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{e, Tuple{c, Tuple{f, _}}} Tuple{_, Tuple{fn, _}} Tuple{+lt, +le}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +w2 = word.at(z0, h, m, top, ns, Ps.At.at(u), j, x, q, zs, inv)
      scan.skip(Env{hp, lim, full, en, nx, g, fs, end}, z0, most, Env.run(Env{hp, lim, full, en, nx, g, fs, end}, z0, u, s, m, top), Env.scan(Env{hp, lim, full, en, nx, g, fs, end}, z0, s, 1n+Ps.At.at(u), m, top), h, m, top, ns, Ps.At.at(u), j, x, q, zs, inv, few,
        Inl{(w2, (%Equal.sym(Nt.Wd, Nt.Mem.get(h, Ps.At.at(u)), Nt.Wd.ptr{t, d, a}, w) : Hd.Still(lo, hi, _); still : Hd.Still(lo, hi, Nt.Mem.get(h, Ps.At.at(u)))))},
        Ps.pass.out(u, s, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, K.le.trans(1n+Ps.At.at(u), top, end, lt, le), t, d, a, Equal.trans(Nt.Wd, Nt.Mem.get(m, Ps.At.at(u)), Nt.Mem.get(h, Ps.At.at(u)), Nt.Wd.ptr{t, d, a}, w2, w),
          Wr.fit.le(new, lo, hi, fn), K.le.trans(a, top, end, la, le), still), inv2 => few2 => next(h, m, top, ns, q, zs, inv2, few2))

# to one that has moved to b
def scan.old(v: Env, z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs}), few: Sp.Le(Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(q)), top), most), b: Below(Ps.At.at(u), top, Env.end(v)), +t: Nt.Cell, +d: Bool, +a: Nat,
  +w: {Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, r: In.Zone.in(z, a), +la: Sp.Le(1n+a, top), +to: Nat, +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{to} : Nt.Wd}, +lb: Sp.Le(1n+to, top), next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) ->
  Ends(v, z, most, Env.run(v, z, u, 1n+s, m, top)):
  match v z fv b r:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{+e, Tuple{+c, Tuple{f, Tuple{f2, _}}}} Tuple{+lt, +le} Tuple{+r1, +r2}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +v0 = {Env{hp, lim, full, en, nx, g, fs, end} : Env}
      +w2 = Equal.trans(Nt.Wd, Nt.Mem.get(m, Ps.At.at(u)), Nt.Mem.get(h, Ps.At.at(u)), Nt.Wd.ptr{t, d, a}, word.at(z0, h, m, top, ns, Ps.At.at(u), j, x, q, zs, inv), w)
      +m2 = Nt.Wds.set(m, Ps.At.at(u), Nt.Wd.ptr{t, d, to})
      onward(v0, z0, most, Env.run(v0, z0, u, 1n+s, m, top), Env.scan(v0, z0, 1n+s, 1n+Ps.At.at(u), m2, top),
        Ps.pass.move(u, 1n+s, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, K.le.trans(1n+Ps.At.at(u), top, end, lt, le), above(z0, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs, fine, inv), t, d, a, w2, r1, r2, K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, top, end, la, le)), to, m, top,
          Mv.move.old(s, t, d, a, to, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx}, g, fs, f2, end, e, c, mark, K.le.trans(1n+a, top, end, la, le), K.le.trans(1n+to, top, end, lb, le))),
        next(h, m2, top, ns, q, zs, In.set(z0, h, m, top, ns, Ps.At.at(u), j, x, q, zs, fine, inv, Nt.Wd.ptr{t, d, to}, Inr{(t, (d, (a, (to, (w, ({==}, (mark, (r1, r2))))))))}),
          L.lin([Sp.Tree.words(x), Sp.Tree.words(q), top, most], L.P{L.V{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (few, Unit{}), {==})))

# to one that moves now
def few.move(+a: Nat, +b: Nat, +c: Nat, +top: Nat, +most: Nat, -n: Nat, e: {n == Nat.add(c, b) : Nat}, +few: Sp.Le(Nat.add(Nat.add(Nat.add(a, b), c), top), most)) -> Sp.Le(Nat.add(n, Nat.add(a, top)), most):
  %Equal.sym(Nat, n, Nat.add(c, b), e) : Sp.Le(Nat.add(_, Nat.add(a, top)), most)
  L.lin([a, b, c, top, most], L.P{L.P{L.V{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (few, Unit{}), {==})

def room.move(+x: Nat, +k: Nat, +top: Nat, +ens: Nat, +end: Nat, h: Sp.Le(Nat.add(x, Nat.add(k, top)), ens), le: Sp.Le(ens, end)) -> Sp.Le(Nat.add(k, top), end):
  K.le.trans(Nat.add(k, top), ens, end, K.le.trans(Nat.add(k, top), Nat.add(x, Nat.add(k, top)), ens, L.le.up(x, Nat.add(k, top)), h), le)

# the words left after a move
def left.of(z: In.Zone, -h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, -ns: List<&2, Sp.Spot>, -i: Nat, -j: Nat, -q: Sp.Tree, -zs: Sp.Tree, +k: Nat, +end: Nat, +kf: Nat, +i0: Nat, inv: In.Inv(z, In.Phase{h, m, Nat.add(k, top), ns, i, j, q, zs}), fuel: Fuel(z, kf, i0, end)) ->
  Sp.Le(Nat.add(k, top), end):
  match z inv fuel:
    case In.Zone{_, _, _, _, +ens, +new, _, _, +fl} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, _}}}}}} Tuple{e, _}:
      room.move(Mk.Left(new, m), k, top, ens, end, left, e)

def scan.new(v: Env, z: In.Zone, +most: Nat, +p: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{Sp.Tree.cell{t, d, ks}, q}, zs}), few: Sp.Le(Nat.add(Nat.add(Nat.add(Sp.Tree.count(ks), Sp.Tree.words(ks)), Sp.Tree.words(q)), top), most), b: Below(Ps.At.at(u), top, Env.end(v)), +a: Nat,
  +w: {Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, +r: In.Zone.in(z, a), +cell: Fr.Cell.fine(z, h, m, a, ks), +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, +fuel: Fuel(z, 2n+p, Ps.At.at(u), Env.end(v)), +la: Sp.Le(Nat.add(Sp.Tree.count(ks), a), top), +lp: Sp.Le(Sp.Tree.count(ks), s),
  +wq: {Sp.Tree.words(Li.Tree.app(q, ks)) == Nat.add(Sp.Tree.words(q), Sp.Tree.words(ks)) : Nat}, next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) ->
  Ends(v, z, most, Env.run(v, z, u, 1n+s, m, top)):
  match v z fv b r cell:
    case Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{+e, Tuple{+c, Tuple{f, Tuple{f2, f3}}}} Tuple{+lt, +le} Tuple{r1, r2} Tuple{has, Tuple{some, Tuple{ws, Tuple{qu, kids}}}}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +v0 = {Env{hp, lim, full, en, nx, g, fs, end} : Env}
      +k = Sp.Tree.count(ks)
      +x = {Sp.Tree.cell{t, d, ks} : Sp.Tree}
      +h1 = Cp.Copied(k, h, a, top)
      +m1 = Mv.Mem.moved(k, m, a, top)
      +top1 = Nat.add(k, top)
      +ns1 = {Con{Sp.Spot{top, k}, ns} : List<&2, Sp.Spot>}
      +m2 = Nt.Wds.set(m1, Ps.At.at(u), Nt.Wd.ptr{t, d, top})
      +inv1 = Fr.fresh(z0, h, m, top, ns, Ps.At.at(u), j, x, q, zs, fine, inv, a, ks, (has, (some, (ws, (qu, kids)))), t, d, {==})
      +hi1 = left.of(z0, h1, m1, top, ns1, Ps.At.at(u), j, Sp.Tree.con{x, Li.Tree.app(q, ks)}, Li.Tree.app(zs, ks), k, end, 2n+p, Ps.At.at(u), inv1, fuel)
      +ie = K.le.trans(1n+Ps.At.at(u), top, end, lt, le)
      +ae = K.le.trans(a, Nat.add(k, a), end, L.le.up(k, a), K.le.trans(Nat.add(k, a), top, end, la, le))
      +w2 = Equal.trans(Nt.Wd, Nt.Mem.get(m, Ps.At.at(u)), Nt.Mem.get(h, Ps.At.at(u)), Nt.Wd.ptr{t, d, a}, word.at(z0, h, m, top, ns, Ps.At.at(u), j, x, q, zs, inv), w)
      +w3 = Equal.trans(Nt.Wd, Nt.Mem.get(h1, Ps.At.at(u)), Nt.Mem.get(h, Ps.At.at(u)), Nt.Wd.ptr{t, d, a}, M.get.low(Hp.Mem.words(k, h, a), h, top, Ps.At.at(u), lt), w)
      onward(v0, z0, most, Env.run(v0, z0, u, 1n+s, m, top), Env.scan(v0, z0, 1n+s, 1n+Ps.At.at(u), m2, top1),
        Ps.pass.move(u, 1n+s, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, ie, above(z0, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs, fine, inv), t, d, a, w2, r1, r2, ae, top, m1, top1,
          Mv.move.cell(s, t, d, a, k, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f2, f3, end, e, c, quiet, size, some, la, hi1, above.in(z0, a, fine, (r1, r2)), lp)),
        next(h1, m2, top1, ns1, Li.Tree.app(q, ks), Li.Tree.app(zs, ks),
          In.set(z0, h1, m1, top1, ns1, Ps.At.at(u), j, x, Li.Tree.app(q, ks), Li.Tree.app(zs, ks), fine, inv1, Nt.Wd.ptr{t, d, top},
            Inr{(t, (d, (a, (top, (w3, ({==}, (M.get.same(Cp.Copied(k, m, a, top), a, Nt.Wd.fwd{top}), (r1, r2))))))))}),
          few.move(k, Sp.Tree.words(ks), Sp.Tree.words(q), top, most, Sp.Tree.words(Li.Tree.app(q, ks)), wq, few)))

# A pointer
# ---------

def quiet.of(-m: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, e: {Nt.Mem.get(m, a) == Nt.Mem.get(h, a) : Nt.Wd}, q: Hd.Quiet(Nt.Mem.get(h, a))) -> Hd.Quiet(Nt.Mem.get(m, a)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), e) : Hd.Quiet(_)
  q

def size.at(+t: Nt.Cell, -m: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, +k: Nat, e: {Nt.Mem.get(m, a) == Nt.Mem.get(h, a) : Nt.Wd}, q: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(h, a), e) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  q

# there are enough steps for the words of the cell
def steps.cell(+k: Nat, +a: Nat, +hi: Nat, +ens: Nat, +p: Nat, +i: Nat, +top: Nat, +x: Nat, +f: Sp.Le(2n+Nat.add(hi, ens), Nat.add(2n+p, i)), +lt: Sp.Le(1n+i, top), +left: Sp.Le(Nat.add(x, top), ens), +c: Sp.Le(Nat.add(k, a), hi)) -> Sp.Le(k, p):
  L.lin([k, a, hi, ens, p, i, top, x], L.V{0n}, L.V{4n},
    [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.P{L.C{2n}, L.V{4n}}, L.V{5n}}}, L.F{L.P{L.C{1n}, L.V{5n}}, L.V{6n}}, L.F{L.P{L.V{7n}, L.V{6n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (f, (lt, (left, (c, Unit{})))), {==})

# a cell between lo and hi
def scan.in(+v: Env, z: In.Zone, +most: Nat, +p: Nat, +s: Nat, +ps: Sp.Le(p, s), +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{Sp.Tree.cell{t, d, ks}, q}, zs}), +few: Sp.Le(Nat.add(Nat.add(Nat.add(Sp.Tree.count(ks), Sp.Tree.words(ks)), Sp.Tree.words(q)), top), most), +b: Below(Ps.At.at(u), top, Env.end(v)), +a: Nat,
  +w: {Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, +fuel: Fuel(z, 2n+p, Ps.At.at(u), Env.end(v)), +has: Sp.Spots.has(In.Zone.new(z), a, Sp.Tree.count(ks)), +some: Sp.Le(1n, Sp.Tree.count(ks)), +kids: Sp.Holds.list(ks, h, In.Zone.new(z), In.Zone.old(z), a),
  +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(ks)}} : Maybe<&2, Nt.Wd>}, ca: Mk.Cell.at(a, Sp.Tree.count(ks), m, h, ns), next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) -> Ends(v, z, most, Env.run(v, z, u, 1n+s, m, top)):
  match z fine inv b fuel ca:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{four, Tuple{fn, Tuple{fo, ab}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{hq, hs}}}}}}}}}}} Tuple{lt, le} Tuple{ee, ff} Inl{+ws}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +k = Sp.Tree.count(ks)
      +g = Kp.words.first(k, h, m, a, some, ws)
      +qu = quiet.of(m, h, a, g, Hd.first.quiet(ks, h, new, old, a, some, kids))
      +ord = In.order(lo, hi, at, Ps.At.at(u), j, new, old, four, fn, fo, e)
      +hi1 = K.le.trans(hi, Ps.At.at(u), top, L.fst(Sp.Le(hi, Ps.At.at(u)), Sp.Le(at, Ps.At.at(u)), L.snd(Sp.Le(4n, Ps.At.at(u)), Sp.And(Sp.Le(hi, Ps.At.at(u)), Sp.Le(at, Ps.At.at(u))), ord)), K.le.trans(Ps.At.at(u), 1n+Ps.At.at(u), top, K.le.succ(Ps.At.at(u), Ps.At.at(u), K.le.refl(Ps.At.at(u))), lt))
      +he = Wr.has.end(new, lo, hi, a, k, fn, has)
      scan.new(v, z0, most, p, s, h, m, top, ns, u, j, t, d, ks, q, zs, fv, (four, (fn, (fo, ab))), (cells, (keeps, (mv, (same, (fit, (left, (e, (n, (all, (r, (hq, hs))))))))))), few, (lt, le), a, w,
        (Wr.has.start(new, lo, hi, a, k, fn, has), Wr.has.below(new, lo, hi, a, k, fn, has)),
        (has, (some, (ws, (L.fst({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), kids)))),
        L.snd({Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, qu), size.at(t, m, h, a, k, g, size), (ee, ff),
        K.le.trans(Nat.add(k, a), hi, top, he, hi1), K.le.trans(k, p, s, steps.cell(k, a, hi, ens, p, Ps.At.at(u), top, Mk.Left(new, m), ff, lt, left, he), ps),
        Li.words.app(q, ks, h, new, old, 1n+Ps.At.at(u), L.snd(Sp.Holds(Sp.Tree.cell{t, d, ks}, h, new, old, Nt.Mem.get(h, Ps.At.at(u))), Sp.Holds.list(q, h, new, old, 1n+Ps.At.at(u)), hq)), next)
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl} Tuple{four, Tuple{fn, Tuple{fo, ab}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, hs}}}}}}}}}} Tuple{lt, le} _ Inr{Tuple{+to, Tuple{mark, Tuple{hb, _}}}}:
      +z0 = {In.Zone{lo, hi, at, base, ens, new, old, xs, fl} : In.Zone}
      +k = Sp.Tree.count(ks)
      +ord = In.order(lo, hi, at, Ps.At.at(u), j, new, old, four, fn, fo, e)
      +hi1 = K.le.trans(hi, Ps.At.at(u), top, L.fst(Sp.Le(hi, Ps.At.at(u)), Sp.Le(at, Ps.At.at(u)), L.snd(Sp.Le(4n, Ps.At.at(u)), Sp.And(Sp.Le(hi, Ps.At.at(u)), Sp.Le(at, Ps.At.at(u))), ord)), K.le.trans(Ps.At.at(u), 1n+Ps.At.at(u), top, K.le.succ(Ps.At.at(u), Ps.At.at(u), K.le.refl(Ps.At.at(u))), lt))
      +ha = Wr.has.below(new, lo, hi, a, k, fn, has)
      scan.old(v, z0, most, s, h, m, top, ns, u, j, Sp.Tree.cell{t, d, ks}, q, zs, fv, (four, (fn, (fo, ab))), (cells, (keeps, (mv, (same, (fit, (left, (e, (n, (all, (r, hs)))))))))), few, (lt, le), t, d, a, w,
        (Wr.has.start(new, lo, hi, a, k, fn, has), ha), K.le.trans(1n+a, hi, top, ha, hi1), to, mark, Wr.has.below(ns, base, top, to, k, fit, hb), next)

# The cells that stay, between hi and at, and the bottom frame
def stays.old(z: In.Zone, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +i: Nat, +top: Nat, fine: In.Zone.fine(z), +has: Sp.Spots.has(In.Zone.old(z), a, k), ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Sp.Le(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, _, _, +old, _, +fl} Tuple{_, Tuple{_, Tuple{+fo, _}}}:
      +out = L.snd(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at), fo)
      (Sm.out.first(lo, hi, a, k, some, Sm.out.has(old, lo, hi, at, a, k, out, has)), K.le.trans(a, at, top, K.le.trans(a, Nat.add(k, a), at, L.le.up(k, a), Sm.out.end(old, lo, hi, at, a, k, out, has)), K.le.trans(at, i, top, ai, it)))

def stays.frame(z: In.Zone, -a: Nat, +i: Nat, +top: Nat, +fine: In.Zone.fine(z), g: {a == Rt.Bottom.frame() : Nat}, ai: Sp.Le(In.Zone.at(z), i), it: Sp.Le(i, top)) -> Sp.And(In.Zone.out(z, a), Sp.Le(a, top)):
  match z fine:
    case In.Zone{+lo, +hi, +at, _, _, +new, +old, _, +fl} Tuple{four, Tuple{fn, Tuple{fo, _}}}:
      %Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.And(Sp.Alt(Sp.Le(1n+_, lo), Sp.Le(hi, _)), Sp.Le(_, top))
      (Inl{K.le.trans(3n, 4n, lo, {==}, four)}, K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, lo, top, four, K.le.trans(lo, hi, top, Wr.fit.le(new, lo, hi, fn), K.le.trans(hi, at, top, L.fst(Sp.Le(hi, at), Sm.Spots.out(old, lo, hi, at), fo), K.le.trans(at, i, top, ai, it))))))

def at.le(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs})) -> Sp.Le(In.Zone.at(z), i):
  match z inv:
    case In.Zone{_, _, +at, _, _, _, _, _, +fl} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}:
      %e : Sp.Le(at, _)
      L.le.up(j, at)

def cells.of(z: In.Zone, -h: List<&2, Nt.Wd>, -m: List<&2, Nt.Wd>, -top: Nat, -ns: List<&2, Sp.Spot>, -i: Nat, -j: Nat, -q: Sp.Tree, -zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs})) -> Mk.Cells(In.Zone.new(z), m, h, ns):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{c, _}:
      c

def out.of(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +x: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs}), +few: Sp.Le(Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(q)), top), most), +b: Below(Ps.At.at(u), top, Env.end(v)), +t: Nt.Cell, +d: Bool, +a: Nat,
  +w: {Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, two: Sp.And(In.Zone.out(z, a), Sp.Le(a, top)), next: Next(v, z, most, s, Ps.At.at(u), j)) -> Ends(v, z, most, Env.run(v, z, u, s, m, top)):
  (s1, s2) = two
  scan.out(v, z, most, s, h, m, top, ns, u, j, x, q, zs, fv, fine, inv, few, b, t, d, a, w, s1, s2, next)

def scan.cell(+v: Env, +z: In.Zone, +most: Nat, +p: Nat, +s: Nat, +ps: Sp.Le(p, s), +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +u: Ps.At, +j: Nat, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +q: Sp.Tree, +zs: Sp.Tree, +fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{Sp.Tree.cell{t, d, ks}, q}, zs}), +few: Sp.Le(Nat.add(Nat.add(Nat.add(Sp.Tree.count(ks), Sp.Tree.words(ks)), Sp.Tree.words(q)), top), most), +b: Below(Ps.At.at(u), top, Env.end(v)),
  +fuel: Fuel(z, 2n+p, Ps.At.at(u), Env.end(v)), c: Hp.Ex(Nat, a => Sp.And({Nt.Mem.get(h, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, Kp.Cell.in(t, ks, h, In.Zone.new(z), In.Zone.old(z), a))), next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) ->
  Ends(v, z, most, Env.run(v, z, u, 1n+s, m, top)):
  (+a, (+w, (+size, (+some, wh)))) = c
  match wh:
    case Inl{(+has, kids)}:
      scan.in(v, z, most, p, s, ps, h, m, top, ns, u, j, t, d, ks, q, zs, fv, fine, inv, few, b, a, w, fuel, has, some, kids, size,
        Mk.cells.at(In.Zone.new(z), a, Sp.Tree.count(ks), m, h, ns, cells.of(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{Sp.Tree.cell{t, d, ks}, q}, zs, inv), has), next)
    case Inr{Inl{(+has, _)}}:
      +x = {Sp.Tree.cell{t, d, ks} : Sp.Tree}
      out.of(v, z, most, 1n+s, h, m, top, ns, u, j, x, q, zs, fv, fine, inv, few, b, t, d, a, w,
        stays.old(z, a, Sp.Tree.count(ks), some, Ps.At.at(u), top, fine, has, at.le(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs, inv), K.le.trans(Ps.At.at(u), 1n+Ps.At.at(u), top, K.le.succ(Ps.At.at(u), Ps.At.at(u), K.le.refl(Ps.At.at(u))), L.fst(Sp.Le(1n+Ps.At.at(u), top), Sp.Le(top, Env.end(v)), b))), next)
    case Inr{Inr{(_, (g, _))}}:
      +x = {Sp.Tree.cell{t, d, ks} : Sp.Tree}
      out.of(v, z, most, 1n+s, h, m, top, ns, u, j, x, q, zs, fv, fine, inv, few, b, t, d, a, w,
        stays.frame(z, a, Ps.At.at(u), top, fine, g, at.le(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.con{x, q}, zs, inv), K.le.trans(Ps.At.at(u), 1n+Ps.At.at(u), top, K.le.succ(Ps.At.at(u), Ps.At.at(u), K.le.refl(Ps.At.at(u))), L.fst(Sp.Le(1n+Ps.At.at(u), top), Sp.Le(top, Env.end(v)), b))), next)

# All words
# ---------

# the first of the trees to scan
def head.of(z: In.Zone, -h: List<&2, Nt.Wd>, -m: List<&2, Nt.Wd>, -top: Nat, -ns: List<&2, Sp.Spot>, -i: Nat, -j: Nat, -x: Sp.Tree, -q: Sp.Tree, -zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, Sp.Tree.con{x, q}, zs})) ->
  Sp.Holds(x, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, i)):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{hx, _}, _}}}}}}}}}}}:
      hx

def list.of(z: In.Zone, -h: List<&2, Nt.Wd>, -m: List<&2, Nt.Wd>, -top: Nat, -ns: List<&2, Sp.Spot>, -i: Nat, -j: Nat, -q: Sp.Tree, -zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs})) ->
  Sp.Holds.list(q, h, In.Zone.new(z), In.Zone.old(z), i):
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{hq, _}}}}}}}}}}}:
      hq

# with one step the scan is over
def fuel.no(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +zs: Sp.Tree, +k: Nat, +end: Nat, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs}), fuel: Fuel(z, k, i, end), le: Sp.Le(k, 1n)) -> Sp.Le(1n, 0n):
  match z inv fuel:
    case In.Zone{_, +hi, _, _, +ens, +new, _, _, +fl} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{left, Tuple{_, Tuple{n, _}}}}}}}} Tuple{_, f}:
      +cq = Sp.Tree.count(q)
      L.lin([hi, ens, k, i, top, Mk.Left(new, m), cq], L.C{1n}, L.C{0n},
        [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.P{L.V{5n}, L.V{4n}}, L.V{1n}}, L.F{L.P{L.V{6n}, L.V{3n}}, L.V{4n}}, L.F{L.V{2n}, L.C{1n}}],
        (f, (left, ((%Equal.sym(Nat, Nat.add(cq, i), top, n) : Sp.Le(_, top); K.le.refl(top) : Sp.Le(Nat.add(cq, i), top)), (le, Unit{})))), {==})

def fuel.next(z: In.Zone, +k: Nat, +i: Nat, +end: Nat, fuel: Fuel(z, 1n+k, i, end)) -> Fuel(z, k, 1n+i, end):
  match z fuel:
    case In.Zone{_, +hi, _, _, +ens, _, _, _, +fl} Tuple{e, f}:
      (e, (%Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), K.add.succ(k, i)) : Sp.Le(2n+Nat.add(hi, ens), _); f : Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, 1n+i))))

# a call of the function is a run from its first word on
def call.run(v: Env, z: In.Zone, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> {Env.scan(v, z, 1n+s, i, m, top) == Env.run(v, z, Ps.At.first{i}, s, m, top) : Nt.Res}:
  match v z:
    case Env{_, _, _, _, _, _, _, _} In.Zone{_, _, _, _, _, _, _, _, _}:
      {==}

def call(+v: Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat, e: Ends(v, z, most, Env.run(v, z, Ps.At.first{i}, s, m, top))) -> Scanned(v, z, most, 1n+s, i, m, top):
  onward(v, z, most, Env.scan(v, z, 1n+s, i, m, top), Env.run(v, z, Ps.At.first{i}, s, m, top), call.run(v, z, s, i, m, top), e)

# how many words the steps of a position are enough for
def Steps(u: Ps.At, +q: Nat) -> Nat:
  match u:
    case Ps.At.first{_}:
      1n+q
    case Ps.At.second{_, _}:
      q

def steps.no(-G: Type, u: Ps.At, +p: Nat, h: Sp.Le(2n+p, Steps(u, 0n))) -> G:
  match u:
    case Ps.At.first{_}:
      K.ff(G, h)
    case Ps.At.second{_, _}:
      K.ff(G, h)

def steps.two(u: Ps.At, +p: Nat, +q: Nat, h: Sp.Le(2n+p, Steps(u, 1n+q))) -> Sp.Le(p, q):
  match u:
    case Ps.At.first{_}:
      h
    case Ps.At.second{_, _}:
      K.le.trans(p, 1n+p, q, K.le.succ(p, p, K.le.refl(p)), h)

# c: how many words there are at most. Each one is a step of the proof, and each pointer and each
# second word a step of the run
def scan.any(c: Nat, tr: Sp.Tree, u: Ps.At, q: Nat, +v: Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, +fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, tr, zs}), +few: Sp.Le(Nat.add(Sp.Tree.words(tr), top), most), +fuel: Fuel(z, c, Ps.At.at(u), Env.end(v)), +cq: Sp.Le(c, Steps(u, q))) -> Ends(v, z, most, Env.run(v, z, u, q, m, top)):
  match c tr u q:
    case 0n +tr0 +u0 +q0:
      K.ff(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), fuel.no(z, h, m, top, ns, Ps.At.at(u0), j, tr0, zs, 0n, Env.end(v), inv, fuel, {==}))
    case 1n +tr0 +u0 +q0:
      K.ff(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), fuel.no(z, h, m, top, ns, Ps.At.at(u0), j, tr0, zs, 1n, Env.end(v), inv, fuel, {==}))
    case 2n+(+p) Sp.Tree.nil{} +u0 +q0:
      scan.nil(v, z, most, q0, h, m, top, ns, u0, j, zs, fv, inv, few, within(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, zs, 2n+p, Env.end(v), inv, fuel))
    case 2n+(+p) Sp.Tree.con{Sp.Tree.leaf{+x}, +rest} Ps.At.first{+a} +q0:
      leaf.first(v, z, most, q0, h, m, top, ns, a, j, x, rest, zs, fv, inv, few, below(z, h, m, top, ns, a, j, Sp.Tree.leaf{x}, rest, zs, 2n+p, Env.end(v), inv, fuel),
        L.snd({x == Nt.Mem.get(h, a) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, a)) == True{} : Bool}, head.of(z, h, m, top, ns, a, j, Sp.Tree.leaf{x}, rest, zs, inv)),
        inv2 => few2 => scan.any(1n+p, rest, Ps.At.second{a, Nt.Mem.get(m, a)}, q0, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, fuel.next(z, 1n+p, a, Env.end(v), fuel), cq))
    case 2n+(+p) Sp.Tree.con{Sp.Tree.leaf{+x}, +rest} Ps.At.second{+a, +w} 1n+(+q0):
      leaf.second(v, z, most, 1n+q0, h, m, top, ns, a, w, j, x, rest, zs, fv, inv, few, below(z, h, m, top, ns, 1n+a, j, Sp.Tree.leaf{x}, rest, zs, 2n+p, Env.end(v), inv, fuel),
        L.snd({x == Nt.Mem.get(h, 1n+a) : Nt.Wd}, {Sp.Wd.is_plain(Nt.Mem.get(h, 1n+a)) == True{} : Bool}, head.of(z, h, m, top, ns, 1n+a, j, Sp.Tree.leaf{x}, rest, zs, inv)),
        inv2 => few2 => call(v, z, most, q0, 2n+a, m, top, scan.any(1n+p, rest, Ps.At.first{2n+a}, q0, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, fuel.next(z, 1n+p, 1n+a, Env.end(v), fuel), K.le.trans(1n+p, 2n+p, 1n+q0, K.le.succ(p, p, K.le.refl(p)), cq))))
    case 2n+(+p) Sp.Tree.con{Sp.Tree.leaf{+x}, +rest} Ps.At.second{+a, +w} 0n:
      K.ff(Ends(v, z, most, Env.run(v, z, Ps.At.second{a, w}, 0n, m, top)), cq)
    case 2n+(+p) Sp.Tree.con{Sp.Tree.cell{+t, +d, +ks}, +rest} +u0 0n:
      steps.no(Ends(v, z, most, Env.run(v, z, u0, 0n, m, top)), u0, p, cq)
    case 2n+(+p) Sp.Tree.con{Sp.Tree.cell{+t, +d, +ks}, +rest} +u0 1n+(+q0):
      +x = {Sp.Tree.cell{t, d, ks} : Sp.Tree}
      +i = Ps.At.at(u0)
      +pq = steps.two(u0, p, q0, cq)
      scan.cell(v, z, most, p, q0, pq, h, m, top, ns, u0, j, t, d, ks, rest, zs, fv, fine, inv, few, below(z, h, m, top, ns, i, j, x, rest, zs, 2n+p, Env.end(v), inv, fuel), fuel,
        Kp.cell.inv(t, d, ks, h, In.Zone.new(z), In.Zone.old(z), Nt.Mem.get(h, i), head.of(z, h, m, top, ns, i, j, x, rest, zs, inv)),
        +h2 => +m2 => +top2 => +ns2 => +q2 => +zs2 => inv2 => few2 => call(v, z, most, q0, 1n+i, m2, top2, scan.any(1n+p, q2, Ps.At.first{1n+i}, q0, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, fuel.next(z, 1n+p, i, Env.end(v), fuel), pq)))
    case 2n+(+p) Sp.Tree.con{Sp.Tree.nil{}, +rest} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), head.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, rest, zs, inv))
    case 2n+(+p) Sp.Tree.con{Sp.Tree.con{+x1, +x2}, +rest} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), head.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.con{x1, x2}, rest, zs, inv))
    case 2n+(+p) Sp.Tree.leaf{+x} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.leaf{x}, zs, inv))
    case 2n+(+p) Sp.Tree.cell{+t, +d, +ks} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Env.run(v, z, u0, q0, m, top)), list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.cell{t, d, ks}, zs, inv))

# FACT
def scan.run(k: Nat, +v: Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +zs: Sp.Tree, +fv: Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, zs}), +few: Sp.Le(Nat.add(Sp.Tree.words(q), top), most), +fuel: Fuel(z, k, i, Env.end(v))) -> Scanned(v, z, most, k, i, m, top):
  match k:
    case 0n:
      K.ff(Scanned(v, z, most, 0n, i, m, top), fuel.no(z, h, m, top, ns, i, j, q, zs, 0n, Env.end(v), inv, fuel, {==}))
    case 1n+(+p):
      call(v, z, most, p, i, m, top, scan.any(1n+p, q, Ps.At.first{i}, p, v, z, most, h, m, top, ns, j, zs, fv, fine, inv, few, fuel, K.le.refl(1n+p)))
