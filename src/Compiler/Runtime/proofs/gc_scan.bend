# collector: Rt.scan
# ==================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_soon.bend as So
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk

# Runs
# ----

def Follow(+v: Lk.Env, +z: In.Zone, +k: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk.Env.call(v, z, Rt.Rt.follow(), k, Nt.Wd.adr{a}, m, top)

def Scan(+v: Lk.Env, +z: In.Zone, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk.Env.call(v, z, Rt.Rt.scan(), k, Nt.Wd.adr{i}, m, top)

# the run from the position u on; q: the steps of its calls
def Run(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match v z:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, _} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _}:
      Ps.Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs)

# after a word that is no pointer, the same call looks at the next one, or a new one does
def After(u: Ps.At, +v: Lk.Env, +z: In.Zone, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match u:
    case Ps.At.first{+a}:
      Run(v, z, Ps.At.second{a, Nt.Mem.get(m, a)}, q, m, top)
    case Ps.At.second{+a, _}:
      Scan(v, z, q, 2n+a, m, top)

# a call of the function is a run from its first word on
def call.run(v: Lk.Env, z: In.Zone, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> {Scan(v, z, 1n+s, i, m, top) == Run(v, z, Ps.At.first{i}, s, m, top) : Nt.Res}:
  match v z:
    case Lk.Env{_, _, _, _, _, _, _, _} In.Zone{_, _, _, _, _, _, _, _, _, _}:
      {==}

# One word
# --------

def run.end(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +il: Sp.Le(Ps.At.at(u), Lk.Env.end(v)), +le: Sp.Le(top, Ps.At.at(u))) -> {Run(v, z, u, q, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps.pass.end(u, q, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, il, le)

def run.plain(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, Ps.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Run(v, z, u, q, m, top) == After(u, v, z, q, m, top) : Nt.Res}:
  match v z u fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Ps.At.first{+a} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps.plain.first(q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, le, no)
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Ps.At.second{+a, +w} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps.plain.second(q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e, c, lt, le, no)

# lo <= hi
def ordered(z: In.Zone, fine: In.Zone.fine(z)) -> Sp.Le(In.Zone.lo(z), In.Zone.hi(z)):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _, _} Tuple{_, Tuple{fn, _}}:
      Wr.fit.le(new, lo, hi, fn)

def run.out(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: In.Zone.out(z, b)) ->
  {Run(v, z, u, q, m, top) == Scan(v, z, q, 1n+Ps.At.at(u), m, top) : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      Ps.pass.out(u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, t, d, ou, b, w, ord, lb, still)

def run.old(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +call: {Lk.Env.call(v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, top)} : Nt.Res}, r: In.Zone.in(z, b)) ->
  {Run(v, z, u, q, m, top) == Scan(v, z, q, 1n+Ps.At.at(u), Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), top) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}} Tuple{+r1, +r2}:
      Ps.pass.old(u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, top, call, K.le.refl(top))

def run.new(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +call: {Lk.Env.call(v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, r: In.Zone.in(z, b), +more: Sp.Le(top, y), +ly: Sp.Le(y, Lk.Env.end(v)), +m4: List<&2, Nt.Wd>, +top4: Nat,
  +follow: {Follow(v, z, q, y, Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m4, top4)} : Nt.Res}) ->
  {Run(v, z, u, q, m, top) == Scan(v, z, q, 1n+Ps.At.at(u), m4, top4) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{f, _}}} Tuple{+r1, +r2}:
      Ps.pass.new(u, q, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, y, call, more, ly, m4, top4, follow)

def follow.plain(v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Follow(v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}}:
      Ps.follow.plain(q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, no)

def follow.out(v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: In.Zone.out(z, b)) ->
  {Follow(v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m, top)} : Nt.Res}:
  match v z fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}}:
      Ps.follow.out(q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, t, d, ou, b, w, ord, lb, still)

def follow.old(v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +call: {Lk.Env.call(v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, top)} : Nt.Res}, r: In.Zone.in(z, b)) ->
  {Follow(v, z, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, to, ou}), top)} : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}} Tuple{+r1, +r2}:
      Ps.follow.old(q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, top, call, K.le.refl(top))

def follow.new(v: Lk.Env, z: In.Zone, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +le: Sp.Le(1n+a, Lk.Env.end(v)), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +w: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lb: Sp.Le(b, Lk.Env.end(v)), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +call: {Lk.Env.call(v, z, Rt.Rt.move(), q, Nt.Wd.ptr{t, d, b, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, r: In.Zone.in(z, b), +more: Sp.Le(top, y), +ly: Sp.Le(y, Lk.Env.end(v))) ->
  {Follow(v, z, 1n+q, a, m, top) == Follow(v, z, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, to, ou}), 1n+y) : Nt.Res}:
  match v z fv r:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _} Tuple{+e, Tuple{+c, Tuple{_, Tuple{_, Tuple{_, f}}}}} Tuple{+r1, +r2}:
      Ps.follow.new(q, a, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, le, two, t, d, ou, b, w, r1, r2, lb, to, m2, y, call, more, ly)

# Rt.follow
# ---------

# how Rt.follow ends, and with it the calls of it that go on: more cells have moved, and the
# scan is where it was
def Followed(+v: Lk.Env, +z: In.Zone, +most: Nat, +i: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, q2 => Hp.Ex(List<&2, Bool>, es2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, Sp.And(In.Inv(z, In.Phase{h2, m2, top2, ns2, i, j, q2, es2, zs2}), Sp.Le(Nat.add(So.Due(q2, es2), top2), most))))))))))

def followed.on(+v: Lk.Env, +z: In.Zone, +most: Nat, +i: Nat, +j: Nat, -r: Nt.Res, -r1: Nt.Res, e: {r == r1 : Nt.Res}, s: Followed(v, z, most, i, j, r1)) -> Followed(v, z, most, i, j, r):
  %Equal.sym(Nt.Res, r, r1, e) : Followed(v, z, most, i, j, _)
  s

# steps for a call that starts when the old space ends at top. Each call makes this longer
def Enough(+z: In.Zone, +k: Nat, +top: Nat) -> Data:
  Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(k, top))

# the last of the words that wait
def Last(+n: Nat, +i: Nat, +y: Nat) -> Data:
  Hp.Ex(Nat, c => Sp.And({n == 1n+c : Nat}, {Nat.add(c, i) == y : Nat}))

def last.of(n: Nat, +i: Nat, +y: Nat, +e: {Nat.add(n, i) == 1n+y : Nat}, +le: Sp.Le(i, y)) -> Last(n, i, y):
  match n:
    case 0n:
      K.ff(Last(0n, i, y), L.lin([i, y], L.C{1n}, L.C{0n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (le, (L.eq.le(1n+y, i, e), Unit{})), {==}))
    case 1n+(+p):
      (p, ({==}, L.le.anti(Nat.add(p, i), y, L.le.eq(1n+Nat.add(p, i), 1n+y, e), L.eq.le(1n+y, 1n+Nat.add(p, i), e))))

def ends.at(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> {Nat.add(Sp.Tree.count(q), i) == top : Nat}:
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      n

# the memory is large enough for what a scan makes
def Room(+z: In.Zone, +v: Lk.Env) -> Data:
  Sp.Le(In.Zone.ens(z), Lk.Env.end(v))

def two.of(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +ib: Sp.Le(i, b)) -> Sp.Le(2n, b):
  K.le.trans(2n, 4n, b, {==}, K.le.trans(4n, i, b, L.fst(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), Lk.order(z, h, m, top, ns, i, j, q, es, zs, fine, inv)), ib))

# there are steps for the words of any cell
def deep.of(+z: In.Zone, +s: Nat, +top: Nat, enough: Enough(z, 2n+s, top), te: Sp.Le(top, In.Zone.ens(z))) -> Sp.Le(In.Zone.hi(z), s):
  L.lin([In.Zone.hi(z), In.Zone.ens(z), s, top], L.V{0n}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.V{3n}, L.V{1n}}], (enough, (te, Unit{})), {==})

# what Rt.follow does with the last word, which waits
def Follows(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +j: Nat) -> Type:
  @+h: List<&2, Nt.Wd> -> @+m: List<&2, Nt.Wd> -> @+y: Nat -> @+ns: List<&2, Sp.Spot> -> @+q: Sp.Tree -> @+es: List<&2, Bool> -> @+zs: Sp.Tree -> In.Inv(z, In.Phase{h, m, 1n+y, ns, i, j, q, es, zs}) ->
    Sp.Le(Nat.add(So.Due(q, es), 1n+y), most) -> Sp.Le(i, y) -> Enough(z, s, 1n+y) -> Followed(v, z, most, i, j, Follow(v, z, s, y, m, 1n+y))

def follow.case(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +ib: Sp.Le(i, b), +room: Room(z, v), +enough: Enough(z, 2n+s, top), +lt: Sp.Le(1n+b, top),
  ca: Lk.Case(v, z, most, 1n+s, h, m, top, i, j, b), again: Follows(v, z, most, 1n+s, i, j)) -> Followed(v, z, most, i, j, Follow(v, z, 2n+s, b, m, top)):
  match ca:
    case Inl{(no, _)}:
      (h, (m, (top, (ns, (q, (es, (zs, (follow.plain(v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)), no), (inv, few)))))))))
    case Inr{Inl{(+t, (+d, (+a, (+ou, (w, (o, (la, _)))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      (h, (m, (top, (ns, (q, (es, (zs, (follow.out(v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), t, d, ou, a, w, ordered(z, fine), Lk.near.fits(v, a, top, fv, te, la), o), (inv, few)))))))))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inl{(call, (inv2, (few2, _)))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      (h2, (Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, ou}), (top, (ns2, (q2, (es2, (zs2, (follow.old(v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), two.of(z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, call, r), (inv2, few2)))))))))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inr{(+y, (+ty, (call, (+inv2, (few2, _)))))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room)
      +m3 = Nt.Wds.set(m2, b, Nt.Wd.ptr{t, d, to, ou})
      +tf = Lk.within(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room)
      followed.on(v, z, most, i, j, Follow(v, z, 2n+s, b, m, top), Follow(v, z, 1n+s, y, m3, 1n+y),
        follow.new(v, z, 1n+s, b, m, top, fv, K.le.trans(1n+b, top, Lk.Env.end(v), lt, te), two.of(z, h, m, top, ns, i, j, q, es, zs, b, fine, inv, ib), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, y, call, r, ty, K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), tf)),
        again(h2, m3, y, ns2, q2, es2, zs2, inv2, few2, K.le.trans(i, b, y, ib, K.le.trans(b, top, y, K.le.trans(b, 1n+b, top, K.le.succ(b, b, K.le.refl(b)), lt), ty)),
          L.lin([In.Zone.hi(z), In.Zone.ens(z), s, top, y], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (enough, (ty, Unit{})), {==})))

def follow.last(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +y: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, 1n+y, ns, i, j, q, es, zs}),
  +few: Sp.Le(Nat.add(So.Due(q, es), 1n+y), most), +iy: Sp.Le(i, y), +room: Room(z, v), +enough: Enough(z, 2n+s, 1n+y), l: Last(Sp.Tree.count(q), i, y), again: Follows(v, z, most, 1n+s, i, j)) -> Followed(v, z, most, i, j, Follow(v, z, 2n+s, y, m, 1n+y)):
  (+c, (n, +e)) = l
  follow.case(v, z, most, s, h, m, 1n+y, ns, i, j, q, es, zs, y, fv, fine, inv, few, iy, room, enough, K.le.refl(1n+y),
    (%e : Lk.Case(v, z, most, 1n+s, h, m, 1n+y, i, j, _); Lk.look(v, z, most, s, h, m, 1n+y, ns, i, j, q, es, zs, c, fv, fine, inv, few, L.eq.le(1n+c, Sp.Tree.count(q), n), room, deep.of(z, s, 1n+y, enough, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z)))))
      : Lk.Case(v, z, most, 1n+s, h, m, 1n+y, i, j, y)), again)

def follow.few(-G: Type, k: Nat, +z: In.Zone, +top: Nat, enough: Enough(z, k, top), le: Sp.Le(k, 1n), te: Sp.Le(top, In.Zone.ens(z))) -> G:
  K.ff(G, L.lin([In.Zone.hi(z), In.Zone.ens(z), k, top], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{2n}, L.C{1n}}, L.F{L.V{3n}, L.V{1n}}], (enough, (le, (te, Unit{}))), {==}))

def follow.run(k: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +i: Nat, +j: Nat, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +room: Room(z, v)) -> Follows(v, z, most, k, i, j):
  match k:
    case 0n:
      +h => +m => +y => +ns => +q => +es => +zs => inv => few => iy => enough =>
        follow.few(Followed(v, z, most, i, j, Follow(v, z, 0n, y, m, 1n+y)), 0n, z, 1n+y, enough, {==}, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))
    case 1n:
      +h => +m => +y => +ns => +q => +es => +zs => inv => few => iy => enough =>
        follow.few(Followed(v, z, most, i, j, Follow(v, z, 1n, y, m, 1n+y)), 1n, z, 1n+y, enough, {==}, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))
    case 2n+(+s):
      +h => +m => +y => +ns => +q => +es => +zs => +inv => +few => +iy => +enough =>
        follow.last(v, z, most, s, h, m, y, ns, i, j, q, es, zs, fv, fine, inv, few, iy, room, enough, last.of(Sp.Tree.count(q), i, y, ends.at(z, h, m, 1n+y, ns, i, j, q, es, zs, inv), iy), follow.run(1n+s, v, z, most, i, j, fv, fine, room))

# Rt.scan
# -------

# r is how a scan ends: all words up to top have become the new ones, and top is at most most
def Ends(+v: Lk.Env, +z: In.Zone, +most: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Nat, j2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
      Sp.And(In.Inv(z, In.Phase{h2, m2, top2, ns2, top2, j2, Sp.Tree.nil{}, Nil{}, zs2}), Sp.Le(top2, most)))))))))

def Scanned(+v: Lk.Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Data:
  Ends(v, z, most, Scan(v, z, k, i, m, top))

# a run that goes on as another one ends as it does
def onward(+v: Lk.Env, +z: In.Zone, +most: Nat, -r: Nt.Res, -r1: Nt.Res, e: {r == r1 : Nt.Res}, s: Ends(v, z, most, r1)) -> Ends(v, z, most, r):
  %Equal.sym(Nt.Res, r, r1, e) : Ends(v, z, most, _)
  s

# there are enough steps, and the memory reaches ens
def Fuel(z: In.Zone, +k: Nat, +i: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(In.Zone.ens(z), end), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(k, i)))

# the scan goes on at 1 + i
def Next(+v: Lk.Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +j: Nat) -> Type:
  @+h2: List<&2, Nt.Wd> -> @+m2: List<&2, Nt.Wd> -> @+top2: Nat -> @+ns2: List<&2, Sp.Spot> -> @+q2: Sp.Tree -> @+es2: List<&2, Bool> -> @+zs2: Sp.Tree -> In.Inv(z, In.Phase{h2, m2, top2, ns2, 1n+i, 1n+j, q2, es2, zs2}) ->
    Sp.Le(Nat.add(So.Due(q2, es2), top2), most) -> Scanned(v, z, most, k, 1n+i, m2, top2)

def few.tail(+q: Sp.Tree, +es: List<&2, Bool>, +top: Nat, +most: Nat, few: Sp.Le(Nat.add(So.Due(q, es), top), most)) -> Sp.Le(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), most):
  K.le.trans(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), Nat.add(So.Due(q, es), top), most, L.le.right(So.Due(So.Tree.tail(q), So.Flags.tail(es)), So.Due(q, es), top, So.due.tail(q, es)), few)

# the cell moves now, and others after it
def step.new(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +u: Ps.At, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, q, es, zs}), +room: Room(z, v), +lt: Sp.Le(1n+Ps.At.at(u), top),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +a: Nat, +w: {Nt.Mem.get(m, Ps.At.at(u)) == Nt.Wd.ptr{t, d, a, ou} : Nt.Wd}, r: In.Zone.in(z, a), +la: Sp.Le(a, top), +to: Nat, +m2: List<&2, Nt.Wd>, +y: Nat, +ty: Sp.Le(top, y),
  +call: {Lk.Env.call(v, z, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v, z, m2, 1n+y)} : Nt.Res}, +ly: Sp.Le(y, Lk.Env.end(v)),
  f: Followed(v, z, most, 1n+Ps.At.at(u), 1n+j, Follow(v, z, 1n+s, y, Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou}), 1n+y)), next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) -> Ends(v, z, most, Run(v, z, u, 1n+s, m, top)):
  (+h4, (+m4, (+top4, (+ns4, (+q4, (+es4, (+zs4, (e, (inv4, few4))))))))) = f
  +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
  onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m4, top4),
    run.new(v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two.of(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, y, call, r, ty, ly, m4, top4, e),
    next(h4, m4, top4, ns4, q4, es4, zs4, inv4, few4))

# one step of a scan. s: the steps of its calls are 1 + s
def step(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +u: Ps.At, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +room: Room(z, v), +steps: Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, Ps.At.at(u))),
  +lt: Sp.Le(1n+Ps.At.at(u), top), ca: Lk.Case(v, z, most, 1n+s, h, m, top, Ps.At.at(u), j, Ps.At.at(u)), plain: In.Inv(z, In.Phase{h, m, top, ns, 1n+Ps.At.at(u), 1n+j, So.Tree.tail(q), So.Flags.tail(es), zs}) -> Sp.Le(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), most) -> Ends(v, z, most, After(u, v, z, 1n+s, m, top)),
  next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) -> Ends(v, z, most, Run(v, z, u, 1n+s, m, top)):
  match ca:
    case Inl{(no, mv)}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), After(u, v, z, 1n+s, m, top), run.plain(v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), no),
        plain(In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), few.tail(q, es, top, most, few)))
    case Inr{Inl{(+t, (+d, (+a, (+ou, (w, (o, (la, mv)))))))}}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m, top), run.out(v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), t, d, ou, a, w, ordered(z, fine), Lk.near.fits(v, a, top, fv, te, la), o),
        next(h, m, top, ns, So.Tree.tail(q), So.Flags.tail(es), zs, In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), few.tail(q, es, top, most, few)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inl{(call, (inv2, (few2, mv)))}))))))))))))))}}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      +m3 = Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou})
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m3, top),
        run.old(v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two.of(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, K.le.trans(a, top, Lk.Env.end(v), la, te), to, m2, call, r),
        next(h2, m3, top, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, top, ns2, Ps.At.at(u), j, q2, es2, zs2, inv2, lt, mv), few.tail(q2, es2, top, most, few2)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inr{(+y, (+ty, (call, (+inv2, (few2, mv)))))}))))))))))))))}}:
      +i = Ps.At.at(u)
      +m3 = Nt.Wds.set(m2, i, Nt.Wd.ptr{t, d, to, ou})
      +iy = K.le.trans(1n+i, top, y, lt, ty)
      step.new(v, z, most, s, u, h, m, top, ns, j, q, es, zs, fv, fine, inv, room, lt, t, d, ou, a, w, r, la, to, m2, y, ty, call, K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), Lk.within(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room)),
        follow.run(1n+s, v, z, most, 1n+i, 1n+j, fv, fine, room)(h2, m3, y, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, inv2, K.le.succ(1n+i, y, iy), mv), few.tail(q2, es2, 1n+y, most, few2), iy,
          L.lin([In.Zone.hi(z), In.Zone.ens(z), s, i, y], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], (steps, (iy, Unit{})), {==})),
        next)

# with one step the scan is over
def fuel.no(-G: Type, +z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +k: Nat, +end: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), fuel: Fuel(z, k, i, end), le: Sp.Le(k, 1n)) -> G:
  (_, f) = fuel
  K.ff(G, L.lin([In.Zone.hi(z), In.Zone.ens(z), k, i, top, Sp.Tree.count(q)], L.C{1n}, L.C{0n},
    [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{4n}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{4n}}, L.F{L.V{2n}, L.C{1n}}],
    (f, (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), (L.le.eq(Nat.add(Sp.Tree.count(q), i), top, ends.at(z, h, m, top, ns, i, j, q, es, zs, inv)), (le, Unit{})))), {==}))

def fuel.next(+z: In.Zone, +k: Nat, +i: Nat, +end: Nat, fuel: Fuel(z, 1n+k, i, end)) -> Fuel(z, k, 1n+i, end):
  (e, f) = fuel
  (e, (%Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), K.add.succ(k, i)) : Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), _); f : Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(k, 1n+i))))

def call(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat, e: Ends(v, z, most, Run(v, z, Ps.At.first{i}, s, m, top))) -> Scanned(v, z, most, 1n+s, i, m, top):
  onward(v, z, most, Scan(v, z, 1n+s, i, m, top), Run(v, z, Ps.At.first{i}, s, m, top), call.run(v, z, s, i, m, top), e)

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

# All words
# ---------

def scan.nil(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, es: List<&2, Bool>, +u: Ps.At, fv: Lk.Env.fine(v), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, es, zs}), few: Sp.Le(top, most), +room: Room(z, v)) -> Ends(v, z, most, Run(v, z, u, s, m, top)):
  match es:
    case Nil{}:
      +n = ends.at(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Nil{}, zs, inv)
      (h, (m, (top, (ns, (j, (zs, (run.end(v, z, u, s, m, top, fv, K.le.trans(Ps.At.at(u), top, Lk.Env.end(v), L.le.eq(Ps.At.at(u), top, n), Lk.within(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Nil{}, zs, Lk.Env.end(v), inv, room)), L.eq.le(top, Ps.At.at(u), n)),
        ((%n : In.Inv(z, In.Phase{h, m, top, ns, _, j, Sp.Tree.nil{}, Nil{}, zs}); inv), few))))))))
    case Con{+e, +rest}:
      Empty.absurd(Ends(v, z, most, Run(v, z, u, s, m, top)), Lk.soon.of(z, h, m, top, ns, Ps.At.at(u), j, Sp.Tree.nil{}, Con{e, rest}, zs, inv))

# c: how many words there are at most. Each one is a step of the proof, and each pointer and each
# second word a step of the run
def scan.any(c: Nat, tr: Sp.Tree, +es: List<&2, Bool>, u: Ps.At, q: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, tr, es, zs}), +few: Sp.Le(Nat.add(So.Due(tr, es), top), most), +fuel: Fuel(z, c, Ps.At.at(u), Lk.Env.end(v)), +cq: Sp.Le(c, Steps(u, q))) -> Ends(v, z, most, Run(v, z, u, q, m, top)):
  match c tr u q:
    case 0n +tr0 +u0 +q0:
      fuel.no(Ends(v, z, most, Run(v, z, u0, q0, m, top)), z, h, m, top, ns, Ps.At.at(u0), j, tr0, es, zs, 0n, Lk.Env.end(v), inv, fuel, {==})
    case 1n +tr0 +u0 +q0:
      fuel.no(Ends(v, z, most, Run(v, z, u0, q0, m, top)), z, h, m, top, ns, Ps.At.at(u0), j, tr0, es, zs, 1n, Lk.Env.end(v), inv, fuel, {==})
    case 2n+(+p) Sp.Tree.nil{} +u0 +q0:
      scan.nil(v, z, most, q0, h, m, top, ns, j, zs, es, u0, fv, inv, few, L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, Ps.At.at(u0))), fuel))
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.first{+a} 1n+(+s):
      +tq = {Sp.Tree.con{x, rest} : Sp.Tree}
      +room = L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.lin([In.Zone.hi(z), In.Zone.ens(z), p, s, a], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}],
        (L.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, a)), fuel), (steps.two(Ps.At.first{a}, p, s, cq), Unit{})), {==})
      step(v, z, most, s, Ps.At.first{a}, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk.look(v, z, most, s, h, m, top, ns, a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          deep.of(z, s, top, K.le.trans(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, a), Nat.add(2n+s, top), enough, L.le.both(2n+s, 2n+s, a, top, K.le.refl(2n+s), K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), lt))), Lk.within(z, h, m, top, ns, a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))),
        inv2 => few2 => scan.any(1n+p, rest, So.Flags.tail(es), Ps.At.second{a, Nt.Mem.get(m, a)}, 1n+s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), steps.two(Ps.At.first{a}, p, s, cq)),
        +h2 => +m2 => +top2 => +ns2 => +q2 => +es2 => +zs2 => inv2 => few2 => call(v, z, most, s, 1n+a, m2, top2, scan.any(1n+p, q2, es2, Ps.At.first{1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), steps.two(Ps.At.first{a}, p, s, cq))))
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.second{+a, +w} 1n+(+s):
      +tq = {Sp.Tree.con{x, rest} : Sp.Tree}
      +room = L.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, 1n+a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.lin([In.Zone.hi(z), In.Zone.ens(z), p, s, 1n+a], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}],
        (L.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+p, 1n+a)), fuel), (steps.two(Ps.At.second{a, w}, p, s, cq), Unit{})), {==})
      step(v, z, most, s, Ps.At.second{a, w}, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk.look(v, z, most, s, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          deep.of(z, s, top, K.le.trans(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(2n+s, 1n+a), Nat.add(2n+s, top), enough, L.le.both(2n+s, 2n+s, 1n+a, top, K.le.refl(2n+s), K.le.trans(1n+a, 1n+1n+a, top, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), lt))), Lk.within(z, h, m, top, ns, 1n+a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))),
        inv2 => few2 => call(v, z, most, s, 2n+a, m, top, scan.any(1n+p, rest, So.Flags.tail(es), Ps.At.first{2n+a}, s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, fuel.next(z, 1n+p, 1n+a, Lk.Env.end(v), fuel), steps.two(Ps.At.second{a, w}, p, s, cq))),
        +h2 => +m2 => +top2 => +ns2 => +q2 => +es2 => +zs2 => inv2 => few2 => call(v, z, most, s, 1n+1n+a, m2, top2, scan.any(1n+p, q2, es2, Ps.At.first{1n+1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, fuel.next(z, 1n+p, 1n+a, Lk.Env.end(v), fuel), steps.two(Ps.At.second{a, w}, p, s, cq))))
    case 2n+(+p) Sp.Tree.con{_, _} +u0 0n:
      steps.no(Ends(v, z, most, Run(v, z, u0, 0n, m, top)), u0, p, cq)
    case 2n+_ Sp.Tree.leaf{+x} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Run(v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.leaf{x}, es, zs, inv))
    case 2n+_ Sp.Tree.cell{+t, +d, +ks} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Run(v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.cell{t, d, ks}, es, zs, inv))

# FACT
def scan.run(k: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +fuel: Fuel(z, k, i, Lk.Env.end(v))) -> Scanned(v, z, most, k, i, m, top):
  match k:
    case 0n:
      fuel.no(Scanned(v, z, most, 0n, i, m, top), z, h, m, top, ns, i, j, q, es, zs, 0n, Lk.Env.end(v), inv, fuel, {==})
    case 1n+(+p):
      call(v, z, most, p, i, m, top, scan.any(1n+p, q, es, Ps.At.first{i}, p, v, z, most, h, m, top, ns, j, zs, fv, fine, inv, few, fuel, K.le.refl(1n+p)))
