# collector: Rt.scan
# ==================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_soon.bend as So
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ../../../Shared/proofs/split.bend as By
import ./gc_does.bend as Gcd
import ../../Select/impl.bend as Imp
import ./gc_ops.bend as Gco
import ./gc_fits.bend as Gcf

# Runs
# ----

def add.ens(+z: In.Zone) -> Nat:
  Nat.add(In.Zone.hi(z), In.Zone.ens(z))

def Follow(+v: Lk.Env, +z: In.Zone, +k: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk.Env.call(v, z, Rt.Rt.follow(), k, Nt.Wd.adr{a}, m, top)

def Scan(+v: Lk.Env, +z: In.Zone, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  Lk.Env.call(v, z, Rt.Rt.scan(), k, Nt.Wd.adr{i}, m, top)

# the run from the position u on; q: the steps of its calls
def Run(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match v z:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, _} In.Zone{+lo, +hi, _, _, _, _, _, _, _}:
      Ps.Run(u, q, m, Sp.Regs.adr(hp, lim, lo, hi, top, full, en, next), g, fs)

# after a word that is no pointer, the same call looks at the next one, or a new one does
def After(u: Ps.At, +v: Lk.Env, +z: In.Zone, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat) -> Nt.Res:
  match u:
    case Ps.At.first{+a}:
      Run(v, z, Ps.At.second{a, Nt.Mem.get(m, a)}, q, m, top)
    case Ps.At.second{+a, _}:
      Scan(v, z, q, 2n+a, m, top)

def run.plain(v: Lk.Env, z: In.Zone, +u: Ps.At, +q: Nat, +m: List<&2, Nt.Wd>, +top: Nat, fv: Lk.Env.fine(v), +lt: Sp.Le(1n+Ps.At.at(u), top), +le: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v)), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, Ps.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Run(v, z, u, q, m, top) == After(u, v, z, q, m, top) : Nt.Res}:
  match v z u fv:
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _} Ps.At.first{+a} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      -t3 = List.length(&2, Nt.Wd, [Nt.Wd.adr{a}])
      +t1 = Sp.Regs.adr(hp, lim, lo, hi, top, full, en, nx)
      +w = Nt.Mem.get(m, a)
      +t2 = Nt.Wds.snoc([Nt.Wd.adr{a}], w)
      +s = Hp.State.of(m, t1, g)
      +ptr = Rt.Scan.move(0n, Ps.Next(0n), Ps.More(0n))
      -t4: Nt.Ins = Nt.Ins.if{Nt.Test.ptr{}, Rt.L(1n), Imp.Exp.any(), ptr, Ps.Other()}
      Equal.trans(Nt.Res, Ps.Scan(1n+q, a, m, t1, g, fs), Nt.Ins.run(1n+q, Gcd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{a}], s, fs), Ps.Run(Ps.At.second{a, w}, q, m, t1, g, fs), {\{Nt.Fun: +f2 => +n => +c2 => find2 => len2 => (-t5 = Nt.Ins.run(1n+q, c2, [Nt.Wd.adr{a}], s, fs); (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f2), Some{Nt.Fun{f2, n, c2}}, find2) : {Nt.Res.code(Nt.Fun.code(_, t3), c2 => Nt.Ins.run(1n+q, c2, [Nt.Wd.adr{a}], s, fs)) == t5 : Nt.Res}; %Equal.sym(Bool, Nat.is_eq(n, t3), True{}, len2) : {Nt.Res.code(Nt.Fun.code.if(_, c2), c2 => Nt.Ins.run(1n+q, c2, [Nt.Wd.adr{a}], s, fs)) == t5 : Nt.Res}; {==})); \{}} : @d2: Nt.Fun -> @find2: {Nt.Fun.find(fs, Gcd.Fun.name(d2)) == Some{d2} : Maybe<&2, Nt.Fun>} -> @len2: K.Yes(Nat.is_eq(Gcd.Fun.takes(d2), t3)) -> {Sp.Fn.run(1n+q, Gcd.Fun.name(d2), [Nt.Wd.adr{a}], s, fs) == Nt.Ins.run(1n+q, Gcd.Fun.body(d2), [Nt.Wd.adr{a}], s, fs) : Nt.Res}}(Rt.Fun.scan(), f, {==}), (+r = Nt.Ins.run(1n+q, Ps.Other(), t2, s, fs); Gcd.if.to(Nt.State.test(s, Nt.Test.lt{}, Rt.L(0n), Rt.Reg(Nt.Reg.top()), [Nt.Wd.adr{a}]), True{}, u => Nt.Ins.run(1n+q, Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, t4}, [Nt.Wd.adr{a}], s, fs), u => Nt.Ins.run(1n+q, Rt.Ret(Nt.Wd.num{0n}), [Nt.Wd.adr{a}], s, fs), r, Gco.lt.yes(a, top, lt), Gcd.word.to(Nt.State.exp(s, Nt.Exp.load{Rt.L(0n), 0n}, [Nt.Wd.adr{a}]), w, v => Nt.Ins.run(1n+q, t4, Nt.Wds.snoc([Nt.Wd.adr{a}], v), s, fs), r, Gco.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), Gcd.if.to(Nt.State.test(s, Nt.Test.ptr{}, Rt.L(1n), Imp.Exp.any(), t2), False{}, u => Nt.Ins.run(1n+q, ptr, t2, s, fs), u => Nt.Ins.run(1n+q, Ps.Other(), t2, s, fs), r, no, {==})))))
    case Lk.Env{+hp, +lim, +full, +en, +nx, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _} Ps.At.second{+a, +w} Tuple{+e, Tuple{+c, Tuple{f, _}}}:
      +r = {Sp.Regs.adr(hp, lim, lo, hi, top, full, en, nx) : Sp.Regs}
      +il = K.le.trans(1n+a, 2n+a, end, K.succ.refl(a), le)
      Gcd.does.ok(Ps.Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, r, g), fs, Ps.Scan(q, 2n+a, m, r, g, fs), Inl{(Ps.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, Gco.plus(a, 1n, Gcf.below(1n+a, end, c, il)), Gco.lt.yes(1n+a, top, lt)), (Nt.Mem.get(m, 1n+a), (Gco.load(m, Hp.Eng.pages(g), end, a, 1n, e, le), Inr{(no, ([Nt.Wd.adr{2n+a}], (Ps.one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, Gco.plus(a, 2n, Gcf.below(2n+a, end, c, le))), {==})))})))})

# lo <= hi
def ordered(z: In.Zone, fine: In.Zone.fine(z)) -> Sp.Le(In.Zone.lo(z), In.Zone.hi(z)):
  match z fine:
    case In.Zone{+lo, +hi, _, _, _, +new, _, _, _} Tuple{_, Tuple{fn, _}}:
      Wr.fit.le(new, lo, hi, fn)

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

def call(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +top: Nat, e: Ends(v, z, most, Run(v, z, Ps.At.first{i}, s, m, top))) -> Scanned(v, z, most, 1n+s, i, m, top):
  onward(v, z, most, Scan(v, z, 1n+s, i, m, top), Run(v, z, Ps.At.first{i}, s, m, top), {\{Lk.Env: _ => _ => _ => _ => _ => _ => _ => _ => \{In.Zone: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @v2: Lk.Env -> @z2: In.Zone -> {Scan(v2, z2, 1n+s, i, m, top) == Run(v2, z2, Ps.At.first{i}, s, m, top) : Nt.Res}}(v, z), e)

# Rt.follow
# ---------

# how Rt.follow ends, and with it the calls of it that go on: more cells have moved, and the
# scan is where it was
def Followed(+v: Lk.Env, +z: In.Zone, +most: Nat, +i: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, h2 => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, q2 => Hp.Ex(List<&2, Bool>, es2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, Sp.And(In.Inv(z, In.Phase{h2, m2, top2, ns2, i, j, q2, es2, zs2}), Sp.Le(Nat.add(So.Due(q2, es2), top2), most))))))))))

# steps for a call that starts when the old space ends at top. Each call makes this longer
def Enough(+z: In.Zone, +k: Nat, +top: Nat) -> Data:
  Sp.Le(2n+add.ens(z), Nat.add(k, top))

# the last of the words that wait
def Last(+n: Nat, +i: Nat, +y: Nat) -> Data:
  Hp.Ex(Nat, c => Sp.And({n == 1n+c : Nat}, {Nat.add(c, i) == y : Nat}))

def ends.at(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs})) -> {Nat.add(Sp.Tree.count(q), i) == top : Nat}:
  match z inv:
    case In.Zone{_, _, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}}}:
      n

# the memory is large enough for what a scan makes
def Room(+z: In.Zone, +v: Lk.Env) -> Data:
  Sp.Le(In.Zone.ens(z), Lk.Env.end(v))

def two.of(+z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +b: Nat, fine: In.Zone.fine(z), inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +ib: Sp.Le(i, b)) -> Sp.Le(2n, b):
  K.le.trans(2n, 4n, b, {==}, K.le.trans(4n, i, b, K.p2.fst(Sp.Le(4n, i), Sp.And(Sp.Le(In.Zone.hi(z), i), Sp.Le(In.Zone.at(z), i)), Lk.order(z, h, m, top, ns, i, j, q, es, zs, fine, inv)), ib))

# there are steps for the words of any cell
def deep.of(+z: In.Zone, +s: Nat, +top: Nat, enough: Enough(z, 2n+s, top), te: Sp.Le(top, In.Zone.ens(z))) -> Sp.Le(In.Zone.hi(z), s):
  L.le([In.Zone.hi(z), In.Zone.ens(z), s, top], [L.F{L.p.C2(), L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.V{3n}, L.V{1n}}], L.V{0n}, L.V{2n}, (enough, (te, {==})))

# what Rt.follow does with the last word, which waits
def Follows(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +i: Nat, +j: Nat) -> Type:
  @+h: List<&2, Nt.Wd> -> @+m: List<&2, Nt.Wd> -> @+y: Nat -> @+ns: List<&2, Sp.Spot> -> @+q: Sp.Tree -> @+es: List<&2, Bool> -> @+zs: Sp.Tree -> In.Inv(z, In.Phase{h, m, 1n+y, ns, i, j, q, es, zs}) ->
    Sp.Le(Nat.add(So.Due(q, es), 1n+y), most) -> Sp.Le(i, y) -> Enough(z, s, 1n+y) -> Followed(v, z, most, i, j, Follow(v, z, s, y, m, 1n+y))

def follow.few(-G: Type, k: Nat, +z: In.Zone, +top: Nat, enough: Enough(z, k, top), le: Sp.Le(k, 1n), te: Sp.Le(top, In.Zone.ens(z))) -> G:
  K.ff(G, L.le([In.Zone.hi(z), In.Zone.ens(z), k, top], [L.F{L.p.C2(), L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{2n}, L.C{1n}}, L.F{L.V{3n}, L.V{1n}}], L.C{1n}, L.C{0n}, (enough, (le, (te, {==})))))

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
        {\{Tuple: +c => \{Tuple: n2 => e6 => {\{Inl: \{Tuple: no => _ => (h, (m, (1n+y, (ns, (q, (es, (zs, ({\{Lk.Env: +hp => +lim => +full => +en => +nx => +g => +fs => +end => \{In.Zone: +lo => +hi => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e5 => \{Tuple: +c5 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => f => +le2 => Ps.follow.plain(1n+s, y, m, hp, lim, lo, hi, 1n+y, full, en, nx, g, fs, f, end, e5, c5, le2, no); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v2: Lk.Env -> @z2: In.Zone -> @fv2: Lk.Env.fine(v2) -> @+le2: Sp.Le(1n+y, Lk.Env.end(v2)) -> {Follow(v2, z2, 1n+(1n+s), y, m, 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v2, z2, m, 1n+y)} : Nt.Res}}(v, z, fv, K.le.trans(1n+y, 1n+y, Lk.Env.end(v), K.le.refl(1n+y), Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room))), (inv, few))))))))); \{}}; \{Inr: \{Inl: \{Tuple: +t => \{Tuple: +d => \{Tuple: +a => \{Tuple: +ou => \{Tuple: w => \{Tuple: o => \{Tuple: la => _ => (+te = Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room); (h, (m, (1n+y, (ns, (q, (es, (zs, ({\{Lk.Env: +hp2 => +lim2 => +full2 => +en2 => +nx2 => +g2 => +fs2 => +end2 => \{In.Zone: +lo2 => +hi2 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e2 => \{Tuple: +c2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => f2 => +le3 => +ord2 => +lb2 => still2 => Ps.follow.out(1n+s, y, m, hp2, lim2, lo2, hi2, 1n+y, full2, en2, nx2, g2, fs2, f2, end2, e2, c2, le3, t, d, ou, a, w, ord2, lb2, still2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v3: Lk.Env -> @z3: In.Zone -> @fv3: Lk.Env.fine(v3) -> @+le3: Sp.Le(1n+y, Lk.Env.end(v3)) -> @+ord2: Sp.Le(In.Zone.lo(z3), In.Zone.hi(z3)) -> @+lb2: Sp.Le(a, Lk.Env.end(v3)) -> @still2: In.Zone.out(z3, a) -> {Follow(v3, z3, 1n+(1n+s), y, m, 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v3, z3, m, 1n+y)} : Nt.Res}}(v, z, fv, K.le.trans(1n+y, 1n+y, Lk.Env.end(v), K.le.refl(1n+y), te), ordered(z, fine), K.le.trans(a, 1n+y, Lk.Env.end(v), la, te), o), (inv, few)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Tuple: +t => \{Tuple: +d => \{Tuple: +a => \{Tuple: +ou => \{Tuple: w => \{Tuple: r => \{Tuple: la => \{Tuple: +to => \{Tuple: +m2 => \{Tuple: +h2 => \{Tuple: +ns2 => \{Tuple: +q2 => \{Tuple: +es2 => \{Tuple: +zs2 => \{Inl: \{Tuple: call => \{Tuple: inv2 => \{Tuple: few2 => _ => (+te = Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room); (h2, (Nt.Wds.set(m2, y, Nt.Wd.ptr{t, d, to, ou}), (1n+y, (ns2, (q2, (es2, (zs2, ({\{Lk.Env: +hp3 => +lim3 => +full3 => +en3 => +nx3 => +g3 => +fs3 => +end3 => \{In.Zone: +lo3 => +hi3 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e3 => \{Tuple: +c3 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => f3 => +le4 => +lb3 => +call2 => \{Tuple: +r1 => r2 => Ps.follow.old(1n+s, y, m, hp3, lim3, lo3, hi3, 1n+y, full3, en3, nx3, g3, fs3, f3, end3, e3, c3, le4, two.of(z, h, m, 1n+y, ns, i, j, q, es, zs, y, fine, inv, iy), t, d, ou, a, w, r1, r2, lb3, to, m2, 1n+y, call2, K.le.refl(1n+y)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v4: Lk.Env -> @z4: In.Zone -> @fv4: Lk.Env.fine(v4) -> @+le4: Sp.Le(1n+y, Lk.Env.end(v4)) -> @+lb3: Sp.Le(a, Lk.Env.end(v4)) -> @+call2: {Lk.Env.call(v4, z4, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, 1n+y) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v4, z4, m2, 1n+y)} : Nt.Res} -> @r3: In.Zone.in(z4, a) -> {Follow(v4, z4, 1n+(1n+s), y, m, 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v4, z4, Nt.Wds.set(m2, y, Nt.Wd.ptr{t, d, to, ou}), 1n+y)} : Nt.Res}}(v, z, fv, K.le.trans(1n+y, 1n+y, Lk.Env.end(v), K.le.refl(1n+y), te), K.le.trans(a, 1n+y, Lk.Env.end(v), la, te), call, r), (inv2, few2)))))))))); \{}}; \{}}; \{}}; \{Inr: \{Tuple: +y2 => \{Tuple: +ty => \{Tuple: call => \{Tuple: +inv2 => \{Tuple: few2 => _ => (+te = Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, Lk.Env.end(v), inv, room); +m3 = Nt.Wds.set(m2, y, Nt.Wd.ptr{t, d, to, ou}); +tf = Lk.within(z, h2, m3, 1n+y2, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room); %Equal.sym(Nt.Res, Follow(v, z, 2n+s, y, m, 1n+y), Follow(v, z, 1n+s, y2, m3, 1n+y2), {\{Lk.Env: +hp4 => +lim4 => +full4 => +en4 => +nx4 => +g4 => +fs4 => +end4 => \{In.Zone: +lo4 => +hi4 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: +e4 => \{Tuple: +c4 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => f4 => +le5 => +lb4 => +call3 => \{Tuple: +r12 => r22 => +ly2 => Ps.follow.new(1n+s, y, m, hp4, lim4, lo4, hi4, 1n+y, full4, en4, nx4, g4, fs4, f4, end4, e4, c4, le5, two.of(z, h, m, 1n+y, ns, i, j, q, es, zs, y, fine, inv, iy), t, d, ou, a, w, r12, r22, lb4, to, m2, y2, call3, ty, ly2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v5: Lk.Env -> @z5: In.Zone -> @fv5: Lk.Env.fine(v5) -> @+le5: Sp.Le(1n+y, Lk.Env.end(v5)) -> @+lb4: Sp.Le(a, Lk.Env.end(v5)) -> @+call3: {Lk.Env.call(v5, z5, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, 1n+y) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v5, z5, m2, 1n+y2)} : Nt.Res} -> @r4: In.Zone.in(z5, a) -> @+ly2: Sp.Le(y2, Lk.Env.end(v5)) -> {Follow(v5, z5, 1n+(1n+s), y, m, 1n+y) == Follow(v5, z5, 1n+s, y2, Nt.Wds.set(m2, y, Nt.Wd.ptr{t, d, to, ou}), 1n+y2) : Nt.Res}}(v, z, fv, K.le.trans(1n+y, 1n+y, Lk.Env.end(v), K.le.refl(1n+y), te), K.le.trans(a, 1n+y, Lk.Env.end(v), la, te), call, r, K.le.trans(y2, 1n+y2, Lk.Env.end(v), K.le.succ(y2, y2, K.le.refl(y2)), tf))) : Followed(v, z, most, i, j, _); follow.run(1n+s, v, z, most, i, j, fv, fine, room)(h2, m3, y2, ns2, q2, es2, zs2, inv2, few2, K.le.trans(i, y, y2, iy, K.le.trans(y, 1n+y, y2, K.le.trans(y, 1n+y, 1n+y, K.le.succ(y, y, K.le.refl(y)), K.le.refl(1n+y)), ty)), L.le([In.Zone.hi(z), In.Zone.ens(z), s, 1n+y, y2], [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, (enough, (ty, {==}))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @ca2: Lk.Case(v, z, most, 1n+s, h, m, 1n+y, i, j, y) -> Followed(v, z, most, i, j, Follow(v, z, 2n+s, y, m, 1n+y))}((%e6 : Lk.Case(v, z, most, 1n+s, h, m, 1n+y, i, j, _); Lk.look(v, z, most, s, h, m, 1n+y, ns, i, j, q, es, zs, c, fv, fine, inv, few, L.le.rev(1n+c, Sp.Tree.count(q), n2), room, deep.of(z, s, 1n+y, enough, Lk.within(z, h, m, 1n+y, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))) : Lk.Case(v, z, most, 1n+s, h, m, 1n+y, i, j, y))); \{}}; \{}} : @l2: Last(Sp.Tree.count(q), i, y) -> Followed(v, z, most, i, j, Follow(v, z, 2n+s, y, m, 1n+y))}(By.nat(Sp.Tree.count(q), n => @+e: {Nat.add(n, i) == 1n+y : Nat} -> Last(n, i, y), +e => K.ff(Last(0n, i, y), L.le([i, y], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], L.C{1n}, L.C{0n}, (iy, (L.le.rev(1n+y, i, e), {==})))), +p => +e => (p, ({==}, L.le.eq(Nat.add(p, i), y, L.eq.le(1n+Nat.add(p, i), 1n+y, e), L.le.rev(1n+y, 1n+Nat.add(p, i), e)))))(ends.at(z, h, m, 1n+y, ns, i, j, q, es, zs, inv)))

# there are enough steps, and the memory reaches ens
def Fuel(z: In.Zone, +k: Nat, +i: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(In.Zone.ens(z), end), Sp.Le(2n+add.ens(z), Nat.add(k, i)))

# the scan goes on at 1 + i
def Next(+v: Lk.Env, +z: In.Zone, +most: Nat, +k: Nat, +i: Nat, +j: Nat) -> Type:
  @+h2: List<&2, Nt.Wd> -> @+m2: List<&2, Nt.Wd> -> @+top2: Nat -> @+ns2: List<&2, Sp.Spot> -> @+q2: Sp.Tree -> @+es2: List<&2, Bool> -> @+zs2: Sp.Tree -> In.Inv(z, In.Phase{h2, m2, top2, ns2, 1n+i, 1n+j, q2, es2, zs2}) ->
    Sp.Le(Nat.add(So.Due(q2, es2), top2), most) -> Scanned(v, z, most, k, 1n+i, m2, top2)

def few.tail(+q: Sp.Tree, +es: List<&2, Bool>, +top: Nat, +most: Nat, few: Sp.Le(Nat.add(So.Due(q, es), top), most)) -> Sp.Le(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), most):
  K.le.trans(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), Nat.add(So.Due(q, es), top), most, L.le.right(So.Due(So.Tree.tail(q), So.Flags.tail(es)), So.Due(q, es), top, So.due.tail(q, es)), few)

# one step of a scan. s: the steps of its calls are 1 + s
def step(+v: Lk.Env, +z: In.Zone, +most: Nat, +s: Nat, +u: Ps.At, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u), j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +room: Room(z, v), +steps: Sp.Le(2n+add.ens(z), Nat.add(2n+s, Ps.At.at(u))),
  +lt: Sp.Le(1n+Ps.At.at(u), top), ca: Lk.Case(v, z, most, 1n+s, h, m, top, Ps.At.at(u), j, Ps.At.at(u)), plain: In.Inv(z, In.Phase{h, m, top, ns, 1n+Ps.At.at(u), 1n+j, So.Tree.tail(q), So.Flags.tail(es), zs}) -> Sp.Le(Nat.add(So.Due(So.Tree.tail(q), So.Flags.tail(es)), top), most) -> Ends(v, z, most, After(u, v, z, 1n+s, m, top)),
  next: Next(v, z, most, 1n+s, Ps.At.at(u), j)) -> Ends(v, z, most, Run(v, z, u, 1n+s, m, top)):
  match ca:
    case Inl{(no, mv)}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), After(u, v, z, 1n+s, m, top), run.plain(v, z, u, 1n+s, m, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), no),
        plain(In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), few.tail(q, es, top, most, few)))
    case Inr{Inl{(+t, (+d, (+a, (+ou, (w, (o, (la, mv)))))))}}:
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m, top), {\{Lk.Env: hp => lim => full => en => nx => g => fs => end => \{In.Zone: lo => hi => _ => _ => _ => _ => _ => _ => _ => \{Tuple: e => \{Tuple: c => \{Tuple: f => _ => le2 => ord2 => lb2 => still2 => Ps.pass.out(u, 1n+s, m, hp, lim, lo, hi, top, full, en, nx, g, fs, f, end, e, c, lt, le2, t, d, ou, a, w, ord2, lb2, still2); \{}}; \{}}; \{}}; \{}}; \{}} : @v2: Lk.Env -> @z2: In.Zone -> @fv2: Lk.Env.fine(v2) -> @+le2: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v2)) -> @+ord2: Sp.Le(In.Zone.lo(z2), In.Zone.hi(z2)) -> @+lb2: Sp.Le(a, Lk.Env.end(v2)) -> @still2: In.Zone.out(z2, a) -> {Run(v2, z2, u, 1n+s, m, top) == Scan(v2, z2, 1n+s, 1n+Ps.At.at(u), m, top) : Nt.Res}}(v, z, fv, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), ordered(z, fine), K.le.trans(a, top, Lk.Env.end(v), la, te), o),
        next(h, m, top, ns, So.Tree.tail(q), So.Flags.tail(es), zs, In.skip(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, inv, lt, mv), few.tail(q, es, top, most, few)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inl{(call, (inv2, (few2, mv)))}))))))))))))))}}:
      +t1 = Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, to, ou})
      +te = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room)
      +m3 = t1
      onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m3, top),
        {\{Lk.Env: hp2 => lim2 => full2 => en2 => nx2 => g2 => fs2 => end2 => \{In.Zone: lo2 => hi2 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: e2 => \{Tuple: c2 => \{Tuple: f2 => _ => le3 => lb3 => call2 => \{Tuple: r1 => r2 => Ps.pass.old(u, 1n+s, m, hp2, lim2, lo2, hi2, top, full2, en2, nx2, g2, fs2, f2, end2, e2, c2, lt, le3, two.of(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, r1, r2, lb3, to, m2, top, call2, K.le.refl(top)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v3: Lk.Env -> @z3: In.Zone -> @fv3: Lk.Env.fine(v3) -> @+le3: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v3)) -> @+lb3: Sp.Le(a, Lk.Env.end(v3)) -> @+call2: {Lk.Env.call(v3, z3, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, ou}, Lk.Env.state(v3, z3, m2, top)} : Nt.Res} -> @r3: In.Zone.in(z3, a) -> {Run(v3, z3, u, 1n+s, m, top) == Scan(v3, z3, 1n+s, 1n+Ps.At.at(u), t1, top) : Nt.Res}}(v, z, fv, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), K.le.trans(a, top, Lk.Env.end(v), la, te), call, r),
        next(h2, m3, top, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, top, ns2, Ps.At.at(u), j, q2, es2, zs2, inv2, lt, mv), few.tail(q2, es2, top, most, few2)))
    case Inr{Inr{(+t, (+d, (+a, (+ou, (w, (r, (la, (+to, (+m2, (+h2, (+ns2, (+q2, (+es2, (+zs2, Inr{(+y, (+ty, (call, (+inv2, (few2, mv)))))}))))))))))))))}}:
      +t2: Nt.Wd = Nt.Wd.ptr{t, d, to, ou}
      +i = Ps.At.at(u)
      +m3 = Nt.Wds.set(m2, i, t2)
      +iy = K.le.trans(1n+i, top, y, lt, ty)
      {\{Tuple: h4 => \{Tuple: +m4 => \{Tuple: +top4 => \{Tuple: ns4 => \{Tuple: q4 => \{Tuple: es4 => \{Tuple: zs4 => \{Tuple: e3 => \{Tuple: inv4 => few4 => (+te2 = Lk.within(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Lk.Env.end(v), inv, room); onward(v, z, most, Run(v, z, u, 1n+s, m, top), Scan(v, z, 1n+s, 1n+Ps.At.at(u), m4, top4), {\{Lk.Env: hp3 => lim3 => full3 => en3 => nx3 => g3 => fs3 => end3 => \{In.Zone: lo3 => hi3 => _ => _ => _ => _ => _ => _ => _ => \{Tuple: e22 => \{Tuple: c3 => \{Tuple: f22 => _ => le22 => lb22 => call22 => \{Tuple: r12 => r22 => ly2 => follow2 => Ps.pass.new(u, 1n+s, m, hp3, lim3, lo3, hi3, top, full3, en3, nx3, g3, fs3, f22, end3, e22, c3, lt, le22, two.of(z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), fine, inv, K.le.refl(Ps.At.at(u))), t, d, ou, a, w, r12, r22, lb22, to, m2, y, call22, ty, ly2, m4, top4, follow2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @v22: Lk.Env -> @z22: In.Zone -> @fv22: Lk.Env.fine(v22) -> @+le22: Sp.Le(1n+Ps.At.at(u), Lk.Env.end(v22)) -> @+lb22: Sp.Le(a, Lk.Env.end(v22)) -> @+call22: {Lk.Env.call(v22, z22, Rt.Rt.move(), 1n+s, Nt.Wd.ptr{t, d, a, ou}, m, top) == Nt.Res.ret{t2, Lk.Env.state(v22, z22, m2, 1n+y)} : Nt.Res} -> @r32: In.Zone.in(z22, a) -> @+ly2: Sp.Le(y, Lk.Env.end(v22)) -> @+follow2: {Follow(v22, z22, 1n+s, y, Nt.Wds.set(m2, Ps.At.at(u), t2), 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v22, z22, m4, top4)} : Nt.Res} -> {Run(v22, z22, u, 1n+s, m, top) == Scan(v22, z22, 1n+s, 1n+Ps.At.at(u), m4, top4) : Nt.Res}}(v, z, fv, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te2), K.le.trans(a, top, Lk.Env.end(v), la, te2), call, r, K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), Lk.within(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, Lk.Env.end(v), inv2, room)), e3), next(h4, m4, top4, ns4, q4, es4, zs4, inv4, few4))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @f3: Followed(v, z, most, 1n+Ps.At.at(u), 1n+j, Follow(v, z, 1n+s, y, Nt.Wds.set(m2, Ps.At.at(u), t2), 1n+y)) -> Ends(v, z, most, Run(v, z, u, 1n+s, m, top))}(follow.run(1n+s, v, z, most, 1n+i, 1n+j, fv, fine, room)(h2, m3, y, ns2, So.Tree.tail(q2), So.Flags.tail(es2), zs2, In.skip(z, h2, m3, 1n+y, ns2, i, j, q2, es2, zs2, inv2, K.le.succ(1n+i, y, iy), mv), few.tail(q2, es2, 1n+y, most, few2), iy, L.le([In.Zone.hi(z), In.Zone.ens(z), s, i, y], [L.F{L.p.C2(), L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}], L.p.C2(), L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{1n}, L.V{4n}}}, (steps, (iy, {==})))))

# with one step the scan is over
def fuel.no(-G: Type, +z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +k: Nat, +end: Nat, +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), fuel: Fuel(z, k, i, end), le: Sp.Le(k, 1n)) -> G:
  (_, f) = fuel
  K.ff(G, L.le([In.Zone.hi(z), In.Zone.ens(z), k, i, top, Sp.Tree.count(q)], [L.F{L.p.C2(), L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{4n}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{3n}}, L.V{4n}}, L.F{L.V{2n}, L.C{1n}}], L.C{1n}, L.C{0n}, (f, (Lk.within(z, h, m, top, ns, i, j, q, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))), (L.eq.le(Nat.add(Sp.Tree.count(q), i), top, ends.at(z, h, m, top, ns, i, j, q, es, zs, inv)), (le, {==}))))))

def fuel.next(+z: In.Zone, +k: Nat, +i: Nat, +end: Nat, fuel: Fuel(z, 1n+k, i, end)) -> Fuel(z, k, 1n+i, end):
  (e, f) = fuel
  (e, (%Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), K.add.succ(k, i)) : Sp.Le(2n+add.ens(z), _); f : Sp.Le(2n+add.ens(z), Nat.add(k, 1n+i))))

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
      K.trans.succ(p, q, h)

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
      {\{Nil: +inv3 => (+n = ends.at(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, Nil{}, zs, inv3); (h, (m, (top, (ns, (j, (zs, ({\{Lk.Env: hp => lim => full => en => nx => g => fs => end => \{In.Zone: lo => hi => _ => _ => _ => _ => _ => _ => _ => \{Tuple: e2 => \{Tuple: c2 => \{Tuple: f => _ => il2 => Ps.pass.end(u0, q0, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, nx, g, fs, f, end, e2, c2, il2, L.le.rev(top, Ps.At.at(u0), n)); \{}}; \{}}; \{}}; \{}}; \{}} : @v2: Lk.Env -> @z2: In.Zone -> @fv2: Lk.Env.fine(v2) -> @+il2: Sp.Le(Ps.At.at(u0), Lk.Env.end(v2)) -> {Run(v2, z2, u0, q0, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v2, z2, m, top)} : Nt.Res}}(v, z, fv, K.le.trans(Ps.At.at(u0), top, Lk.Env.end(v), L.eq.le(Ps.At.at(u0), top, n), Lk.within(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, Nil{}, zs, Lk.Env.end(v), inv3, K.p2.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+add.ens(z), Nat.add(2n+p, Ps.At.at(u0))), fuel)))), ((%n : In.Inv(z, In.Phase{h, m, top, ns, _, j, Sp.Tree.nil{}, Nil{}, zs}); inv3), few))))))))); \{Con: e => rest2 => inv3 => Empty.absurd(Ends(v, z, most, Run(v, z, u0, q0, m, top)), Lk.soon.of(z, h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, Con{e, rest2}, zs, inv3)); \{}}} : @es3: List<&2, Bool> -> @+inv3: In.Inv(z, In.Phase{h, m, top, ns, Ps.At.at(u0), j, Sp.Tree.nil{}, es3, zs}) -> Ends(v, z, most, Run(v, z, u0, q0, m, top))}(es, inv)
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.first{+a} 1n+(+s):
      +tq = {tr : Sp.Tree}
      +room = K.p2.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+add.ens(z), Nat.add(2n+p, a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.le([In.Zone.hi(z), In.Zone.ens(z), p, s, a], [L.F{L.p.C2(), L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}], L.p.C2(), L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, (K.p2.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+add.ens(z), Nat.add(2n+p, a)), fuel), (steps.two(u, p, s, cq), {==})))
      step(v, z, most, s, u, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk.look(v, z, most, s, h, m, top, ns, a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          deep.of(z, s, top, K.le.trans(2n+add.ens(z), Nat.add(2n+s, a), Nat.add(2n+s, top), enough, L.le.sum(2n+s, 2n+s, a, top, K.le.refl(2n+s), K.trans.succ(a, top, lt))), Lk.within(z, h, m, top, ns, a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))),
        inv2 => few2 => scan.any(1n+p, rest, So.Flags.tail(es), Ps.At.second{a, Nt.Mem.get(m, a)}, 1n+s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), steps.two(u, p, s, cq)),
        h2 => +m2 => +top2 => ns2 => q2 => es2 => zs2 => inv2 => few2 => call(v, z, most, s, 1n+a, m2, top2, scan.any(1n+p, q2, es2, Ps.At.first{1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, fuel.next(z, 1n+p, a, Lk.Env.end(v), fuel), steps.two(u, p, s, cq))))
    case 2n+(+p) Sp.Tree.con{+x, +rest} Ps.At.second{+a, +w} 1n+(+s):
      +t1 = fuel.next(z, 1n+p, 1n+a, Lk.Env.end(v), fuel)
      +tq = {tr : Sp.Tree}
      +room = K.p2.fst(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+add.ens(z), Nat.add(2n+p, 1n+a)), fuel)
      +lt = Lk.under(z, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, inv, K.le.of_zero(Sp.Tree.count(rest)))
      +enough = L.le([In.Zone.hi(z), In.Zone.ens(z), p, s, 1n+a], [L.F{L.p.C2(), L.P{L.P{L.C{2n}, L.V{2n}}, L.V{4n}}}, L.F{L.V{2n}, L.V{3n}}], L.p.C2(), L.P{L.P{L.C{2n}, L.V{3n}}, L.V{4n}}, (K.p2.snd(Sp.Le(In.Zone.ens(z), Lk.Env.end(v)), Sp.Le(2n+add.ens(z), Nat.add(2n+p, 1n+a)), fuel), (steps.two(u, p, s, cq), {==})))
      step(v, z, most, s, u, h, m, top, ns, j, tq, es, zs, fv, fine, inv, few, room, enough, lt,
        Lk.look(v, z, most, s, h, m, top, ns, 1n+a, j, tq, es, zs, 0n, fv, fine, inv, few, K.le.of_zero(Sp.Tree.count(rest)), room,
          deep.of(z, s, top, K.le.trans(2n+add.ens(z), Nat.add(2n+s, 1n+a), Nat.add(2n+s, top), enough, L.le.sum(2n+s, 2n+s, 1n+a, top, K.le.refl(2n+s), K.le.trans(1n+a, 1n+1n+a, top, K.succ.refl(a), lt))), Lk.within(z, h, m, top, ns, 1n+a, j, tq, es, zs, In.Zone.ens(z), inv, K.le.refl(In.Zone.ens(z))))),
        inv2 => few2 => call(v, z, most, s, 2n+a, m, top, scan.any(1n+p, rest, So.Flags.tail(es), Ps.At.first{2n+a}, s, v, z, most, h, m, top, ns, 1n+j, zs, fv, fine, inv2, few2, t1, steps.two(u, p, s, cq))),
        h2 => +m2 => +top2 => ns2 => q2 => es2 => zs2 => inv2 => few2 => call(v, z, most, s, 1n+1n+a, m2, top2, scan.any(1n+p, q2, es2, Ps.At.first{1n+1n+a}, s, v, z, most, h2, m2, top2, ns2, 1n+j, zs2, fv, fine, inv2, few2, t1, steps.two(u, p, s, cq))))
    case 2n+(+p) Sp.Tree.con{_, _} +u0 0n:
      steps.no(Ends(v, z, most, Run(v, z, u0, 0n, m, top)), u0, p, cq)
    case 2n+_ Sp.Tree.leaf{+x} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Run(v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, tr, es, zs, inv))
    case 2n+_ Sp.Tree.cell{+t, +d, +ks} +u0 +q0:
      Empty.absurd(Ends(v, z, most, Run(v, z, u0, q0, m, top)), Lk.list.of(z, h, m, top, ns, Ps.At.at(u0), j, tr, es, zs, inv))

# FACT
def scan.run(k: Nat, +v: Lk.Env, +z: In.Zone, +most: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z),
  +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}), +few: Sp.Le(Nat.add(So.Due(q, es), top), most), +fuel: Fuel(z, k, i, Lk.Env.end(v))) -> Scanned(v, z, most, k, i, m, top):
  match k:
    case 0n:
      fuel.no(Scanned(v, z, most, 0n, i, m, top), z, h, m, top, ns, i, j, q, es, zs, 0n, Lk.Env.end(v), inv, fuel, {==})
    case 1n+(+p):
      call(v, z, most, p, i, m, top, scan.any(1n+p, q, es, Ps.At.first{i}, p, v, z, most, h, m, top, ns, j, zs, fv, fine, inv, few, fuel, K.le.refl(1n+p)))
