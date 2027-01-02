# flat: the functions and labels of each term
# ===========================================
#
# FACT term: the code of the term t with the arguments ds names the labels of t only, and it
# has at most Cap(t) / 2 functions, and one more when arguments wait. The cases of the
# induction come first, one for each kind of term.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../../Shared/proofs/lin.bend as L
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ./few_flat.bend as F
import ./few_ops.bend as O
import ./few_naive.bend as R
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Terms
# -----

# the label k of a match: the code of its fields may name True and False too
def Label(+k: N.Key(), +xs: N.Keys()) -> Data:
  K.P2(N.In(xs, k), S.Arm.only(k, xs))

# the labels of the parts of t that run
def Term.only(t: Bk.Term, +xs: N.Keys()) -> Data:
  match t:
    case Bk.Term.Ann{x, _}:
      Term.only(x, xs)
    case Bk.Term.Let{_, v, f}:
      K.P2(Term.only(v, xs), Term.only(f, xs))
    case Bk.Term.Min{a, b}:
      K.P2(Term.only(a, xs), Term.only(b, xs))
    case Bk.Term.Lam{_, b}:
      Term.only(b, xs)
    case Bk.Term.App{_, f, x}:
      K.P2(Term.only(f, xs), Term.only(x, xs))
    case Bk.Term.Tup{_, a, b}:
      K.P2(Term.only(a, xs), Term.only(b, xs))
    case Bk.Term.Prj{h}:
      Term.only(h, xs)
    case Bk.Term.Mat{+k, h, m}:
      K.P2(Label(k, xs), K.P2(Term.only(h, xs), Term.only(m, xs)))
    case Bk.Term.Lab{+k}:
      N.In(xs, k)
    case Bk.Term.Rwt{e, _, f}:
      K.P2(Term.only(e, xs), Term.only(f, xs))
    case _:
      Unit

def Cap(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Ref{_}:
      3n
    case Bk.Term.Ann{x, _}:
      2n+Cap(x)
    case Bk.Term.Let{_, v, f}:
      3n+Nat.add(Cap(v), Cap(f))
    case Bk.Term.Min{a, b}:
      5n+Nat.add(Cap(a), Cap(b))
    case Bk.Term.Lam{_, b}:
      4n+Cap(b)
    case Bk.Term.App{_, f, x}:
      9n+Nat.add(Cap(f), Cap(x))
    case Bk.Term.Tup{_, a, b}:
      3n+Nat.add(Cap(a), Cap(b))
    case Bk.Term.Prj{h}:
      4n+Cap(h)
    case Bk.Term.Mat{_, h, m}:
      5n+Nat.add(Cap(h), Cap(m))
    case Bk.Term.Efq{}:
      3n
    case Bk.Term.Rwt{e, _, f}:
      3n+Nat.add(Cap(e), Cap(f))
    case _:
      1n

# Applications
# ------------

def push0(+f: Cd.Code, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hf: O.Fit(f, xs, m1), hc: O.Fit(c, xs, m2)) -> O.Fit(Cd.Code.push{f, Nil{}, c}, xs, 1n+Nat.add(m1, m2)):
  (f1, f2) = hf
  (c1, c2) = hc
  ((f1, c1), L.le.sum(F.Code.funs(f), m1, F.Code.funs(c), m2, f2, c2))

def run.any(+dead: Bool, +sf: O.Mask(), +cf: Cd.Code, +sx: O.Mask(), +x: Cd.Code, -xs: N.Keys(), +capf: Nat, +capx: Nat, +q: S.Quans(xs), +hf: R.Good(cf, xs, capf), +hx: R.Good(x, xs, capx)) ->
  R.Res(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Te.app.loc(dead), x), cf)), Nil{}, xs, 9n+Nat.add(capf, capx)):
  +t1: L.E = L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}
  +f = F.Code.funs(cf)
  +g = F.Code.funs(x)
  +j = {Te.app.loc(dead) : Cd.Code}
  R.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(j, x), cf), xs, 1n+Nat.add(1n+Nat.add(0n, g), f), 9n+Nat.add(capf, capx),
    O.wait(sx, sf, Nv.Code.then(j, x), cf, xs, 1n+Nat.add(0n, g), f, q, O.then(j, x, xs, 0n, g, (Unit{}, {==}), R.good.fit(x, xs, capx, hx)), R.good.fit(cf, xs, capf, hf)),
    L.le([f, g, capf, capx], [L.F{L.p.C7(), L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], L.P{L.C{3n}, L.P{t1, t1}}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}, (R.good.le(cf, xs, capf, hf), (R.good.le(x, xs, capx, hx), {==}))))

def run.out(+dead: Bool, p: Nv.Spine, +sf: O.Mask(), +cf: Cd.Code, +af: Cd.Code, +sx: O.Mask(), +x: Cd.Code, -xs: N.Keys(), +capf: Nat, +capx: Nat, +q: S.Quans(xs), +hf: R.Good(cf, xs, capf), +ha: F.Code.only(af, xs), +hb: K.Yes(Nat.is_le(Nat.add(F.Code.funs(af), F.Code.funs(af)), 1n+capf)), +hx: R.Good(x, xs, capx)) ->
  R.Res(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), Nil{}, xs, 9n+Nat.add(capf, capx)):
  match p:
    case Nv.Spine.of{_, _, 0n}:
      run.any(dead, sf, cf, sx, x, xs, capf, capx, q, hf, hx)
    case Nv.Spine.none{}:
      run.any(dead, sf, cf, sx, x, xs, capf, capx, q, hf, hx)
    case Nv.Spine.of{+k, +ds, 1n+(+r)}:
      +t1: L.E = L.P{L.V{1n}, L.V{0n}}
      +s = Nv.Spine.args(ds, sf, af, sx, x)
      +g1 = F.Code.funs(af)
      +g2 = F.Code.funs(x)
      -t2 = K.Yes(Nat.is_le(F.Code.funs(s), 2n+Nat.add(g2, g1)))
      +hs = {\{Nil: O.fit.le(Cd.Code.push{Nv.Spine.first(), Nil{}, x}, xs, 1n+Nat.add(0n, g2), 2n+Nat.add(g2, g1), push0(Nv.Spine.first(), x, xs, 0n, g2, (Unit{}, {==}), R.good.fit(x, xs, capx, hx)), L.le([g1, g2], [], L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.P{L.C{2n}, t1}, {==})); \{Con: _ => _ => O.wait(sx, sf, Te.then.next(x), af, xs, 1n+Nat.add(0n, g2), g1, q, O.then(Nv.Spine.next(), x, xs, 0n, g2, (Unit{}, {==}), R.good.fit(x, xs, capx, hx)), (ha, K.le.refl(g1))); \{}}} : @ds2: O.Mask() -> O.Fit(Nv.Spine.args(ds2, sf, af, sx, x), xs, 2n+Nat.add(g2, g1))}(ds)
      R.call(Nv.Mask.or(sf, sx), Nv.Spine.run(ds, k, dead, s, x), s, Nv.Spine.of{k, Con{dead, ds}, r}, xs, 3n+Nat.add(g2, g1), 9n+Nat.add(capf, capx),
        {\{Nil: (+j = {Cd.Code.call{k, [Nv.Atom.flag(dead), Cd.Atom.loc{0n}]} : Cd.Code}; O.fit.le(Cd.Code.push{j, Nil{}, x}, xs, 1n+Nat.add(0n, g2), 3n+Nat.add(g2, g1), push0(j, x, xs, 0n, g2, (O.and.i(Nv.Atom.flag(dead), xs, Unit, O.flag(dead, xs, q), Unit{}), {==}), R.good.fit(x, xs, capx, hx)), L.le([g1, g2], [], L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.P{L.C{3n}, t1}, {==}))); \{Con: +e => +rest => push0(Nv.Spine.call(Con{dead, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), s, xs, 0n, 2n+Nat.add(g2, g1), O.spine.call(Con{dead, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}, xs, q, Unit{}, Unit{}), hs); \{}}} : @ds3: O.Mask() -> O.Fit(Nv.Spine.run(ds3, k, dead, s, x), xs, 3n+Nat.add(g2, g1))}(ds), L.le([g1, g2, capf, capx], [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], L.P{L.C{3n}, L.P{L.P{L.C{3n}, t1}, L.P{L.C{3n}, t1}}}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}, (hb, (R.good.le(x, xs, capx, hx), {==}))),
        K.p2.fst(F.Code.only(s, xs), t2, hs),
        R.double.le(F.Code.funs(s), 2n+Nat.add(g2, g1), 0n, 1n+Nat.add(9n, Nat.add(capf, capx)), K.p2.snd(F.Code.only(s, xs), t2, hs), L.le([g1, g2, capf, capx], [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], L.P{L.P{L.C{2n}, t1}, L.P{L.C{2n}, t1}}, L.P{L.C{1n}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}}, (hb, (R.good.le(x, xs, capx, hx), {==})))))

def pick(raw: Bool, -c: Cd.Code, -r: Cd.Code, -xs: N.Keys(), -cap: Nat, h: R.Good(c, xs, cap), g: R.Good(r, xs, cap)) -> R.Good(Nv.Code.pick(raw, c, r), xs, cap):
  match raw:
    case True{}:
      g
    case False{}:
      h

def arg.out(ds: O.Pends(), me: O.Me(), -s: O.Mask(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, +h: O.Fit(c, xs, m), +g: K.Yes(Nat.is_le(3n+Nat.add(m, m), cap))) -> R.Res(Nv.Call.arg.out(ds, me, s, c), ds, xs, cap):
  match ds me:
    case Nil{} None{}:
      R.run(s, Te.cut.e(c), xs, m, cap, h, g)
    case Nil{} Some{_}:
      R.value(s, c, ds, xs, cap, R.good(c, xs, m, cap, h, L.le([m, cap], [L.F{L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}], L.p.C7(), L.V{1n}, (g, {==}))))
    case Con{+d, +rest} _:
      R.value(s, c, ds, xs, cap, R.good(c, xs, m, 2n+cap, h, L.le([m, cap], [L.F{L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}], L.p.C7(), L.P{L.C{2n}, L.V{1n}}, (g, {==}))))

def ret(+a: Cd.Atom, -xs: N.Keys(), +h: F.Atom.only(a, xs)) -> R.Res(Nv.Out.value(Nil{}, Cd.Code.ret{a}), Nil{}, xs, 1n):
  Tuple{Tuple{h, {==}}, Tuple{Tuple{h, {==}}, Tuple{Unit{}, {==}}}}

def let.code(+b: Bk.Quan, +sf: O.Mask(), +cf: Cd.Code, +sv: O.Mask(), +cv: Cd.Code, -xs: N.Keys(), +capv: Nat, +capf: Nat, +q: S.Quans(xs), +hv: R.Good(cv, xs, capv), +hf: R.Good(cf, xs, capf)) ->
  R.Res(Nv.Out.run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Te.bind.loc(b, sf, cf), cv)), Nil{}, xs, 3n+Nat.add(capv, capf)):
  +v = F.Code.funs(cv)
  +f = F.Code.funs(cf)
  +s = Nv.Mask.tail(sf)
  +e = Te.bind.loc(b, sf, cf)
  R.run(Nv.Mask.or(s, sv), Nv.Code.wait(s, sv, e, cv), xs, 1n+Nat.add(f, v), 3n+Nat.add(capv, capf),
    O.wait(s, sv, e, cv, xs, f, v, q, O.lam.bind(None{}, b, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, xs, f, q, Unit{}, Unit{}, R.good.fit(cf, xs, capf, hf)), R.good.fit(cv, xs, capv, hv)),
    R.let.le(v, f, capv, capf, R.good.le(cv, xs, capv, hv), R.good.le(cf, xs, capf, hf)))

def let(b: Bk.Quan, v: Nv.Out, f: Nv.Out, -xs: N.Keys(), +capv: Nat, +capf: Nat, +q: S.Quans(xs), h: R.Res(v, Nil{}, xs, capv), g: R.Res(f, Nil{}, xs, capf)) -> R.Res(Nv.Let.out(b, v, f), Nil{}, xs, 3n+Nat.add(capv, capf)):
  match b v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, h2) = h
      (i, _) = h2
      (+j, _) = g
      By.bool(Nv.Mask.head(sf), has => R.Res(Nv.Let.dead(has, sf, cf, sv, rv), Nil{}, xs, 3n+Nat.add(capv, capf)), let.code(Bk.Quan.Q0{}, sf, cf, sv, rv, xs, capv, capf, q, i, j), (+f2 = F.Code.funs(cf); R.run(Nv.Mask.tail(sf), cf, xs, f2, 3n+Nat.add(capv, capf), R.good.fit(cf, xs, capf, j), L.le([f2, capv, capf], [L.F{L.p.C7(), L.V{2n}}], L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}, (R.good.le(cf, xs, capf, j), {==})))))
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (+j, _) = g
      let.code(b, sf, cf, sv, cv, xs, capv, capf, q, i, j)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (+j, _) = g
      let.code(b, sf, cf, sv, cv, xs, capv, capf, q, i, j)

def Opt.only(m: Maybe<&2, Cd.Val>, +xs: N.Keys()) -> Data:
  match m:
    case Some{v}:
      F.Val.only(v, xs)
    case None{}:
      Unit

def const(c: Cd.Code, -xs: N.Keys(), h: F.Code.only(c, xs)) -> Opt.only(Nv.Code.const(c), xs):
  match c:
    case Cd.Code.ret{Cd.Atom.lab{_}}:
      h
    case Cd.Code.lit{_}:
      h
    case Cd.Code.ret{Cd.Atom.rfl{}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.loc{_}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.opq{}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.nil{}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.glo{_}}:
      Unit{}
    case Cd.Code.ret{Cd.Atom.bad{}}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.push{_, _, _}:
      Unit{}
    case Cd.Code.tup{_, _, _, _}:
      Unit{}
    case Cd.Code.con{_, _, _}:
      Unit{}
    case Cd.Code.clo{_, _, _, _}:
      Unit{}
    case Cd.Code.exp{_, _, _}:
      Unit{}
    case Cd.Code.pap{_, _, _, _}:
      Unit{}
    case Cd.Code.open{_, _}:
      Unit{}
    case Cd.Code.split{_, _, _}:
      Unit{}
    case Cd.Code.unpair{_, _}:
      Unit{}
    case Cd.Code.data{_, _}:
      Unit{}
    case Cd.Code.mat{_, _, _, _}:
      Unit{}
    case Cd.Code.case{_, _, _, _, _}:
      Unit{}
    case Cd.Code.rfl{_, _}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.cut{_, _}:
      Unit{}
    case Cd.Code.more{_, _, _}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}

# a frame that makes a pair
def pair(+b: Bk.Quan, +sa: O.Mask(), +ca: Cd.Code, +sb: O.Mask(), +cb: Cd.Code, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), +ha: R.Good(ca, xs, capa), +hb: R.Good(cb, xs, capb)) ->
  R.Good(Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(b), cb), ca), xs, 3n+Nat.add(capa, capb)):
  +t1: L.E = L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}
  +fa = F.Code.funs(ca)
  +fb = F.Code.funs(cb)
  +t = Nv.Code.then(Cd.Code.pair_b(b), cb)
  R.good(Nv.Code.wait(sb, sa, t, ca), xs, 1n+Nat.add(1n+Nat.add(0n, fb), fa), 3n+Nat.add(capa, capb),
    O.wait(sb, sa, t, ca, xs, 1n+Nat.add(0n, fb), fa, q, O.then(Cd.Code.pair_b(b), cb, xs, 0n, fb, (Unit{}, {==}), R.good.fit(cb, xs, capb, hb)), R.good.fit(ca, xs, capa, ha)),
    L.le([fa, fb, capa, capb], [L.F{L.p.C7(), L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], L.P{L.C{1n}, L.P{t1, t1}}, L.p.C17(), (R.good.le(ca, xs, capa, ha), (R.good.le(cb, xs, capb, hb), {==}))))

# The induction
# -------------

# FACT
def term(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: O.Mask(), +me: O.Me(), +hd: Maybe<&2, Bool>, +ds: O.Pends(), -xs: N.Keys(), +q: S.Quans(xs), h: Term.only(t, xs)) -> R.Res(Nv.Term.out(sg, t, tn, me, hd, ds), ds, xs, Cap(t)):
  match t:
    case Bk.Term.Var{+i}:
      +g = List.get(&2, Bool, tn, i)
      R.leaf(ds, me, Nv.Var.out(i, g), xs, 1n, q, {\{Some: \{False: ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==}))); \{True: ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==}))); \{}}}; \{None: ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==}))); \{}}} : @t3: Maybe<&2, Bool> -> R.Res(Nv.Var.out(i, t3), Nil{}, xs, 1n)}(g))
    case Bk.Term.Ref{+k}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      R.leaf(ds, me, Nv.Ref.out(k, g), xs, 3n, q, {\{Some: \{Nv.Sig.fun: _ => ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==}))); \{Nv.Sig.run: R.run(Nil{}, Cd.Code.jump{k}, xs, 0n, 3n, (Unit{}, {==}), {==}); \{}}}; \{None: R.run(Nil{}, Cd.Code.stuck{}, xs, 0n, 3n, (Unit{}, {==}), {==}); \{}}} : @g4: Maybe<&2, Nv.Sig> -> R.Res(Nv.Ref.out(k, g4), Nil{}, xs, 3n)}(g))
    case Bk.Term.Ann{+x, _}:
      +o = Te.out.of2(sg, x, tn)
      R.leaf(ds, me, Nv.Ann.out(o), xs, 2n+Cap(x), q, {\{Nv.Out: s4 => +c4 => _ => _ => _ => \{Tuple: i05 => _ => (+i7 = i05; R.run(s4, c4, xs, F.Code.funs(c4), 2n+Cap(x), R.good.fit(c4, xs, Cap(x), i7), R.good.le(c4, xs, Cap(x), i7))); \{}}; \{}} : @o5: Nv.Out -> @h7: R.Res(o5, Nil{}, xs, Cap(x)) -> R.Res(Nv.Ann.out(o5), Nil{}, xs, 2n+Cap(x))}(o, term(sg, x, tn, None{}, None{}, Nil{}, xs, q, h)))
    case Bk.Term.Let{+b, +v, +f}:
      (i, j) = h
      +x1 = Te.out.of2(sg, v, tn)
      +x2 = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(b), tn}, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Let.out(b, x1, x2), xs, 3n+Nat.add(Cap(v), Cap(f)), q, let(b, x1, x2, xs, Cap(v), Cap(f), q, term(sg, v, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, f, Con{Cd.Quan.is_dead(b), tn}, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Min{+a, +b}:
      (i, j) = h
      +t1: L.E = L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}
      +x1 = Te.out.of2(sg, a, tn)
      +x2 = Te.out.of2(sg, b, tn)
      R.leaf(ds, me, Nv.Min.out(x1, x2), xs, 5n+Nat.add(Cap(a), Cap(b)), q, {\{Nv.Out: +sa2 => +ca2 => _ => _ => _ => \{Nv.Out: +sb2 => +cb2 => _ => _ => _ => \{Tuple: i07 => _ => \{Tuple: j03 => _ => (+i10 = i07; +j7 = j03; +a4 = F.Code.funs(ca2); +b4 = F.Code.funs(cb2); +e = {Te.min.loc() : Cd.Code}; R.run(Nv.Mask.or(sa2, sb2), Nv.Code.wait(sb2, sa2, Nv.Code.then(e, cb2), ca2), xs, 1n+Nat.add(1n+Nat.add(0n, b4), a4), 5n+Nat.add(Cap(a), Cap(b)), O.wait(sb2, sa2, Nv.Code.then(e, cb2), ca2, xs, 1n+Nat.add(0n, b4), a4, q, O.then(e, cb2, xs, 0n, b4, (Unit{}, {==}), R.good.fit(cb2, xs, Cap(b), j7)), R.good.fit(ca2, xs, Cap(a), i10)), L.le([a4, b4, Cap(a), Cap(b)], [L.F{L.p.C7(), L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], L.P{L.C{3n}, L.P{t1, t1}}, L.P{L.C{5n}, L.P{L.V{2n}, L.V{3n}}}, (R.good.le(ca2, xs, Cap(a), i10), (R.good.le(cb2, xs, Cap(b), j7), {==}))))); \{}}; \{}}; \{}}; \{}} : @x6: Nv.Out -> @y4: Nv.Out -> @h10: R.Res(x6, Nil{}, xs, Cap(a)) -> @g7: R.Res(y4, Nil{}, xs, Cap(b)) -> R.Res(Nv.Min.out(x6, y4), Nil{}, xs, 5n+Nat.add(Cap(a), Cap(b)))}(x1, x2, term(sg, a, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, b, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Lam{+b, +x}:
      +t5 = Nv.Pend.some(ds)
      +ds1 = t5
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(b), ds1), tn} : O.Mask()}
      {\{Nv.Out: +s => +c => _ => _ => _ => \{Tuple: i0 => _ => (+i2 = i0; +dr = Nv.Lam.rest(t5); +f2 = F.Code.funs(c); R.fun(ds, me, Cd.Quan.is_dead(b), Nv.Mask.tail(s), Nv.Lam.code(me, b, t5, s, c), xs, f2, 4n+Cap(x), q, O.lam.code(me, b, t5, s, c, xs, f2, q, R.good.fit(c, xs, Nat.add(R.Wait(dr), Cap(x)), i2)), R.two.more(R.Wait(dr), f2, Cap(x), R.good.le(c, xs, Nat.add(R.Wait(dr), Cap(x)), i2), R.wait.most(dr)))); \{}}; \{}} : @o2: Nv.Out -> @h3: R.Res(o2, Nv.Lam.rest(t5), xs, Cap(x)) -> R.Res(Nv.Lam.out(me, ds, b, o2), ds, xs, 4n+Cap(x))}(Nv.Term.out(sg, x, tn1, me, None{}, Nv.Lam.rest(ds1)), term(sg, x, tn1, me, None{}, Nv.Lam.rest(ds1), xs, q, h))
    case Bk.Term.App{+b, +f, +x}:
      (i, j) = h
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(b)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      {\{Nv.Call.arg: +v2 => +t2 => \{Nv.Out: +s3 => +c3 => _ => _ => _ => \{Nv.Out: _ => _ => _ => _ => _ => \{Tuple: i04 => _ => g3 => (+i6 = i04; +m = F.Code.funs(c3); arg.out(ds, me, Nv.Call.arg.needs(v2, s3), Nv.Call.arg.code(me, v2, dead, s3, t2, ds, c3), xs, m, 9n+Nat.add(Cap(f), Cap(x)), O.arg.code(me, v2, dead, s3, t2, ds, c3, xs, m, q, R.good.fit(c3, xs, 2n+Cap(f), i6)), L.le([m, Cap(f), Cap(x)], [L.F{L.p.C7(), L.P{L.C{2n}, L.V{1n}}}], L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{9n}, L.P{L.V{1n}, L.V{2n}}}, (R.good.le(c3, xs, 2n+Cap(f), i6), {==})))); \{}}; \{}}; \{}}; \{Nv.Call.run: \{Nv.Out: +sf => +cf => _ => +af => +p => \{Nv.Out: +sx => +cx => +rx => _ => _ => \{Tuple: i6 => \{Tuple: _ => \{Tuple: i42 => i5 => \{Tuple: j4 => \{Tuple: j3 => _ => R.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), xs, 9n+Nat.add(Cap(f), Cap(x)), q, run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), xs, Cap(f), Cap(x), q, i6, i42, i5, pick(dead, cx, rx, xs, Cap(x), j4, j3))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @o4: Nv.Call -> @f4: Nv.Out -> @x3: Nv.Out -> @h6: R.Res(f4, Nv.Call.args(o4, ds), xs, Cap(f)) -> @g3: R.Res(x3, Nil{}, xs, Cap(x)) -> R.Res(Nv.App.out(me, o4, dead, ds, f4, x3), ds, xs, 9n+Nat.add(Cap(f), Cap(x)))}(o, Te.out.in_tree(sg, f, tn, o, me, tk, ds), Te.out.of2(sg, x, tn), term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds), xs, q, i), term(sg, x, tn, None{}, None{}, Nil{}, xs, q, j))
    case Bk.Term.Tup{+b, +x, +y}:
      (i, j) = h
      +x1 = Te.out.of2(sg, x, tn)
      +x2 = Te.out.of2(sg, y, tn)
      R.leaf(ds, me, Nv.Tup.out(b, x1, x2), xs, 3n+Nat.add(Cap(x), Cap(y)), q, {\{Nv.Out: +sa => +ca => +ra => _ => _ => \{Nv.Out: +sb => +cb => +rb => _ => _ => \{Tuple: i8 => \{Tuple: i32 => _ => \{Tuple: j5 => \{Tuple: j32 => _ => (+ha = i32; +hb = j32; By.maybe(Cd.Val, Nv.Tup.const(b, Nv.Code.const(ra), Nv.Code.const(rb)), v3 => @hv: Opt.only(v3, xs) -> R.Res(Nv.Tup.out.of(v3, b, sa, ca, ra, sb, cb, rb), Nil{}, xs, 3n+Nat.add(Cap(x), Cap(y))), hv => (+d = Cd.Quan.is_dead(b); (pair(b, sa, Nv.Code.pick(d, ca, ra), sb, cb, xs, Cap(x), Cap(y), q, pick(d, ca, ra, xs, Cap(x), i8, ha), j5), (pair(b, sa, ra, sb, rb, xs, Cap(x), Cap(y), q, ha, hb), (Unit{}, K.le.of_zero(4n+Nat.add(Cap(x), Cap(y))))))), x22 => hv => R.value(Nil{}, Cd.Code.lit{x22}, Nil{}, xs, 3n+Nat.add(Cap(x), Cap(y)), (hv, K.le.of_zero(2n+Nat.add(Cap(x), Cap(y))))))({\{Bk.Quan.Q0: \{None: v22 => hu2 => hv2 => Unit{}; \{Some: _ => \{None: hu2 => hv2 => Unit{}; \{Some: _ => hu2 => hv2 => Unit{}; \{}}}; \{}}}; \{Bk.Quan.Q1: \{None: v22 => hu2 => hv2 => Unit{}; \{Some: _ => \{None: hu2 => hv2 => Unit{}; \{Some: _ => hu2 => hv2 => Tuple{hu2, hv2}; \{}}}; \{}}}; \{Bk.Quan.Q2: \{None: v22 => hu2 => hv2 => Unit{}; \{Some: _ => \{None: hu2 => hv2 => Unit{}; \{Some: _ => hu2 => hv2 => Tuple{hu2, hv2}; \{}}}; \{}}}; \{}}}} : @b22: Bk.Quan -> @u2: Maybe<&2, Cd.Val> -> @v22: Maybe<&2, Cd.Val> -> @hu2: Opt.only(u2, xs) -> @hv2: Opt.only(v22, xs) -> Opt.only(Nv.Tup.const(b22, u2, v22), xs)}(b, Nv.Code.const(ra), Nv.Code.const(rb), const(ra, xs, K.p2.fst(F.Code.only(ra, xs), K.Yes(Nat.is_le(1n+Nat.add(F.Code.funs(ra), F.Code.funs(ra)), Cap(x))), ha)), const(rb, xs, K.p2.fst(F.Code.only(rb, xs), K.Yes(Nat.is_le(1n+Nat.add(F.Code.funs(rb), F.Code.funs(rb)), Cap(y))), hb))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @x4: Nv.Out -> @y2: Nv.Out -> @h8: R.Res(x4, Nil{}, xs, Cap(x)) -> @g5: R.Res(y2, Nil{}, xs, Cap(y)) -> R.Res(Nv.Tup.out(b, x4, y2), Nil{}, xs, 3n+Nat.add(Cap(x), Cap(y)))}(x1, x2, term(sg, x, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, y, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Prj{+x}:
      +t6 = Nv.Pend.some(ds)
      +ds1 = t6
      {\{Nv.Out: s2 => +c2 => _ => _ => _ => \{Tuple: i02 => _ => (+i3 = i02; +dr2 = Nv.Prj.rest(t6); +f3 = F.Code.funs(c2); R.fun(ds, me, False{}, s2, Nv.Prj.code(t6, c2), xs, f3, 4n+Cap(x), q, O.prj.code(t6, c2, xs, f3, q, R.good.fit(c2, xs, Nat.add(R.Wait(dr2), Cap(x)), i3)), R.two.more(R.Wait(dr2), f3, Cap(x), R.good.le(c2, xs, Nat.add(R.Wait(dr2), Cap(x)), i3), R.wait.most(dr2)))); \{}}; \{}} : @o3: Nv.Out -> @h4: R.Res(o3, Nv.Prj.rest(t6), xs, Cap(x)) -> R.Res(Nv.Prj.out(me, ds, o3), ds, xs, 4n+Cap(x))}(Nv.Term.out(sg, x, tn, me, None{}, Nv.Prj.rest(ds1)), term(sg, x, tn, me, None{}, Nv.Prj.rest(ds1), xs, q, h))
    case Bk.Term.Mat{+k, +x, +y}:
      (hk, h2) = h
      (i, j) = h2
      +t7 = Nv.Pend.some(ds)
      +ds1 = t7
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(x))
      {\{Nv.Out: +sh => +ch => _ => _ => _ => \{Nv.Out: +sm => +cm => _ => _ => _ => \{Tuple: k1 => k2 => \{Tuple: i03 => _ => \{Tuple: j0 => _ => (+i4 = i03; +j2 = j0; +dh = Nv.Mat.hit(o, t7); +dm = Nv.Mat.miss(o, t7); +f1 = F.Code.funs(ch); +f22 = F.Code.funs(cm); R.fun(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, t7, sh, ch, sm, cm), xs, Nat.add(f1, f22), 5n+Nat.add(Cap(x), Cap(y)), q, O.mat.code(me, o, k, t7, sh, ch, sm, cm, xs, f1, f22, q, k1, k2, R.good.fit(ch, xs, Nat.add(R.Wait(dh), Cap(x)), i4), R.good.fit(cm, xs, Nat.add(R.Wait(dm), Cap(y)), j2)), L.le([R.Wait(dh), R.Wait(dm), f1, f22, Cap(x), Cap(y)], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{2n}}}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.P{L.V{3n}, L.V{3n}}}, L.P{L.V{1n}, L.V{5n}}}, L.F{L.V{0n}, L.C{2n}}, L.F{L.V{1n}, L.C{2n}}], L.P{L.C{3n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{5n}, L.P{L.V{4n}, L.V{5n}}}, (R.good.le(ch, xs, Nat.add(R.Wait(dh), Cap(x)), i4), (R.good.le(cm, xs, Nat.add(R.Wait(dm), Cap(y)), j2), (R.wait.most(dh), (R.wait.most(dm), {==}))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @a2: Nv.Out -> @b2: Nv.Out -> @hk2: Label(k, xs) -> @h5: R.Res(a2, Nv.Mat.hit(o, t7), xs, Cap(x)) -> @g2: R.Res(b2, Nv.Mat.miss(o, t7), xs, Cap(y)) -> R.Res(Nv.Mat.out(me, ds, o, k, a2, b2), ds, xs, 5n+Nat.add(Cap(x), Cap(y)))}(Nv.Term.out(sg, x, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, y, tn, me, None{}, Nv.Mat.miss(o, ds1)), hk, term(sg, x, tn, me, None{}, Nv.Mat.hit(o, ds1), xs, q, i), term(sg, y, tn, me, None{}, Nv.Mat.miss(o, ds1), xs, q, j))
    case Bk.Term.Efq{}:
      R.fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, xs, 0n, 3n, q, (Unit{}, {==}), {==})
    case Bk.Term.Lab{+k}:
      R.leaf(ds, me, Te.value.lab(k), xs, 1n, q, ret(Cd.Atom.lab{k}, xs, h))
    case Bk.Term.Rfl{}:
      R.leaf(ds, me, Te.value.rfl(), xs, 1n, q, ret(Cd.Atom.rfl{}, xs, Unit{}))
    case Bk.Term.Rwt{+x, _, +y}:
      (i, j) = h
      +x1 = Te.out.of2(sg, x, tn)
      +x2 = Te.out.of2(sg, y, tn)
      R.leaf(ds, me, Nv.Rwt.out(x1, x2), xs, 3n+Nat.add(Cap(x), Cap(y)), q, {\{Nv.Out: +se => +ce => _ => _ => _ => \{Nv.Out: +sf2 => +cf2 => _ => _ => _ => \{Tuple: i06 => _ => \{Tuple: j02 => _ => (+i9 = i06; +j6 = j02; +a3 = F.Code.funs(ce); +b3 = F.Code.funs(cf2); +t4 = {Te.rfl.loc(cf2) : Cd.Code}; R.run(Nv.Mask.or(se, sf2), Nv.Code.wait(sf2, se, t4, ce), xs, 1n+Nat.add(b3, a3), 3n+Nat.add(Cap(x), Cap(y)), O.wait(sf2, se, t4, ce, xs, b3, a3, q, R.good.fit(cf2, xs, Cap(y), j6), R.good.fit(ce, xs, Cap(x), i9)), R.let.le(a3, b3, Cap(x), Cap(y), R.good.le(ce, xs, Cap(x), i9), R.good.le(cf2, xs, Cap(y), j6)))); \{}}; \{}}; \{}}; \{}} : @x5: Nv.Out -> @y3: Nv.Out -> @h9: R.Res(x5, Nil{}, xs, Cap(x)) -> @g6: R.Res(y3, Nil{}, xs, Cap(y)) -> R.Res(Nv.Rwt.out(x5, y3), Nil{}, xs, 3n+Nat.add(Cap(x), Cap(y)))}(x1, x2, term(sg, x, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, y, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Typ{_}:
      R.leaf(ds, me, Te.value.ret(), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.All{_, _, _}:
      R.leaf(ds, me, Te.value.ret(), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Sig{_, _, _}:
      R.leaf(ds, me, Te.value.ret(), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Enu{_}:
      R.leaf(ds, me, Te.value.ret(), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Eql{_, _, _}:
      R.leaf(ds, me, Te.value.ret(), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
