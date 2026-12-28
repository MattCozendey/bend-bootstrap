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
import ../../Runtime/proofs/gc_lin.bend as L
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ./few_flat.bend as F
import ./few_ops.bend as O
import ./few_naive.bend as R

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

# Case trees
# ----------

def lam(+me: O.Me(), +ds: O.Pends(), +b: Bk.Quan, o: Nv.Out, -xs: N.Keys(), +cap: Nat, +q: S.Quans(xs), h: R.Res(o, Nv.Lam.rest(Nv.Pend.some(ds)), xs, cap)) -> R.Res(Nv.Lam.out(me, ds, b, o), ds, xs, 4n+cap):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, _) = h
      +i = i0
      +dr = Nv.Lam.rest(Nv.Pend.some(ds))
      +f = F.Code.funs(c)
      R.fun(ds, me, Cd.Quan.is_dead(b), Nv.Mask.tail(s), Nv.Lam.code(me, b, Nv.Pend.some(ds), s, c), xs, f, 4n+cap, q, O.lam.code(me, b, Nv.Pend.some(ds), s, c, xs, f, q, R.good.fit(c, xs, Nat.add(R.Wait(dr), cap), i)),
        R.two.more(R.Wait(dr), f, cap, R.good.le(c, xs, Nat.add(R.Wait(dr), cap), i), R.wait.most(dr)))

def prj(+me: O.Me(), +ds: O.Pends(), o: Nv.Out, -xs: N.Keys(), +cap: Nat, +q: S.Quans(xs), h: R.Res(o, Nv.Prj.rest(Nv.Pend.some(ds)), xs, cap)) -> R.Res(Nv.Prj.out(me, ds, o), ds, xs, 4n+cap):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, _) = h
      +i = i0
      +dr = Nv.Prj.rest(Nv.Pend.some(ds))
      +f = F.Code.funs(c)
      R.fun(ds, me, False{}, s, Nv.Prj.code(Nv.Pend.some(ds), c), xs, f, 4n+cap, q, O.prj.code(Nv.Pend.some(ds), c, xs, f, q, R.good.fit(c, xs, Nat.add(R.Wait(dr), cap), i)),
        R.two.more(R.Wait(dr), f, cap, R.good.le(c, xs, Nat.add(R.Wait(dr), cap), i), R.wait.most(dr)))

def mat(+me: O.Me(), +ds: O.Pends(), +o: Nv.Mode, +k: N.Key(), a: Nv.Out, b: Nv.Out, -xs: N.Keys(), +ca: Nat, +cb: Nat, +q: S.Quans(xs), hk: Label(k, xs), h: R.Res(a, Nv.Mat.hit(o, Nv.Pend.some(ds)), xs, ca), g: R.Res(b, Nv.Mat.miss(o, Nv.Pend.some(ds)), xs, cb)) ->
  R.Res(Nv.Mat.out(me, ds, o, k, a, b), ds, xs, 5n+Nat.add(ca, cb)):
  match a b:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (k1, k2) = hk
      (i0, _) = h
      (j0, _) = g
      +i = i0
      +j = j0
      +dh = Nv.Mat.hit(o, Nv.Pend.some(ds))
      +dm = Nv.Mat.miss(o, Nv.Pend.some(ds))
      +f1 = F.Code.funs(ch)
      +f2 = F.Code.funs(cm)
      R.fun(ds, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), xs, Nat.add(f1, f2), 5n+Nat.add(ca, cb), q,
        O.mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm, xs, f1, f2, q, k1, k2, R.good.fit(ch, xs, Nat.add(R.Wait(dh), ca), i), R.good.fit(cm, xs, Nat.add(R.Wait(dm), cb), j)),
        R.mat.le(R.Wait(dh), R.Wait(dm), f1, f2, ca, cb, R.good.le(ch, xs, Nat.add(R.Wait(dh), ca), i), R.good.le(cm, xs, Nat.add(R.Wait(dm), cb), j), R.wait.most(dh), R.wait.most(dm)))

# Applications
# ------------

def push0(+f: Cd.Code, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hf: O.Fit(f, xs, m1), hc: O.Fit(c, xs, m2)) -> O.Fit(Cd.Code.push{f, Nil{}, c}, xs, 1n+Nat.add(m1, m2)):
  (f1, f2) = hf
  (c1, c2) = hc
  ((f1, c1), L.le.both(F.Code.funs(f), m1, F.Code.funs(c), m2, f2, c2))

def spine.args(ds: O.Mask(), +sf: O.Mask(), +a: Cd.Code, +sx: O.Mask(), +x: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, +q: S.Quans(xs), ha: O.Fit(a, xs, m1), hx: O.Fit(x, xs, m2)) -> O.Fit(Nv.Spine.args(ds, sf, a, sx, x), xs, 2n+Nat.add(m2, m1)):
  match ds:
    case Nil{}:
      O.fit.le(Cd.Code.push{Nv.Spine.first(), Nil{}, x}, xs, 1n+Nat.add(0n, m2), 2n+Nat.add(m2, m1), push0(Nv.Spine.first(), x, xs, 0n, m2, (Unit{}, {==}), hx), L.lin([m1, m2], L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}))
    case Con{_, _}:
      O.wait(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, xs, 1n+Nat.add(0n, m2), m1, q, O.then(Nv.Spine.next(), x, xs, 0n, m2, (Unit{}, {==}), hx), ha)

def spine.run(ds: O.Mask(), +k: N.Key(), +d: Bool, +a: Cd.Code, +x: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, +q: S.Quans(xs), ha: O.Fit(a, xs, 2n+Nat.add(m2, m1)), hx: O.Fit(x, xs, m2)) -> O.Fit(Nv.Spine.run(ds, k, d, a, x), xs, 3n+Nat.add(m2, m1)):
  match ds:
    case Nil{}:
      +j = {Cd.Code.call{k, [Nv.Atom.flag(d), Cd.Atom.loc{0n}]} : Cd.Code}
      O.fit.le(Cd.Code.push{j, Nil{}, x}, xs, 1n+Nat.add(0n, m2), 3n+Nat.add(m2, m1), push0(j, x, xs, 0n, m2, (O.and.i(Nv.Atom.flag(d), xs, Unit, O.flag(d, xs, q), Unit{}), {==}), hx), L.lin([m1, m2], L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}))
    case Con{+e, +rest}:
      push0(Nv.Spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}), a, xs, 0n, 2n+Nat.add(m2, m1), O.spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}, xs, q, Unit{}, Unit{}), ha)

def run.any(+dead: Bool, +sf: O.Mask(), +cf: Cd.Code, +sx: O.Mask(), +x: Cd.Code, -xs: N.Keys(), +capf: Nat, +capx: Nat, +q: S.Quans(xs), +hf: R.Good(cf, xs, capf), +hx: R.Good(x, xs, capx)) ->
  R.Res(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf)), Nil{}, xs, 9n+Nat.add(capf, capx)):
  +f = F.Code.funs(cf)
  +g = F.Code.funs(x)
  +j = {Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
  R.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(j, x), cf), xs, 1n+Nat.add(1n+Nat.add(0n, g), f), 9n+Nat.add(capf, capx),
    O.wait(sx, sf, Nv.Code.then(j, x), cf, xs, 1n+Nat.add(0n, g), f, q, O.then(j, x, xs, 0n, g, (Unit{}, {==}), R.good.fit(x, xs, capx, hx)), R.good.fit(cf, xs, capf, hf)),
    R.app.le(f, g, capf, capx, R.good.le(cf, xs, capf, hf), R.good.le(x, xs, capx, hx)))

def run.out(+dead: Bool, p: Nv.Spine, +sf: O.Mask(), +cf: Cd.Code, +af: Cd.Code, +sx: O.Mask(), +x: Cd.Code, -xs: N.Keys(), +capf: Nat, +capx: Nat, +q: S.Quans(xs), +hf: R.Good(cf, xs, capf), +ha: F.Code.only(af, xs), +hb: {Nat.is_le(Nat.add(F.Code.funs(af), F.Code.funs(af)), 1n+capf) == True{} : Bool}, +hx: R.Good(x, xs, capx)) ->
  R.Res(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), Nil{}, xs, 9n+Nat.add(capf, capx)):
  match p:
    case Nv.Spine.of{_, _, 0n}:
      run.any(dead, sf, cf, sx, x, xs, capf, capx, q, hf, hx)
    case Nv.Spine.none{}:
      run.any(dead, sf, cf, sx, x, xs, capf, capx, q, hf, hx)
    case Nv.Spine.of{+k, +ds, 1n+(+r)}:
      +s = Nv.Spine.args(ds, sf, af, sx, x)
      +g1 = F.Code.funs(af)
      +g2 = F.Code.funs(x)
      +hs = spine.args(ds, sf, af, sx, x, xs, g1, g2, q, (ha, K.le.refl(g1)), R.good.fit(x, xs, capx, hx))
      R.call(Nv.Mask.or(sf, sx), Nv.Spine.run(ds, k, dead, s, x), s, Nv.Spine.of{k, Con{dead, ds}, r}, xs, 3n+Nat.add(g2, g1), 9n+Nat.add(capf, capx),
        spine.run(ds, k, dead, s, x, xs, g1, g2, q, hs, R.good.fit(x, xs, capx, hx)), R.spine.le(g1, g2, capf, capx, hb, R.good.le(x, xs, capx, hx)),
        K.p2.fst(F.Code.only(s, xs), {Nat.is_le(F.Code.funs(s), 2n+Nat.add(g2, g1)) == True{} : Bool}, hs),
        R.double.le(F.Code.funs(s), 2n+Nat.add(g2, g1), 0n, 1n+Nat.add(9n, Nat.add(capf, capx)), K.p2.snd(F.Code.only(s, xs), {Nat.is_le(F.Code.funs(s), 2n+Nat.add(g2, g1)) == True{} : Bool}, hs), R.list.le(g1, g2, capf, capx, hb, R.good.le(x, xs, capx, hx))))

def one.of(+m: Nat, +cap: Nat, g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(m, m), cap) == True{} : Bool}:
  L.lin([m, cap], L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}], (g, Unit{}), {==})

def two.of(+m: Nat, +cap: Nat, g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(m, m), 2n+cap) == True{} : Bool}:
  L.lin([m, cap], L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}], (g, Unit{}), {==})

def pick(raw: Bool, -c: Cd.Code, -r: Cd.Code, -xs: N.Keys(), -cap: Nat, h: R.Good(c, xs, cap), g: R.Good(r, xs, cap)) -> R.Good(Nv.Code.pick(raw, c, r), xs, cap):
  match raw:
    case True{}:
      g
    case False{}:
      h

def arg.out(ds: O.Pends(), me: O.Me(), -s: O.Mask(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, +h: O.Fit(c, xs, m), +g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> R.Res(Nv.Call.arg.out(ds, me, s, c), ds, xs, cap):
  match ds me:
    case Nil{} None{}:
      R.run(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, xs, m, cap, h, g)
    case Nil{} Some{_}:
      R.value(s, c, Nil{}, xs, cap, R.good(c, xs, m, cap, h, one.of(m, cap, g)))
    case Con{+d, +rest} _:
      R.value(s, c, Con{d, rest}, xs, cap, R.good(c, xs, m, 2n+cap, h, two.of(m, cap, g)))

def app(+me: O.Me(), o: Nv.Call, +dead: Bool, +ds: O.Pends(), f: Nv.Out, x: Nv.Out, -xs: N.Keys(), +capf: Nat, +capx: Nat, +q: S.Quans(xs), h: R.Res(f, Nv.Call.args(o, ds), xs, capf), g: R.Res(x, Nil{}, xs, capx)) ->
  R.Res(Nv.App.out(me, o, dead, ds, f, x), ds, xs, 9n+Nat.add(capf, capx)):
  match o f x:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} Nv.Out{_, _, _, _, _}:
      (i0, _) = h
      +i = i0
      +m = F.Code.funs(c)
      arg.out(ds, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ds, c), xs, m, 9n+Nat.add(capf, capx), O.arg.code(me, v, dead, s, t, ds, c, xs, m, q, R.good.fit(c, xs, 2n+capf, i)),
        L.lin([m, capf, capx], L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{9n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{2n}, L.V{1n}}}], (R.good.le(c, xs, 2n+capf, i), Unit{}), {==}))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      (i, i2) = h
      (_, i3) = i2
      (i4, i5) = i3
      (j, j2) = g
      (j3, _) = j2
      R.leaf(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), xs, 9n+Nat.add(capf, capx), q,
        run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), xs, capf, capx, q, i, i4, i5, pick(dead, cx, rx, xs, capx, j, j3)))

# Other terms
# -----------

def var(-i: Nat, t: Maybe<&2, Bool>, -xs: N.Keys()) -> R.Res(Nv.Var.out(i, t), Nil{}, xs, 1n):
  match t:
    case Some{False{}}:
      ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==})))
    case Some{True{}}:
      ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==})))
    case None{}:
      ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==})))

def ref(+k: N.Key(), g: Maybe<&2, Nv.Sig>, -xs: N.Keys()) -> R.Res(Nv.Ref.out(k, g), Nil{}, xs, 3n):
  match g:
    case Some{Nv.Sig.fun{_}}:
      ((Unit{}, {==}), ((Unit{}, {==}), (Unit{}, {==})))
    case Some{Nv.Sig.run{}}:
      R.run(Nil{}, Cd.Code.jump{k}, xs, 0n, 3n, (Unit{}, {==}), {==})
    case None{}:
      R.run(Nil{}, Cd.Code.stuck{}, xs, 0n, 3n, (Unit{}, {==}), {==})

def ret(+a: Cd.Atom, -xs: N.Keys(), +h: F.Atom.only(a, xs)) -> R.Res(Nv.Out.value(Nil{}, Cd.Code.ret{a}), Nil{}, xs, 1n):
  Tuple{Tuple{h, {==}}, Tuple{Tuple{h, {==}}, Tuple{Unit{}, {==}}}}

def ann(o: Nv.Out, -xs: N.Keys(), +cap: Nat, h: R.Res(o, Nil{}, xs, cap)) -> R.Res(Nv.Ann.out(o), Nil{}, xs, 2n+cap):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, _) = h
      +i = i0
      R.run(s, c, xs, F.Code.funs(c), 2n+cap, R.good.fit(c, xs, cap, i), R.good.le(c, xs, cap, i))

def let.code(+b: Bk.Quan, +sf: O.Mask(), +cf: Cd.Code, +sv: O.Mask(), +cv: Cd.Code, -xs: N.Keys(), +capv: Nat, +capf: Nat, +q: S.Quans(xs), +hv: R.Good(cv, xs, capv), +hf: R.Good(cf, xs, capf)) ->
  R.Res(Nv.Out.run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, b, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv)), Nil{}, xs, 3n+Nat.add(capv, capf)):
  +v = F.Code.funs(cv)
  +f = F.Code.funs(cf)
  +s = Nv.Mask.tail(sf)
  +e = Nv.Lam.bind(None{}, b, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
  R.run(Nv.Mask.or(s, sv), Nv.Code.wait(s, sv, e, cv), xs, 1n+Nat.add(f, v), 3n+Nat.add(capv, capf),
    O.wait(s, sv, e, cv, xs, f, v, q, O.lam.bind(None{}, b, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, xs, f, q, Unit{}, Unit{}, R.good.fit(cf, xs, capf, hf)), R.good.fit(cv, xs, capv, hv)),
    R.let.le(v, f, capv, capf, R.good.le(cv, xs, capv, hv), R.good.le(cf, xs, capf, hf)))

def let.dead(has: Bool, +sf: O.Mask(), +cf: Cd.Code, +sv: O.Mask(), +rv: Cd.Code, -xs: N.Keys(), +capv: Nat, +capf: Nat, +q: S.Quans(xs), +hv: R.Good(rv, xs, capv), +hf: R.Good(cf, xs, capf)) -> R.Res(Nv.Let.dead(has, sf, cf, sv, rv), Nil{}, xs, 3n+Nat.add(capv, capf)):
  match has:
    case True{}:
      let.code(Bk.Quan.Q0{}, sf, cf, sv, rv, xs, capv, capf, q, hv, hf)
    case False{}:
      +f = F.Code.funs(cf)
      R.run(Nv.Mask.tail(sf), cf, xs, f, 3n+Nat.add(capv, capf), R.good.fit(cf, xs, capf, hf), L.lin([f, capv, capf], L.P{L.C{3n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{2n}}], (R.good.le(cf, xs, capf, hf), Unit{}), {==}))

def let(b: Bk.Quan, v: Nv.Out, f: Nv.Out, -xs: N.Keys(), +capv: Nat, +capf: Nat, +q: S.Quans(xs), h: R.Res(v, Nil{}, xs, capv), g: R.Res(f, Nil{}, xs, capf)) -> R.Res(Nv.Let.out(b, v, f), Nil{}, xs, 3n+Nat.add(capv, capf)):
  match b v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, h2) = h
      (i, _) = h2
      (j, _) = g
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, xs, capv, capf, q, i, j)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (j, _) = g
      let.code(Bk.Quan.Q1{}, sf, cf, sv, cv, xs, capv, capf, q, i, j)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, _) = h
      (j, _) = g
      let.code(Bk.Quan.Q2{}, sf, cf, sv, cv, xs, capv, capf, q, i, j)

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

def tup.const(b: Bk.Quan, u: Maybe<&2, Cd.Val>, v: Maybe<&2, Cd.Val>, -xs: N.Keys(), hu: Opt.only(u, xs), hv: Opt.only(v, xs)) -> Opt.only(Nv.Tup.const(b, u, v), xs):
  match b:
    case Bk.Quan.Q0{}:
      match u:
        case None{}:
          Unit{}
        case Some{value}:
          match v:
            case None{}:
              Unit{}
            case Some{value1}:
              Unit{}
    case Bk.Quan.Q1{}:
      match u:
        case None{}:
          Unit{}
        case Some{value}:
          match v:
            case None{}:
              Unit{}
            case Some{value1}:
              Tuple{hu, hv}
    case Bk.Quan.Q2{}:
      match u:
        case None{}:
          Unit{}
        case Some{value}:
          match v:
            case None{}:
              Unit{}
            case Some{value1}:
              Tuple{hu, hv}

# a frame that makes a pair
def pair(+b: Bk.Quan, +sa: O.Mask(), +ca: Cd.Code, +sb: O.Mask(), +cb: Cd.Code, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), +ha: R.Good(ca, xs, capa), +hb: R.Good(cb, xs, capb)) ->
  R.Good(Nv.Code.wait(sb, sa, Nv.Code.then(Cd.Code.pair_b(b), cb), ca), xs, 3n+Nat.add(capa, capb)):
  +fa = F.Code.funs(ca)
  +fb = F.Code.funs(cb)
  +t = Nv.Code.then(Cd.Code.pair_b(b), cb)
  R.good(Nv.Code.wait(sb, sa, t, ca), xs, 1n+Nat.add(1n+Nat.add(0n, fb), fa), 3n+Nat.add(capa, capb),
    O.wait(sb, sa, t, ca, xs, 1n+Nat.add(0n, fb), fa, q, O.then(Cd.Code.pair_b(b), cb, xs, 0n, fb, (Unit{}, {==}), R.good.fit(cb, xs, capb, hb)), R.good.fit(ca, xs, capa, ha)),
    R.tup.le(fa, fb, capa, capb, R.good.le(ca, xs, capa, ha), R.good.le(cb, xs, capb, hb)))

def tup.of(v: Maybe<&2, Cd.Val>, +b: Bk.Quan, +sa: O.Mask(), +ca: Cd.Code, +ra: Cd.Code, +sb: O.Mask(), +cb: Cd.Code, +rb: Cd.Code, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), hv: Opt.only(v, xs), ha: R.Good(ca, xs, capa), +hra: R.Good(ra, xs, capa), hb: R.Good(cb, xs, capb), hrb: R.Good(rb, xs, capb)) ->
  R.Res(Nv.Tup.out.of(v, b, sa, ca, ra, sb, cb, rb), Nil{}, xs, 3n+Nat.add(capa, capb)):
  match v:
    case Some{+x}:
      R.value(Nil{}, Cd.Code.lit{x}, Nil{}, xs, 3n+Nat.add(capa, capb), (hv, K.le.of_zero(2n+Nat.add(capa, capb))))
    case None{}:
      +d = Cd.Quan.is_dead(b)
      (pair(b, sa, Nv.Code.pick(d, ca, ra), sb, cb, xs, capa, capb, q, pick(d, ca, ra, xs, capa, ha, hra), hb), (pair(b, sa, ra, sb, rb, xs, capa, capb, q, hra, hrb), (Unit{}, K.le.of_zero(4n+Nat.add(capa, capb)))))

def tup(+b: Bk.Quan, x: Nv.Out, y: Nv.Out, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), h: R.Res(x, Nil{}, xs, capa), g: R.Res(y, Nil{}, xs, capb)) -> R.Res(Nv.Tup.out(b, x, y), Nil{}, xs, 3n+Nat.add(capa, capb)):
  match x y:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (i, i2) = h
      (i3, _) = i2
      (j, j2) = g
      (j3, _) = j2
      +ha = i3
      +hb = j3
      tup.of(Nv.Tup.const(b, Nv.Code.const(ra), Nv.Code.const(rb)), b, sa, ca, ra, sb, cb, rb, xs, capa, capb, q,
        tup.const(b, Nv.Code.const(ra), Nv.Code.const(rb), xs, const(ra, xs, K.p2.fst(F.Code.only(ra, xs), {Nat.is_le(1n+Nat.add(F.Code.funs(ra), F.Code.funs(ra)), capa) == True{} : Bool}, ha)), const(rb, xs, K.p2.fst(F.Code.only(rb, xs), {Nat.is_le(1n+Nat.add(F.Code.funs(rb), F.Code.funs(rb)), capb) == True{} : Bool}, hb))),
        i, ha, j, hb)

def rwt(x: Nv.Out, y: Nv.Out, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), h: R.Res(x, Nil{}, xs, capa), g: R.Res(y, Nil{}, xs, capb)) -> R.Res(Nv.Rwt.out(x, y), Nil{}, xs, 3n+Nat.add(capa, capb)):
  match x y:
    case Nv.Out{+se, +ce, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i0, _) = h
      (j0, _) = g
      +i = i0
      +j = j0
      +a = F.Code.funs(ce)
      +b = F.Code.funs(cf)
      +t = {Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cf}} : Cd.Code}
      R.run(Nv.Mask.or(se, sf), Nv.Code.wait(sf, se, t, ce), xs, 1n+Nat.add(b, a), 3n+Nat.add(capa, capb), O.wait(sf, se, t, ce, xs, b, a, q, R.good.fit(cf, xs, capb, j), R.good.fit(ce, xs, capa, i)),
        R.let.le(a, b, capa, capb, R.good.le(ce, xs, capa, i), R.good.le(cf, xs, capb, j)))

def min(x: Nv.Out, y: Nv.Out, -xs: N.Keys(), +capa: Nat, +capb: Nat, +q: S.Quans(xs), h: R.Res(x, Nil{}, xs, capa), g: R.Res(y, Nil{}, xs, capb)) -> R.Res(Nv.Min.out(x, y), Nil{}, xs, 5n+Nat.add(capa, capb)):
  match x y:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (i0, _) = h
      (j0, _) = g
      +i = i0
      +j = j0
      +a = F.Code.funs(ca)
      +b = F.Code.funs(cb)
      +e = {Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}} : Cd.Code}
      R.run(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, Nv.Code.then(e, cb), ca), xs, 1n+Nat.add(1n+Nat.add(0n, b), a), 5n+Nat.add(capa, capb),
        O.wait(sb, sa, Nv.Code.then(e, cb), ca, xs, 1n+Nat.add(0n, b), a, q, O.then(e, cb, xs, 0n, b, (Unit{}, {==}), R.good.fit(cb, xs, capb, j)), R.good.fit(ca, xs, capa, i)),
        R.min.le(a, b, capa, capb, R.good.le(ca, xs, capa, i), R.good.le(cb, xs, capb, j)))

# The induction
# -------------

# FACT
def term(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: O.Mask(), +me: O.Me(), +hd: Maybe<&2, Bool>, +ds: O.Pends(), -xs: N.Keys(), +q: S.Quans(xs), h: Term.only(t, xs)) -> R.Res(Nv.Term.out(sg, t, tn, me, hd, ds), ds, xs, Cap(t)):
  match t:
    case Bk.Term.Var{+i}:
      +g = List.get(&2, Bool, tn, i)
      R.leaf(ds, me, Nv.Var.out(i, g), xs, 1n, q, var(i, g, xs))
    case Bk.Term.Ref{+k}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      R.leaf(ds, me, Nv.Ref.out(k, g), xs, 3n, q, ref(k, g, xs))
    case Bk.Term.Ann{+x, _}:
      +o = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Ann.out(o), xs, 2n+Cap(x), q, ann(o, xs, Cap(x), term(sg, x, tn, None{}, None{}, Nil{}, xs, q, h)))
    case Bk.Term.Let{+b, +v, +f}:
      (i, j) = h
      +x1 = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +x2 = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(b), tn}, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Let.out(b, x1, x2), xs, 3n+Nat.add(Cap(v), Cap(f)), q, let(b, x1, x2, xs, Cap(v), Cap(f), q, term(sg, v, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, f, Con{Cd.Quan.is_dead(b), tn}, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Min{+a, +b}:
      (i, j) = h
      +x1 = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +x2 = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Min.out(x1, x2), xs, 5n+Nat.add(Cap(a), Cap(b)), q, min(x1, x2, xs, Cap(a), Cap(b), q, term(sg, a, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, b, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Lam{+b, +x}:
      +ds1 = Nv.Pend.some(ds)
      +tn1 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(b), ds1), tn} : O.Mask()}
      lam(me, ds, b, Nv.Term.out(sg, x, tn1, me, None{}, Nv.Lam.rest(ds1)), xs, Cap(x), q, term(sg, x, tn1, me, None{}, Nv.Lam.rest(ds1), xs, q, h))
    case Bk.Term.App{+b, +f, +x}:
      (i, j) = h
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(b)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      app(me, o, dead, ds, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds)), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), xs, Cap(f), Cap(x), q,
        term(sg, f, tn, Nv.Call.in_tree(o, me), Some{tk}, Nv.Call.args(o, ds), xs, q, i), term(sg, x, tn, None{}, None{}, Nil{}, xs, q, j))
    case Bk.Term.Tup{+b, +x, +y}:
      (i, j) = h
      +x1 = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +x2 = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Tup.out(b, x1, x2), xs, 3n+Nat.add(Cap(x), Cap(y)), q, tup(b, x1, x2, xs, Cap(x), Cap(y), q, term(sg, x, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, y, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Prj{+x}:
      +ds1 = Nv.Pend.some(ds)
      prj(me, ds, Nv.Term.out(sg, x, tn, me, None{}, Nv.Prj.rest(ds1)), xs, Cap(x), q, term(sg, x, tn, me, None{}, Nv.Prj.rest(ds1), xs, q, h))
    case Bk.Term.Mat{+k, +x, +y}:
      (hk, h2) = h
      (i, j) = h2
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(x))
      mat(me, ds, o, k, Nv.Term.out(sg, x, tn, me, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, y, tn, me, None{}, Nv.Mat.miss(o, ds1)), xs, Cap(x), Cap(y), q, hk,
        term(sg, x, tn, me, None{}, Nv.Mat.hit(o, ds1), xs, q, i), term(sg, y, tn, me, None{}, Nv.Mat.miss(o, ds1), xs, q, j))
    case Bk.Term.Efq{}:
      R.fun(ds, me, False{}, Nil{}, Cd.Code.stuck{}, xs, 0n, 3n, q, (Unit{}, {==}), {==})
    case Bk.Term.Lab{+k}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), xs, 1n, q, ret(Cd.Atom.lab{k}, xs, h))
    case Bk.Term.Rfl{}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), xs, 1n, q, ret(Cd.Atom.rfl{}, xs, Unit{}))
    case Bk.Term.Rwt{+x, _, +y}:
      (i, j) = h
      +x1 = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +x2 = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      R.leaf(ds, me, Nv.Rwt.out(x1, x2), xs, 3n+Nat.add(Cap(x), Cap(y)), q, rwt(x1, x2, xs, Cap(x), Cap(y), q, term(sg, x, tn, None{}, None{}, Nil{}, xs, q, i), term(sg, y, tn, None{}, None{}, Nil{}, xs, q, j)))
    case Bk.Term.Typ{_}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.All{_, _, _}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Sig{_, _, _}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Enu{_}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
    case Bk.Term.Eql{_, _, _}:
      R.leaf(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), xs, 1n, q, ret(Cd.Atom.opq{}, xs, Unit{}))
