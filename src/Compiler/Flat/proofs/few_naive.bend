# flat: the code of a term has few functions
# ==========================================
#
# Cap(t) is a sum over the nodes of the term t. The code of t with the arguments ds has at
# most Cap(t) / 2 functions, and one more when arguments wait (term). A frame is dear when
# two terms wait for each other (Min): it takes 5 of the 5 nodes that a Min has.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_lin.bend as L
import ./few_names.bend as N
import ./few_select.bend as S
import ./few_flat.bend as F
import ./few_ops.bend as O

# What the code of a term is
# --------------------------

def Good(+c: Cd.Code, +xs: N.Keys(), +cap: Nat) -> Data:
  K.P2(F.Code.only(c, xs), {Nat.is_le(1n+Nat.add(F.Code.funs(c), F.Code.funs(c)), cap) == True{} : Bool})

# what the arguments that wait may cost
def Wait(ds: List<&2, Nv.Pend>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{_, _}:
      2n

def Res(o: Nv.Out, +ds: O.Pends(), +xs: N.Keys(), +cap: Nat) -> Data:
  match o:
    case Nv.Out{_, +c, +r, +a, _}:
      K.P2(Good(c, xs, Nat.add(Wait(ds), cap)), K.P2(Good(r, xs, Nat.add(Wait(ds), cap)), K.P2(F.Code.only(a, xs), {Nat.is_le(Nat.add(F.Code.funs(a), F.Code.funs(a)), 1n+cap) == True{} : Bool})))

def twice(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, a), Nat.add(b, b)) == True{} : Bool}:
  L.le.both(a, b, a, b, h, h)

def double.le(+a: Nat, +b: Nat, +j: Nat, +cap: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(Nat.add(j, Nat.add(b, b)), cap) == True{} : Bool}) -> {Nat.is_le(Nat.add(j, Nat.add(a, a)), cap) == True{} : Bool}:
  L.lin([a, b, j, cap], L.P{L.V{2n}, L.P{L.V{0n}, L.V{0n}}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (twice(a, b, h), (g, Unit{})), {==})

def good(+c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, h: O.Fit(c, xs, m), g: {Nat.is_le(1n+Nat.add(m, m), cap) == True{} : Bool}) -> Good(c, xs, cap):
  (x, y) = h
  (x, double.le(F.Code.funs(c), m, 1n, cap, y, g))

def good.fit(+c: Cd.Code, -xs: N.Keys(), -cap: Nat, h: Good(c, xs, cap)) -> O.Fit(c, xs, F.Code.funs(c)):
  (x, _) = h
  (x, K.le.refl(F.Code.funs(c)))

def good.le(+c: Cd.Code, -xs: N.Keys(), +cap: Nat, h: Good(c, xs, cap)) -> {Nat.is_le(1n+Nat.add(F.Code.funs(c), F.Code.funs(c)), cap) == True{} : Bool}:
  match h:
    case Tuple{fst, snd}:
      snd

def value(-s: O.Mask(), +c: Cd.Code, +ds: O.Pends(), -xs: N.Keys(), +cap: Nat, +h: Good(c, xs, Nat.add(Wait(ds), cap))) -> Res(Nv.Out.value(s, c), ds, xs, cap):
  (h, (h, (Unit{}, {==})))

def exp.good(+c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, h: O.Fit(c, xs, m), g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> Good(Cd.Code.exp{c, [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, xs, cap):
  (x, y) = h
  +f = F.Code.funs(c)
  ((x, Unit{}), L.lin([f, m, cap], L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.C{0n}}}}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.P{L.C{3n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (twice(f, m, y), (g, Unit{})), {==}))

def call(-s: O.Mask(), +c: Cd.Code, +a: Cd.Code, -p: Nv.Spine, -xs: N.Keys(), +m: Nat, +cap: Nat, +h: O.Fit(c, xs, m), +g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}, ha: F.Code.only(a, xs), hb: {Nat.is_le(Nat.add(F.Code.funs(a), F.Code.funs(a)), 1n+cap) == True{} : Bool}) ->
  Res(Nv.Out.call(s, c, a, p), Nil{}, xs, cap):
  +n = Nat.add(m, m)
  (good(c, xs, m, cap, h, K.le.trans(1n+n, 3n+n, cap, L.le.up(2n, 1n+n), g)), (exp.good(c, xs, m, cap, h, g), (ha, hb)))

def run(-s: O.Mask(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, +h: O.Fit(c, xs, m), +g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> Res(Nv.Out.run(s, c), Nil{}, xs, cap):
  call(s, c, Cd.Code.stuck{}, Nv.Spine.none{}, xs, m, cap, h, g, Unit{}, {==})

def held.le(ds: O.Pends(), +f: Nat, +cap: Nat, h: {Nat.is_le(1n+Nat.add(f, f), cap) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(Nat.add(O.Held(ds), f), Nat.add(O.Held(ds), f)), Nat.add(Wait(ds), cap)) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{_, _}:
      L.lin([f, cap], L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==})

def leaf.with(+ds: O.Pends(), +me: O.Me(), o: Nv.Out, -xs: N.Keys(), +cap: Nat, +q: S.Quans(xs), h: Res(o, Nil{}, xs, cap)) -> Res(Nv.Out.leaf.with(ds, me, o), ds, xs, cap):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, _) = h
      +i = i0
      +f = F.Code.funs(c)
      +d = Nv.Pend.leaf(ds, me, c)
      value(s, d, ds, xs, cap, good(d, xs, Nat.add(O.Held(ds), f), Nat.add(Wait(ds), cap), O.leaf(ds, me, c, xs, f, q, good.fit(c, xs, cap, i)), held.le(ds, f, cap, good.le(c, xs, cap, i))))

# FACT: a term that takes no argument apart
def leaf(ds: O.Pends(), me: O.Me(), +o: Nv.Out, -xs: N.Keys(), +cap: Nat, +q: S.Quans(xs), h: Res(o, Nil{}, xs, cap)) -> Res(Nv.Out.leaf(ds, me, o), ds, xs, cap):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, xs, cap, q, h)
    case Con{+d, +rest} +me0:
      leaf.with(Con{d, rest}, me0, o, xs, cap, q, h)

def fun.code(+dead: Bool, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: O.Fit(c, xs, m)) -> O.Fit(Nv.Fun.code(dead, c), xs, m):
  O.flagged(dead, 2n, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{3n}, Cd.Atom.nil{}], c}, xs, m, q, h)

def more.good(+c: Cd.Code, -k: N.Key(), -dead: Bool, -xs: N.Keys(), +m: Nat, +cap: Nat, h: O.Fit(c, xs, m), g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> Good(Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, xs, cap):
  (x, y) = h
  +f = F.Code.funs(c)
  ((x, Unit{}), L.lin([f, m, cap], L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.C{0n}}, L.P{L.V{0n}, L.C{0n}}}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.P{L.C{3n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (twice(f, m, y), (g, Unit{})), {==}))

# FACT: a term that takes one
def fun(ds: O.Pends(), me: O.Me(), +dead: Bool, -s: O.Mask(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +cap: Nat, +q: S.Quans(xs), +h: O.Fit(c, xs, m), +g: {Nat.is_le(3n+Nat.add(m, m), cap) == True{} : Bool}) -> Res(Nv.Fun.out(ds, me, dead, s, c), ds, xs, cap):
  match ds me:
    case Nil{} None{}:
      value(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, Nil{}, xs, cap, exp.good(Nv.Fun.code(dead, c), xs, m, cap, fun.code(dead, c, xs, m, q, h), g))
    case Nil{} Some{+k}:
      value(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, Nil{}, xs, cap, more.good(c, k, dead, xs, m, cap, h, g))
    case Con{+d, +rest} _:
      +n = Nat.add(m, m)
      value(s, c, Con{d, rest}, xs, cap, good(c, xs, m, 2n+cap, h, L.lin([n, cap], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (g, Unit{}), {==})))

# The numbers of each kind of term
# --------------------------------

def wait.most(ds: O.Pends()) -> {Nat.is_le(Wait(ds), 2n) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{head, tail}:
      {==}

def two.more(+w: Nat, +f: Nat, +cap: Nat, h: {Nat.is_le(1n+Nat.add(f, f), Nat.add(w, cap)) == True{} : Bool}, g: {Nat.is_le(w, 2n) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(f, f), 4n+cap) == True{} : Bool}:
  match w:
    case 0n:
      N.later(0n, 2n, Nat.add(f, f), Nat.add(0n, cap), g, h)
    case 1n+wp:
      match wp:
        case 0n:
          N.later(1n, 2n, Nat.add(f, f), Nat.add(1n, cap), g, h)
        case 1n+wpp:
          match wpp:
            case 0n:
              h
            case 1n+p:
              Empty.absurd({Nat.is_le(3n+Nat.add(f, f), 4n+cap) == True{} : Bool}, {(%g : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def mat.le(+w: Nat, +v: Nat, +a: Nat, +b: Nat, +ca: Nat, +cb: Nat, h: {Nat.is_le(1n+Nat.add(a, a), Nat.add(w, ca)) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(b, b), Nat.add(v, cb)) == True{} : Bool}, hw: {Nat.is_le(w, 2n) == True{} : Bool}, hv: {Nat.is_le(v, 2n) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(Nat.add(a, b), Nat.add(a, b)), 5n+Nat.add(ca, cb)) == True{} : Bool}:
  L.lin([w, v, a, b, ca, cb], L.P{L.C{3n}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{5n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{2n}}}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.P{L.V{3n}, L.V{3n}}}, L.P{L.V{1n}, L.V{5n}}}, L.F{L.V{0n}, L.C{2n}}, L.F{L.V{1n}, L.C{2n}}], (h, (g, (hw, (hv, Unit{})))), {==})

# two codes with one frame, and with two
def let.le(+a: Nat, +b: Nat, +ca: Nat, +cb: Nat, h: {Nat.is_le(1n+Nat.add(a, a), ca) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(b, b), cb) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(1n+Nat.add(b, a), 1n+Nat.add(b, a)), 3n+Nat.add(ca, cb)) == True{} : Bool}:
  L.lin([a, b, ca, cb], L.P{L.C{3n}, L.P{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})

def min.le(+a: Nat, +b: Nat, +ca: Nat, +cb: Nat, h: {Nat.is_le(1n+Nat.add(a, a), ca) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(b, b), cb) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(1n+Nat.add(1n+Nat.add(0n, b), a), 1n+Nat.add(1n+Nat.add(0n, b), a)), 5n+Nat.add(ca, cb)) == True{} : Bool}:
  L.lin([a, b, ca, cb], L.P{L.C{3n}, L.P{L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}}}, L.P{L.C{5n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})

def tup.le(+a: Nat, +b: Nat, +ca: Nat, +cb: Nat, h: {Nat.is_le(1n+Nat.add(a, a), ca) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(b, b), cb) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(1n+Nat.add(1n+Nat.add(0n, b), a), 1n+Nat.add(1n+Nat.add(0n, b), a)), 3n+Nat.add(ca, cb)) == True{} : Bool}:
  L.lin([a, b, ca, cb], L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})

def app.le(+f: Nat, +x: Nat, +cf: Nat, +cx: Nat, h: {Nat.is_le(1n+Nat.add(f, f), cf) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(x, x), cx) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(1n+Nat.add(1n+Nat.add(0n, x), f), 1n+Nat.add(1n+Nat.add(0n, x), f)), 9n+Nat.add(cf, cx)) == True{} : Bool}:
  L.lin([f, x, cf, cx], L.P{L.C{3n}, L.P{L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.P{L.C{0n}, L.V{1n}}}, L.V{0n}}}}}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})

# a call of a known function: the list of its arguments, and the call
def spine.le(+a: Nat, +x: Nat, +cf: Nat, +cx: Nat, h: {Nat.is_le(Nat.add(a, a), 1n+cf) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(x, x), cx) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(3n+Nat.add(x, a), 3n+Nat.add(x, a)), 9n+Nat.add(cf, cx)) == True{} : Bool}:
  L.lin([a, x, cf, cx], L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.P{L.V{1n}, L.V{0n}}}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{0n}}}}}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})

def list.le(+a: Nat, +x: Nat, +cf: Nat, +cx: Nat, h: {Nat.is_le(Nat.add(a, a), 1n+cf) == True{} : Bool}, g: {Nat.is_le(1n+Nat.add(x, x), cx) == True{} : Bool}) -> {Nat.is_le(Nat.add(2n+Nat.add(x, a), 2n+Nat.add(x, a)), 1n+Nat.add(9n, Nat.add(cf, cx))) == True{} : Bool}:
  L.lin([a, x, cf, cx], L.P{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}}, L.P{L.C{1n}, L.P{L.C{9n}, L.P{L.V{2n}, L.V{3n}}}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.V{3n}}], (h, (g, Unit{})), {==})
