# flat: the blocks of a naive code, their number and their labels
# ===============================================================
#
# Code.flat adds its blocks to those that are there. m2 is at least the number of all of
# them afterwards: so each part says how many there may be before it and after it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Levels/impl.bend as Lv
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/lin.bend as L
import ../impl.bend as Fa
import ./kit.bend as Fk
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ./few_flat.bend as F
import ../../../Shared/proofs/split.bend as By

def Bks() -> Data:
  List<&2, Fl.Block>

def Len(bs: List<&2, Fl.Block>) -> Nat:
  List.length(&2, Fl.Block, bs)

# at most m blocks, and their labels are in xs
def Few(+bs: Bks(), +xs: N.Keys(), +m: Nat) -> Data:
  K.P2(S.Blocks.only(bs, xs), {Nat.is_le(Len(bs), m) == True{} : Bool})

def Flat.only(r: Fa.Flat, +xs: N.Keys(), +m: Nat) -> Data:
  match r:
    case Fa.Flat{c, +bs, _}:
      K.P2(S.Code.only(c, xs), Few(bs, xs, m))

def few.le(+bs: Bks(), -xs: N.Keys(), +m: Nat, +m2: Nat, h: Few(bs, xs, m), g: {Nat.is_le(m, m2) == True{} : Bool}) -> Few(bs, xs, m2):
  (i, j) = h
  (i, K.le.trans(Len(bs), m, m2, j, g))

# The parts of Code.flat
# ----------------------

def with(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -xs: N.Keys(), -m: Nat, x: Flat.only(r, xs, m), g: @+c: Fl.Code -> S.Code.only(c, xs) -> S.Code.only(f(c), xs)) -> Flat.only(Fa.Flat.with(r, f), xs, m):
  match r:
    case Fa.Flat{+c, _, _}:
      (h, i) = x
      (Fk.with.any(z => S.Code.only(z, xs), c, f, Unit{}, g(c, h)), i)

def or(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -xs: N.Keys(), -m: Nat, -m2: Nat, x: Flat.only(r, xs, m), k: @+bs: Bks() -> @+u: Nat -> Few(bs, xs, m) -> Flat.only(next(bs, u), xs, m2),
  g: @+c: Fl.Code -> @+d: Fl.Code -> S.Code.only(c, xs) -> S.Code.only(d, xs) -> S.Code.only(f(c, d), xs)) -> Flat.only(Fa.Flat.or(r, next, f), xs, m2):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      {\{Fa.Flat: +d2 => _ => _ => \{Tuple: i2 => j => (Fk.or.any(z => S.Code.only(z, xs), c, d2, f, Unit{}, g(c, d2, h, i2)), j); \{}}; \{}} : @r2: Fa.Flat -> @x2: Flat.only(r2, xs, m2) -> Flat.only(Fa.Flat.or.of(r2, c, f), xs, m2)}(next(bs, u), k(bs, u, i))

def block(r: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +n: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, -xs: N.Keys(), -m: Nat, -m2: Nat, x: Flat.only(r, xs, m),
  g: @+f: Nt.Fn -> @+bs: Bks() -> @+u: Nat -> Few(bs, xs, 1n+m) -> Flat.only(next(f, bs, u), xs, m2)) -> Flat.only(Fa.Flat.block(r, o, w, n, next), xs, m2):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      (j, l) = i
      g(Fa.Place.fn(o, u), Con{Fl.Block{Fa.Place.fn(o, u), w, n, c}, bs}, 1n+u, ((h, j), l))

# what the code of a block gives: x; and what comes after it: g
def Body(-body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, -xs: N.Keys(), -m: Nat) -> Type:
  @+as: List<&2, Fl.Atom> -> @+n: Nat -> S.Atoms.only(as, xs) -> Flat.only(body(as, n), xs, m)

def Rest(-rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, -xs: N.Keys(), -m: Nat, -m2: Nat) -> Type:
  @+bs: Bks() -> @+u: Nat -> Few(bs, xs, 1n+m) -> @+a: Fl.Atom -> @+k: Nat -> S.Atom.only(a, xs) -> Flat.only(rest(bs, u, a, k), xs, m2)

def hold(as: List<&2, Fl.Atom>, w: Fl.Val, -o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, -xs: N.Keys(), -m: Nat, x: S.Val.only(w, xs), y: S.Op.only(o, xs),
  g: @+a: Fl.Atom -> @+k: Nat -> S.Atom.only(a, xs) -> Flat.only(rest(a, k), xs, m)) -> Flat.only(Fa.Flat.hold(as, w, o, n, rest), xs, m):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{w}, n, x)
    case Con{_, _}:
      with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, xs, m, g(Fl.Atom.loc{n}, 1n+n, Unit{}), +c => z => (y, z))

def open(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, -xs: N.Keys(), -m: Nat, h: F.Sym.only(s, xs), g: @+a: Fa.Sym -> @+b: Fa.Sym -> @+k: Nat -> F.Sym.only(a, xs) -> F.Sym.only(b, xs) -> Flat.only(body(a, b, k), xs, m)) ->
  Flat.only(Fa.Flat.open(s, n, body), xs, m):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      (i, j) = h
      g(a, b, n, i, j)
    case Fa.Sym.atom{+a}:
      +h2 = h
      with(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, xs, m, g(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n, Unit{}, Unit{}), +c => z => (h2, z))

# Codes
# -----

# the atoms that a frame, a function or a thunk captures
def held(+env: Fa.Env(), +as: List<&2, Cd.Atom>, +i: Nat, +last: List<&2, Fl.Atom>, -xs: N.Keys(), h: F.Env.only(env, xs), k: F.Ands(as, xs, Unit), g: S.Atoms.only(last, xs)) -> F.Caps.only(Fa.Caps.of(Fa.Atoms.flat(env, as), i, last), xs):
  F.caps(Fa.Atoms.flat(env, as), i, last, xs, F.atoms(env, as, xs, h, k), g)

# the numbers: a block in front of the rest, and two codes after each other
def one.more(+a: Nat, +b: Nat, +m: Nat, +m2: Nat, +g: {Nat.is_le(Nat.add(1n+Nat.add(a, b), m), m2) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, 1n+Nat.add(a, m)), m2) == True{} : Bool}:
  L.le([a, b, m, m2], [L.F{L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.V{3n}}], L.P{L.V{1n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}}, L.V{3n}, (g, {==}))

def two.fst(+a: Nat, +b: Nat, +m: Nat, +m2: Nat, +g: {Nat.is_le(Nat.add(Nat.add(a, b), m), m2) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, m), m2) == True{} : Bool}:
  L.le([a, b, m, m2], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, (g, {==}))

def two.snd(+a: Nat, +b: Nat, +m: Nat, +m2: Nat, +g: {Nat.is_le(Nat.add(Nat.add(a, b), m), m2) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, m), m2) == True{} : Bool}:
  L.le([a, b, m, m2], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], L.P{L.V{1n}, L.V{2n}}, L.V{3n}, (g, {==}))

def two.both(+a: Nat, +b: Nat, +m: Nat, +m2: Nat, +g: {Nat.is_le(Nat.add(Nat.add(a, b), m), m2) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, Nat.add(a, m)), m2) == True{} : Bool}:
  L.le([a, b, m, m2], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, (g, {==}))

def rest.le(+a: Nat, +m: Nat, +m2: Nat, +g: {Nat.is_le(Nat.add(a, m), m2) == True{} : Bool}) -> {Nat.is_le(m, m2) == True{} : Bool}:
  K.le.trans(m, Nat.add(a, m), m2, L.le.up(a, m), g)

def flat(+c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: Bks(), +u: Nat, -xs: N.Keys(), +m: Nat, +m2: Nat, +k: F.Code.only(c, xs), +e: F.Env.only(env, xs), +b: Few(bs, xs, m), +g: {Nat.is_le(Nat.add(F.Code.funs(c), m), m2) == True{} : Bool}) ->
  Flat.only(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, bs, u), xs, m2):
  match c:
    case Cd.Code.ret{+a}:
      (F.atom(env, a, xs, e, k), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.eval{+a}:
      (F.atom(env, a, xs, e, k), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.lit{+v}:
      (F.lit(v, n, a => m => Fl.Code.ret{a}, xs, k, +a => +m => x => x), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.app{_, +f, +x}:
      ((F.atom(env, f, xs, e, F.and.fst(f, xs, F.Atom.only(x, xs), k)), F.atom(env, x, xs, e, F.and.snd(f, xs, F.Atom.only(x, xs), k))), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.apply{_, +f, +x}:
      ((F.atom(env, f, xs, e, F.and.fst(f, xs, F.Atom.only(x, xs), k)), F.atom(env, x, xs, e, F.and.snd(f, xs, F.Atom.only(x, xs), k))), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.min{+f, +x}:
      ((F.atom(env, f, xs, e, F.and.fst(f, xs, F.Atom.only(x, xs), k)), F.atom(env, x, xs, e, F.and.snd(f, xs, F.Atom.only(x, xs), k))), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.call{+j, +as}:
      +ys = Fa.Atoms.flat(env, as)
      +hy = F.atoms(env, as, xs, e, k)
      +ds = Fc.Info.args(Nm.Trie.get(Fc.Info, j, ns))
      (F.call(Fa.Atoms.fit(ds, ys), j, ys, n, xs, F.args(ds, ys, xs, hy), hy), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.jump{_}:
      ((Unit{}, Unit{}), few.le(bs, xs, m, m2, b, g))
    case Cd.Code.stuck{}:
      (Unit{}, few.le(bs, xs, m, m2, b, g))
    case Cd.Code.push{+f, +as, +d}:
      +ka = F.ands.fst(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kb = F.ands.snd(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kf = K.p2.fst(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +kd = K.p2.snd(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +m1 = Nat.add(F.Code.funs(f), m)
      +g2 = one.more(F.Code.funs(f), F.Code.funs(d), m, m2, g)
      {\{Fa.Caps: +as3 => +env3 => \{Tuple: i0 => j2 => (+i = i0; +n3 = Nat.add(1n, List.length(&2, Fl.Atom, as3)); block(Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(env3), n3, bs, u), Fa.Place{h, ns}, Fl.Way.frame{}, n3, f3 => bs3 => u3 => Fa.Flat.with(Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs3, u3), c3 => Fl.Code.push{f3, as3, c3}), xs, m1, m2, flat(f, h, ns, Fa.Env.of(env3), n3, bs, u, xs, m, m1, kf, F.env.of(env3, xs, j2), b, K.le.refl(m1)), +f3 => +bs3 => +u3 => y2 => with(Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs3, u3), c3 => Fl.Code.push{f3, as3, c3}, xs, m2, flat(d, h, ns, env, n, bs3, u3, xs, 1n+m1, m2, kd, e, y2, g2), +c3 => z2 => (i, z2)))); \{}}; \{}} : @r2: Fa.Caps -> @h2: F.Caps.only(r2, xs) -> Flat.only(Fa.Flat.push(r2, Fa.Place{h, ns}, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs2, u2)), xs, m2)}(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), held(env, as, 1n, [Fl.Atom.loc{0n}], xs, e, ka, (Unit{}, Unit{})))
    case Cd.Code.clo{+l, +f, +as, +d}:
      +ka = F.ands.fst(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kb = F.ands.snd(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kf = K.p2.fst(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +kd = K.p2.snd(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +m1 = Nat.add(F.Code.funs(f), m)
      +g2 = one.more(F.Code.funs(f), F.Code.funs(d), m, m2, g)
      {\{Fa.Caps: +as4 => +env4 => \{Tuple: i02 => j3 => (+i2 = i02; +k3 = Nat.add(1n, List.length(&2, Fl.Atom, as4)); block(Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(env4), k3, bs, u), Fa.Place{h, ns}, Fl.Way.fun{l}, k3, +f4 => bs4 => u4 => Fa.Flat.hold(as4, Fl.Val.fun{f4, Fl.Val.nil{}}, Fl.Op.fun{f4, as4}, n, (a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs4, u4))), xs, m1, m2, flat(f, h, ns, Fa.Env.of(env4), k3, bs, u, xs, m, m1, kf, F.env.of(env4, xs, j3), b, K.le.refl(m1)), +f4 => +bs4 => +u4 => y3 => hold(as4, Fl.Val.fun{f4, Fl.Val.nil{}}, Fl.Op.fun{f4, as4}, n, (a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs4, u4)), xs, m2, Unit{}, i2, (+a => +n2 => z => flat(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs4, u4, xs, 1n+m1, m2, kd, F.push(env, Fa.Sym.atom{a}, xs, e, z), y3, g2))))); \{}}; \{}} : @r3: Fa.Caps -> @h3: F.Caps.only(r3, xs) -> Flat.only(Fa.Flat.clo(r3, Fa.Place{h, ns}, l, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2)), xs, m2)}(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), held(env, as, 1n, [Fl.Atom.loc{0n}], xs, e, ka, (Unit{}, Unit{})))
    case Cd.Code.exp{+f, +as, +d}:
      +ka = F.ands.fst(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kb = F.ands.snd(as, xs, K.P2(F.Code.only(f, xs), F.Code.only(d, xs)), k)
      +kf = K.p2.fst(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +kd = K.p2.snd(F.Code.only(f, xs), F.Code.only(d, xs), kb)
      +m1 = Nat.add(F.Code.funs(f), m)
      +g2 = one.more(F.Code.funs(f), F.Code.funs(d), m, m2, g)
      {\{Fa.Caps: +as5 => +env5 => \{Tuple: i03 => j4 => (+i3 = i03; +k4 = List.length(&2, Fl.Atom, as5); block(Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(env5), k4, bs, u), Fa.Place{h, ns}, Fl.Way.exp{}, k4, +f5 => bs5 => u5 => Fa.Flat.hold(as5, Fl.Val.exp{f5, Fl.Val.nil{}}, Fl.Op.exp{f5, as5}, n, (a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs5, u5))), xs, m1, m2, flat(f, h, ns, Fa.Env.of(env5), k4, bs, u, xs, m, m1, kf, F.env.of(env5, xs, j4), b, K.le.refl(m1)), +f5 => +bs5 => +u5 => y4 => hold(as5, Fl.Val.exp{f5, Fl.Val.nil{}}, Fl.Op.exp{f5, as5}, n, (a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs5, u5)), xs, m2, Unit{}, i3, (+a => +n2 => z => flat(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs5, u5, xs, 1n+m1, m2, kd, F.push(env, Fa.Sym.atom{a}, xs, e, z), y4, g2))))); \{}}; \{}} : @r4: Fa.Caps -> @h4: F.Caps.only(r4, xs) -> Flat.only(Fa.Flat.exp(r4, Fa.Place{h, ns}, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2)), xs, m2)}(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), held(env, as, 0n, Nil{}, xs, e, ka, Unit{}))
    case Cd.Code.tup{+q, +a, +b2, +d}:
      +ka = F.and.fst(a, xs, F.And(b2, xs, F.Code.only(d, xs)), k)
      +kr = F.and.snd(a, xs, F.And(b2, xs, F.Code.only(d, xs)), k)
      +kb = F.and.fst(b2, xs, F.Code.only(d, xs), kr)
      +kd = F.and.snd(b2, xs, F.Code.only(d, xs), kr)
      with(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b2)}, d2}, xs, m2,
        flat(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, xs, m, m2, kd, F.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}, xs, e, Unit{}), b, g), +c => z => ((F.atom(env, a, xs, e, ka), F.atom(env, b2, xs, e, kb)), z))
    case Cd.Code.con{+a, +b2, +d}:
      +ka = F.and.fst(a, xs, F.And(b2, xs, F.Code.only(d, xs)), k)
      +kr = F.and.snd(a, xs, F.And(b2, xs, F.Code.only(d, xs)), k)
      +kb = F.and.fst(b2, xs, F.Code.only(d, xs), kr)
      +kd = F.and.snd(b2, xs, F.Code.only(d, xs), kr)
      +s = {Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b2)} : Fa.Sym}
      with(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, s), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b2)}, d2}, xs, m2,
        flat(d, h, ns, Fa.Env.push(env, s), 1n+n, bs, u, xs, m, m2, kd, F.push(env, s, xs, e, (F.sym(env, a, xs, e, ka), F.sym(env, b2, xs, e, kb))), b, g), +c => z => ((F.atom(env, a, xs, e, ka), F.atom(env, b2, xs, e, kb)), z))
    case Cd.Code.pap{+j, +l, +a, +d}:
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k)
      with(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, l), [Fa.Atom.flat(env, a)]}, d2}, xs, m2,
        flat(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, xs, m, m2, kd, F.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}, xs, e, Unit{}), b, g), +c => z => ((F.atom(env, a, xs, e, ka), Unit{}), z))
    case Cd.Code.cut{+as, +d}:
      +ka = F.ands.fst(as, xs, F.Code.only(d, xs), k)
      +kd = F.ands.snd(as, xs, F.Code.only(d, xs), k)
      flat(d, h, ns, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u, xs, m, m2, kd, F.cut(as, env, Lv.Levels.none(Fa.Sym), xs, e, {==}, ka), b, g)
    case Cd.Code.open{+a, +d}:
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k)
      open(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), xs, m2, F.sym(env, a, xs, e, ka),
        +s => +t => +n2 => y => z => flat(d, h, ns, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u, xs, m, m2, kd, F.push(Fa.Env.push(env, s), t, xs, F.push(env, s, xs, e, y), z), b, g))
    case Cd.Code.split{+q, +a, +d}:
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(2n, n, env), 2n+n, bs, u)
      Fk.apart.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2)), (Unit{}, few.le(bs, xs, m, m2, b, rest.le(F.Code.funs(d), m, m2, g))),
        with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2), xs, m2, flat(d, h, ns, Fa.Env.levels(2n, n, env), 2n+n, bs, u, xs, m, m2, kd, F.levels(2n, n, env, xs, e), b, g), +c => +z => By.bool(Fa.Code.needs_pair(c, n, 8n), b3 => S.Code.only(Fa.Split.code.if(b3, q, Fa.Atom.flat(env, a), c), xs), (F.atom(env, a, xs, e, ka), z), (F.atom(env, a, xs, e, ka), z))))
    case Cd.Code.unpair{+a, +d}:
      +kq = K.p2.fst(S.Quans(xs), F.And(a, xs, F.Code.only(d, xs)), k)
      +k2 = K.p2.snd(S.Quans(xs), F.And(a, xs, F.Code.only(d, xs)), k)
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k2)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k2)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(3n, n, env), 3n+n, bs, u)
      Fk.apart.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}), (Unit{}, few.le(bs, xs, m, m2, b, rest.le(F.Code.funs(d), m, m2, g))),
        with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}, xs, m2, flat(d, h, ns, Fa.Env.levels(3n, n, env), 3n+n, bs, u, xs, m, m2, kd, F.levels(3n, n, env, xs, e), b, g), +c => z => (kq, (F.atom(env, a, xs, e, ka), z))))
    case Cd.Code.data{+a, +d}:
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      +y = flat(d, h, ns, env, n, bs, u, xs, m, m2, kd, e, b, g)
      Fk.test.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), v => Fl.Val.is_data(v), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, (Unit{}, few.le(bs, xs, m, m2, b, rest.le(F.Code.funs(d), m, m2, g))), y, with(r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, xs, m2, y, +c => z => (F.atom(env, a, xs, e, ka), z)))
    case Cd.Code.rfl{+a, +d}:
      +ka = F.and.fst(a, xs, F.Code.only(d, xs), k)
      +kd = F.and.snd(a, xs, F.Code.only(d, xs), k)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      +y = flat(d, h, ns, env, n, bs, u, xs, m, m2, kd, e, b, g)
      Fk.test.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), v => Fa.Val.is_rfl(v), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, (Unit{}, few.le(bs, xs, m, m2, b, rest.le(F.Code.funs(d), m, m2, g))), y, with(r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, xs, m2, y, +c => z => (F.atom(env, a, xs, e, ka), z)))
    case Cd.Code.more{+a, +c1, +c2}:
      +ka = F.and.fst(a, xs, K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), k)
      +kh = F.and.snd(a, xs, K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), k)
      +k1 = K.p2.fst(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +k2 = K.p2.snd(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +f1 = F.Code.funs(c1)
      +f2 = F.Code.funs(c2)
      +m1 = Nat.add(f1, m)
      +gb = two.both(f1, f2, m, m2, g)
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      Fk.more.any(z => Flat.only(z, xs, m2), Fa.Env.sym(env, a), z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u), z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}),
        flat(c1, h, ns, env, n, bs, u, xs, m, m2, k1, e, b, two.fst(f1, f2, m, m2, g)), flat(c2, h, ns, env, n, bs, u, xs, m, m2, k2, e, b, two.snd(f1, f2, m, m2, g)),
        or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}, xs, m1, m2, flat(c1, h, ns, env, n, bs, u, xs, m, m1, k1, e, b, K.le.refl(m1)), +bs2 => +u2 => +w => flat(c2, h, ns, env, n, bs2, u2, xs, m1, m2, k2, e, w, gb), +ch => +cm => p => q => (F.atom(env, a, xs, e, ka), (p, q))))
    case Cd.Code.mat{+a, +j, +c1, +c2}:
      +ka = F.and.fst(a, xs, K.P2(N.In(xs, j), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs))), k)
      +kr = F.and.snd(a, xs, K.P2(N.In(xs, j), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs))), k)
      +kj = K.p2.fst(N.In(xs, j), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), kr)
      +kh = K.p2.snd(N.In(xs, j), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), kr)
      +k1 = K.p2.fst(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +k2 = K.p2.snd(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +f1 = F.Code.funs(c1)
      +f2 = F.Code.funs(c2)
      +m1 = Nat.add(f1, m)
      +gb = two.both(f1, f2, m, m2, g)
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      Fk.mat.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), j, bs, u, z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u), z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), j, ch, cm}),
        (Unit{}, few.le(bs, xs, m, m2, b, rest.le(Nat.add(f1, f2), m, m2, g))), flat(c1, h, ns, env, n, bs, u, xs, m, m2, k1, e, b, two.fst(f1, f2, m, m2, g)), flat(c2, h, ns, env, n, bs, u, xs, m, m2, k2, e, b, two.snd(f1, f2, m, m2, g)),
        or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), j, ch, cm}, xs, m1, m2, flat(c1, h, ns, env, n, bs, u, xs, m, m1, k1, e, b, K.le.refl(m1)), +bs2 => +u2 => +w => flat(c2, h, ns, env, n, bs2, u2, xs, m1, m2, k2, e, w, gb), +ch => +cm => p => q => (F.atom(env, a, xs, e, ka), (kj, (p, q)))))
    case Cd.Code.case{+a, +j, +l, +c1, +c2}:
      +ka = F.and.fst(a, xs, K.P2(N.In(xs, j), K.P2(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)))), k)
      +kr = F.and.snd(a, xs, K.P2(N.In(xs, j), K.P2(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)))), k)
      +kj = K.p2.fst(N.In(xs, j), K.P2(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs))), kr)
      +ks = K.p2.snd(N.In(xs, j), K.P2(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs))), kr)
      +kf = K.p2.fst(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), ks)
      +kh = K.p2.snd(S.Arm.only(j, xs), K.P2(F.Code.only(c1, xs), F.Code.only(c2, xs)), ks)
      +k1 = K.p2.fst(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +k2 = K.p2.snd(F.Code.only(c1, xs), F.Code.only(c2, xs), kh)
      +f1 = F.Code.funs(c1)
      +f2 = F.Code.funs(c2)
      +m1 = Nat.add(f1, m)
      +gb = two.both(f1, f2, m, m2, g)
      +env2 = Fa.Env.levels(l, 1n+n, env)
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env2, Nat.add(l, 1n+n), bs, u)
      Fk.apart.any(z => Flat.only(z, xs, m2), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, j, l, ch, Fl.Code.stuck{}, cm}}), (Unit{}, few.le(bs, xs, m, m2, b, rest.le(Nat.add(f1, f2), m, m2, g))),
        or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, j, l, ch, Fl.Code.stuck{}, cm}}, xs, m1, m2, flat(c1, h, ns, env2, Nat.add(l, 1n+n), bs, u, xs, m, m1, k1, F.levels(l, 1n+n, env, xs, e), b, K.le.refl(m1)),
          +bs2 => +u2 => +w => flat(c2, h, ns, env, 1n+n, bs2, u2, xs, m1, m2, k2, e, w, gb), +ch => +cm => p => q => (F.atom(env, a, xs, e, ka), (Unit{}, (kj, (kf, (p, (Unit{}, q))))))))
