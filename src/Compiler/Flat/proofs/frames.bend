# flat: each frame that a plain block pushes has a block, which takes its values
# ==============================================================================
#
# Code.flat writes the block of a frame before the code that pushes it, and only puts more blocks in front of it. So the
# frame's block is among all blocks at the end. A block has one value more than the frame captures: the one that it waits for.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Levels/impl.bend as Lv
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./kit.bend as K1

def Bls() -> Data:
  List<&2, Fl.Block>

# Frames that have a block
# ------------------------

# b is the block of the frame f, which captures n values
def At(b: Fl.Block, +f: Nt.Fn, n: Nat) -> Data:
  match b:
    case Fl.Block{g, Fl.Way.frame{}, m, _}:
      K.P2({f == g : Nt.Fn}, {m == 1n+n : Nat})
    case _:
      Empty

# one of bs is
def Has(bs: Bls(), +f: Nt.Fn, +n: Nat) -> Data:
  match bs:
    case Nil{}:
      Empty
    case Con{b, rest}:
      Either<&2, &2, At(b, f, n), Has(rest, f, n)>

# each frame that c pushes has a block in bs
def Frs(c: Fl.Code, +bs: Bls()) -> Data:
  match c:
    case Fl.Code.open{_, d}:
      Frs(d, bs)
    case Fl.Code.split{_, _, d}:
      Frs(d, bs)
    case Fl.Code.unpair{_, d}:
      Frs(d, bs)
    case Fl.Code.pair{_, _, d}:
      Frs(d, bs)
    case Fl.Code.data{_, d}:
      Frs(d, bs)
    case Fl.Code.rfl{_, d}:
      Frs(d, bs)
    case Fl.Code.norm{_, d}:
      Frs(d, bs)
    case Fl.Code.op{_, d}:
      Frs(d, bs)
    case Fl.Code.push{f, as, d}:
      K.P2(Has(bs, f, List.length(&2, Fl.Atom, as)), Frs(d, bs))
    case Fl.Code.mat{_, _, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.more{_, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.num{_, _, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.test{_, _, _, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.len{_, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.at{_, _, _, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.put{_, _, _, _, x, y}:
      K.P2(Frs(x, bs), Frs(y, bs))
    case Fl.Code.arm{_, _, _, x, o, y}:
      K.P2(Frs(x, bs), K.P2(Frs(o, bs), Frs(y, bs)))
    case Fl.Code.ret{_}:
      Unit
    case Fl.Code.eval{_}:
      Unit
    case Fl.Code.app{_, _, _}:
      Unit
    case Fl.Code.apply{_, _, _}:
      Unit
    case Fl.Code.jump{_, _}:
      Unit
    case Fl.Code.min{_, _}:
      Unit
    case Fl.Code.stuck{}:
      Unit

# the same for the codes of the blocks xs
def Every(xs: Bls(), +bs: Bls()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Fl.Block{_, _, _, c}, rest}:
      K.P2(Frs(c, bs), Every(rest, bs))

# More blocks
# -----------

def has.more(new: Bls(), +bs: Bls(), +f: Nt.Fn, +n: Nat, h: Has(bs, f, n)) -> Has(List.append(&2, Fl.Block, new, bs), f, n):
  match new:
    case Nil{}:
      h
    case Con{+b, +rest}:
      Inr{has.more(rest, bs, f, n, h)}

def frs.more(c: Fl.Code, +new: Bls(), +bs: Bls(), h: Frs(c, bs)) -> Frs(c, List.append(&2, Fl.Block, new, bs)):
  match c:
    case Fl.Code.open{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.split{_, _, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.unpair{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.pair{_, _, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.data{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.rfl{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.norm{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.op{_, +d}:
      frs.more(d, new, bs, h)
    case Fl.Code.push{+f, +as, +d}:
      (i, j) = h
      (has.more(new, bs, f, List.length(&2, Fl.Atom, as), i), frs.more(d, new, bs, j))
    case Fl.Code.mat{_, _, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.more{_, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.num{_, _, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.len{_, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.at{_, _, _, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      (i, j) = h
      (frs.more(x, new, bs, i), frs.more(y, new, bs, j))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      (i, k) = h
      (l, j) = k
      (frs.more(x, new, bs, i), (frs.more(o, new, bs, l), frs.more(y, new, bs, j)))
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def every.more(xs: Bls(), +new: Bls(), +bs: Bls(), h: Every(xs, bs)) -> Every(xs, List.append(&2, Fl.Block, new, bs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (i, j) = h
      (frs.more(c, new, bs, i), every.more(rest, new, bs, j))

# bs2 is bs, after some more blocks
def Grows(+bs: Bls(), +bs2: Bls()) -> Data:
  Sigma<&2, &2, Bls(), +new => {bs2 == List.append(&2, Fl.Block, new, bs) : Bls()}>

def grows.refl(+bs: Bls()) -> Grows(bs, bs):
  (Nil{}, {==})

def app.assoc(as: Bls(), +bs: Bls(), +cs: Bls()) -> {List.append(&2, Fl.Block, as, List.append(&2, Fl.Block, bs, cs)) == List.append(&2, Fl.Block, List.append(&2, Fl.Block, as, bs), cs) : Bls()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Bls(), Bls(), x => Con{a, x}, List.append(&2, Fl.Block, rest, List.append(&2, Fl.Block, bs, cs)), List.append(&2, Fl.Block, List.append(&2, Fl.Block, rest, bs), cs), app.assoc(rest, bs, cs))

def grows.trans(+a: Bls(), +b: Bls(), +c: Bls(), g: Grows(a, b), h: Grows(b, c)) -> Grows(a, c):
  (+m, e) = g
  (+n, i) = h
  (List.append(&2, Fl.Block, n, m), Equal.trans(Bls(), c, List.append(&2, Fl.Block, n, b), List.append(&2, Fl.Block, List.append(&2, Fl.Block, n, m), a), i,
    Equal.trans(Bls(), List.append(&2, Fl.Block, n, b), List.append(&2, Fl.Block, n, List.append(&2, Fl.Block, m, a)), List.append(&2, Fl.Block, List.append(&2, Fl.Block, n, m), a),
      Equal.cong(Bls(), Bls(), x => List.append(&2, Fl.Block, n, x), b, List.append(&2, Fl.Block, m, a), e), app.assoc(n, m, a))))

def has.up(+bs: Bls(), +bs2: Bls(), +f: Nt.Fn, +n: Nat, g: Grows(bs, bs2), h: Has(bs, f, n)) -> Has(bs2, f, n):
  (+new, e) = g
  %Equal.sym(Bls(), bs2, List.append(&2, Fl.Block, new, bs), e) : Has(_, f, n)
  has.more(new, bs, f, n, h)

def frs.up(+c: Fl.Code, +bs: Bls(), +bs2: Bls(), g: Grows(bs, bs2), h: Frs(c, bs)) -> Frs(c, bs2):
  (+new, e) = g
  %Equal.sym(Bls(), bs2, List.append(&2, Fl.Block, new, bs), e) : Frs(c, _)
  frs.more(c, new, bs, h)

# The parts of Code.flat
# ----------------------

# r has the blocks bs0 and more; its frames have a block there
def Out(r: Fa.Flat, +bs0: Bls()) -> Data:
  match r:
    case Fa.Flat{c, +bs, _}:
      K.P2(Grows(bs0, bs), K.P2(Frs(c, bs), Every(bs, bs)))

def out.from(r: Fa.Flat, +a: Bls(), +b: Bls(), g: Grows(a, b), h: Out(r, b)) -> Out(r, a):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (i, j) = h
      (grows.trans(a, b, bs, g, i), j)

def with.from(r: Fa.Flat, -f: Fl.Code -> Fl.Code, +a: Bls(), +b: Bls(), gr: Grows(a, b), x: Out(r, b), g: @+c: Fl.Code -> @+bs: Bls() -> @+i: Grows(b, bs) -> Frs(c, bs) -> Frs(f(c), bs)) -> Out(Fa.Flat.with(r, f), a):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (i0, y) = x
      (h, j) = y
      +i = i0
      (grows.trans(a, b, bs, gr, i), (K1.with.any(z => Frs(z, bs), c, f, Unit{}, g(c, bs, i, h)), j))

def with.is(r: Fa.Flat, -f: Fl.Code -> Fl.Code, +bs0: Bls(), x: Out(r, bs0), g: @+c: Fl.Code -> @+bs: Bls() -> @+i: Grows(bs0, bs) -> Frs(c, bs) -> Frs(f(c), bs)) -> Out(Fa.Flat.with(r, f), bs0):
  with.from(r, f, bs0, bs0, grows.refl(bs0), x, g)

def or.of.is(r: Fa.Flat, +c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +bs0: Bls(), +bs1: Bls(), a: Grows(bs0, bs1), x: Out(r, bs1), y: Frs(c, bs1), g: @+c: Fl.Code -> @+d: Fl.Code -> @+bs: Bls() -> Frs(c, bs) -> Frs(d, bs) -> Frs(f(c, d), bs)) -> Out(Fa.Flat.or.of(r, c, f), bs0):
  match r:
    case Fa.Flat{+d, +bs, +u}:
      (i0, z) = x
      (h, j) = z
      +i = i0
      (grows.trans(bs0, bs1, bs, a, i), (K1.or.any(z => Frs(z, bs), c, d, f, Unit{}, g(c, d, bs, frs.up(c, bs1, bs, i, y), h)), j))

def or.is(r: Fa.Flat, next: Bls() -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, +bs0: Bls(), x: Out(r, bs0), k: @+bs: Bls() -> @+u: Nat -> @+e: Every(bs, bs) -> Out(next(bs, u), bs),
  g: @+c: Fl.Code -> @+d: Fl.Code -> @+bs: Bls() -> Frs(c, bs) -> Frs(d, bs) -> Frs(f(c, d), bs)) -> Out(Fa.Flat.or(r, next, f), bs0):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (i, y) = x
      (h, j) = y
      or.of.is(next(bs, u), c, f, bs0, bs, i, k(bs, u, j), h, g)

def block.is(r: Fa.Flat, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, +w: Fl.Way, +n: Nat, -next: Nt.Fn -> Bls() -> Nat -> Fa.Flat, +bs0: Bls(), x: Out(r, bs0),
  g: @+f: Nt.Fn -> @+c: Fl.Code -> @+bs: Bls() -> @+u: Nat -> @+e: Every(Con{Fl.Block{f, w, n, c}, bs}, Con{Fl.Block{f, w, n, c}, bs}) -> @+i: Grows(bs0, Con{Fl.Block{f, w, n, c}, bs}) -> Out(next(f, Con{Fl.Block{f, w, n, c}, bs}, u), bs0)) -> Out(Fa.Flat.block(r, Fa.Place{h, ns}, w, n, next), bs0):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (i, y) = x
      (z, j) = y
      +f = Nt.Home.fn(h, u)
      +b = {Fl.Block{f, w, n, c} : Fl.Block}
      g(f, c, bs, 1n+u, (frs.more(c, [b], bs, z), every.more(bs, [b], bs, j)), grows.trans(bs0, bs, Con{b, bs}, i, ([b], {==})))

def push.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: Bls() -> Nat -> Fa.Flat, +bs0: Bls(),
  x: @+as: List<&2, Fl.Atom> -> @+n: Nat -> Out(body(as, n), bs0), g: @+bs: Bls() -> @+u: Nat -> @+e: Every(bs, bs) -> Out(rest(bs, u), bs)) -> Out(Fa.Flat.push(r, Fa.Place{h, ns}, body, rest), bs0):
  match r:
    case Fa.Caps{+as, +env}:
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.is(body(env, n), h, ns, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), bs0, x(env, n),
        +f => +c0 => +bs => +u => +y => +gr => with.from(rest(Con{Fl.Block{f, Fl.Way.frame{}, n, c0}, bs}, u), c => Fl.Code.push{f, as, c}, bs0, Con{Fl.Block{f, Fl.Way.frame{}, n, c0}, bs}, gr, g(Con{Fl.Block{f, Fl.Way.frame{}, n, c0}, bs}, u, y),
          +c => +bs2 => +i => z => (has.up(Con{Fl.Block{f, Fl.Way.frame{}, n, c0}, bs}, bs2, f, List.length(&2, Fl.Atom, as), i, Inl{({==}, {==})}), z)))

def hold.is(as: List<&2, Fl.Atom>, +w: Fl.Val, -o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, +a: Bls(), +b: Bls(), +gr: Grows(a, b), g: @+x: Fl.Atom -> @+k: Nat -> Out(rest(x, k), b)) -> Out(Fa.Flat.hold(as, w, o, n, rest), a):
  match as:
    case Nil{}:
      out.from(rest(Fl.Atom.imm{w}, n), a, b, gr, g(Fl.Atom.imm{w}, n))
    case Con{_, _}:
      with.from(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, a, b, gr, g(Fl.Atom.loc{n}, 1n+n), +c => +bs2 => +i => z => z)

def clo.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: Bls() -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +bs0: Bls(),
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Out(body(as, k), bs0), g: @+bs: Bls() -> @+u: Nat -> @+e: Every(bs, bs) -> @+a: Fl.Atom -> @+k: Nat -> Out(rest(bs, u, a, k), bs)) ->
  Out(Fa.Flat.clo(r, Fa.Place{h, ns}, d, n, body, rest), bs0):
  match r:
    case Fa.Caps{+as, +env}:
      +k = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.is(body(env, k), h, ns, Fl.Way.fun{d}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)), bs0, x(env, k),
        +f => +c0 => +bs => +u => +y => +gr => hold.is(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(Con{Fl.Block{f, Fl.Way.fun{d}, k, c0}, bs}, u), bs0, Con{Fl.Block{f, Fl.Way.fun{d}, k, c0}, bs}, gr, g(Con{Fl.Block{f, Fl.Way.fun{d}, k, c0}, bs}, u, y)))

def exp.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: Bls() -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +bs0: Bls(),
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Out(body(as, k), bs0), g: @+bs: Bls() -> @+u: Nat -> @+e: Every(bs, bs) -> @+a: Fl.Atom -> @+k: Nat -> Out(rest(bs, u, a, k), bs)) ->
  Out(Fa.Flat.exp(r, Fa.Place{h, ns}, n, body, rest), bs0):
  match r:
    case Fa.Caps{+as, +env}:
      +k = List.length(&2, Fl.Atom, as)
      block.is(body(env, k), h, ns, Fl.Way.exp{}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)), bs0, x(env, k),
        +f => +c0 => +bs => +u => +y => +gr => hold.is(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(Con{Fl.Block{f, Fl.Way.exp{}, k, c0}, bs}, u), bs0, Con{Fl.Block{f, Fl.Way.exp{}, k, c0}, bs}, gr, g(Con{Fl.Block{f, Fl.Way.exp{}, k, c0}, bs}, u, y)))

def open.is(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, +bs: Bls(), g: @+a: Fa.Sym -> @+b: Fa.Sym -> @+k: Nat -> Out(body(a, b, k), bs)) -> Out(Fa.Flat.open(s, n, body), bs):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      g(a, b, n)
    case Fa.Sym.atom{a}:
      with.is(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, bs, g(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), +c => +bs2 => +i => z => z)

def split.if(b: Bool, -q: Bool, -a: Fl.Atom, -d: Fl.Code, -bs: Bls(), h: Frs(d, bs)) -> Frs(Fa.Split.code.if(b, q, a, d), bs):
  match b:
    case True{}:
      h
    case False{}:
      h

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, -bs: Bls(), g: @+a: Fl.Atom -> @+m: Nat -> Frs(go(a, m), bs),
  k: @w: (@+a: Fl.Atom -> @+m: Nat -> Frs(go(a, m), bs)) -> Frs(rest(go), bs)) -> Frs(Fa.Lit.or(x, n, go, rest), bs):
  match x:
    case Some{+v}:
      g(Fl.Atom.imm{v}, n)
    case None{}:
      k(g)

def lit.frs(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -bs: Bls(), g: @+a: Fl.Atom -> @+m: Nat -> Frs(go(a, m), bs)) -> Frs(Fa.Lit.code(v, n, go), bs):
  match v:
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n)
    case Cd.Val.tup{+q, +a, +b}:
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go,
        go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), bs, g,
        w => lit.frs(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), bs,
          +x => +n2 => lit.frs(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, bs, +y => +n3 => w(Fl.Atom.loc{n3}, 1n+n3))))
    case Cd.Val.rfl{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.opq{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.fun{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.exp{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.pap{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.nil{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)
    case Cd.Val.con{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n)

# the code that makes the list of the values as
def list.frs(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -bs: Bls(), g: @+a: Fl.Atom -> @+m: Nat -> Frs(go(a, m), bs)) -> Frs(Fa.Atoms.list(as, n, go), bs):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{+a, +rest}:
      list.frs(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, bs, +p => +m => g(Fl.Atom.loc{m}, 1n+m))

def call.frs(m: Maybe<&2, List<&2, Fl.Atom>>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat, -bs: Bls()) -> Frs(Fa.Call.code(m, k, as, n), bs):
  match m:
    case Some{+xs}:
      Unit{}
    case None{}:
      list.frs(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, bs, +p => +m => Unit{})

# Codes
# -----

def flat.is(c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Every(bs, bs)) -> Out(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, bs, u), bs):
  match c:
    case Cd.Code.ret{_}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.lit{+v}:
      (grows.refl(bs), (lit.frs(v, n, a => m => Fl.Code.ret{a}, bs, +a => +m => Unit{}), x))
    case Cd.Code.eval{_}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.app{_, _, _}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.apply{_, _, _}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.call{+k, +as}:
      +xs = Fa.Atoms.flat(env, as)
      (grows.refl(bs), (call.frs(Fa.Atoms.fit(Fa.Place.args(Fa.Place{h, ns}, k), xs), k, xs, n, bs), x))
    case Cd.Code.jump{_}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.min{_, _}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.stuck{}:
      (grows.refl(bs), (Unit{}, x))
    case Cd.Code.push{+f, +as, +d}:
      push.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), h, ns, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs2, u2), bs,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, x), +bs2 => +u2 => +y => flat.is(d, h, ns, env, n, bs2, u2, y))
    case Cd.Code.tup{+q, +a, +b, +d}:
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}, bs,
        flat.is(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, x), +c => +bs2 => +i => z => z)
    case Cd.Code.con{+a, +b, +d}:
      +env2 = Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)})
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, env2, 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}, bs, flat.is(d, h, ns, env2, 1n+n, bs, u, x), +c => +bs2 => +i => z => z)
    case Cd.Code.clo{+l, +f, +as, +d}:
      clo.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), h, ns, l, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), bs,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, x), +bs2 => +u2 => +y => +a => +n2 => flat.is(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, y))
    case Cd.Code.exp{+f, +as, +d}:
      exp.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), h, ns, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), bs,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, x), +bs2 => +u2 => +y => +a => +n2 => flat.is(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, y))
    case Cd.Code.pap{+k, +l, +a, +d}:
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, l), [Fa.Atom.flat(env, a)]}, d2}, bs,
        flat.is(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, x), +c => +bs2 => +i => z => z)
    case Cd.Code.more{+a, +c1, +c2}:
      +y = flat.is(c1, h, ns, env, n, bs, u, x)
      K1.more.any(r => Out(r, bs), Fa.Env.sym(env, a), z => Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}),
        y, flat.is(c2, h, ns, env, n, bs, u, x),
        or.is(Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}, bs, y,
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, n, bs2, u2, w), +ch => +cm => +bs2 => p => q => (p, q)))
    case Cd.Code.open{+a, +d}:
      open.is(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), bs,
        +s => +t => +n2 => flat.is(d, h, ns, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u, x))
    case Cd.Code.split{+q, +a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(2n, n, env), 2n+n, bs, u)
      K1.apart.any(z => Out(z, bs), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2)), (grows.refl(bs), (Unit{}, x)),
        with.is(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2), bs, flat.is(d, h, ns, Fa.Env.levels(2n, n, env), 2n+n, bs, u, x), +c => +bs2 => +i => z => split.if(Fa.Code.needs_pair(c, n, 8n), q, Fa.Atom.flat(env, a), c, bs2, z)))
    case Cd.Code.unpair{+a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(3n, n, env), 3n+n, bs, u)
      K1.apart.any(z => Out(z, bs), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}), (grows.refl(bs), (Unit{}, x)),
        with.is(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}, bs, flat.is(d, h, ns, Fa.Env.levels(3n, n, env), 3n+n, bs, u, x), +c => +bs2 => +i => z => z))
    case Cd.Code.data{+a, +d}:
      +y = flat.is(d, h, ns, env, n, bs, u, x)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      K1.test.any(z => Out(z, bs), Fa.Atom.flat(env, a), v => Fl.Val.is_data(v), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, (grows.refl(bs), (Unit{}, x)), y, with.is(r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, bs, y, +c => +bs2 => +i => z => z))
    case Cd.Code.rfl{+a, +d}:
      +y = flat.is(d, h, ns, env, n, bs, u, x)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      K1.test.any(z => Out(z, bs), Fa.Atom.flat(env, a), v => Fa.Val.is_rfl(v), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, (grows.refl(bs), (Unit{}, x)), y, with.is(r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, bs, y, +c => +bs2 => +i => z => z))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      +y = flat.is(c1, h, ns, env, n, bs, u, x)
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      K1.mat.any(z => Out(z, bs), Fa.Atom.flat(env, a), k, bs, u, z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), k, ch, cm}),
        (grows.refl(bs), (Unit{}, x)), y, flat.is(c2, h, ns, env, n, bs, u, x),
        or.is(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), k, ch, cm}, bs, y,
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, n, bs2, u2, w), +ch => +cm => +bs2 => p => q => (p, q)))
    case Cd.Code.case{+a, +k, +l, +c1, +c2}:
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u)
      K1.apart.any(z => Out(z, bs), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, ch, Fl.Code.stuck{}, cm}}), (grows.refl(bs), (Unit{}, x)),
        or.is(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, ch, Fl.Code.stuck{}, cm}},
          bs, flat.is(c1, h, ns, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u, x),
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, 1n+n, bs2, u2, w), +ch => +cm => +bs2 => p => q => (p, (Unit{}, q))))
    case Cd.Code.cut{+as, +d}:
      flat.is(d, h, ns, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u, x)

# Objects
# -------

def has.rev(bs: Bls(), +r: Bls(), +f: Nt.Fn, +n: Nat, h: Either<&2, &2, Has(bs, f, n), Has(r, f, n)>) -> Has(Fa.Blocks.rev(bs, r), f, n):
  match bs h:
    case Nil{} Inl{x}:
      Empty.absurd(Has(r, f, n), x)
    case Nil{} Inr{x}:
      x
    case Con{+b, +rest} Inl{Inl{x}}:
      has.rev(rest, Con{b, r}, f, n, Inr{Inl{x}})
    case Con{+b, +rest} Inl{Inr{x}}:
      has.rev(rest, Con{b, r}, f, n, Inl{x})
    case Con{+b, +rest} Inr{x}:
      has.rev(rest, Con{b, r}, f, n, Inr{Inr{x}})

def frs.rev(c: Fl.Code, +bs: Bls(), +r: Bls(), h: Frs(c, bs)) -> Frs(c, Fa.Blocks.rev(bs, r)):
  match c:
    case Fl.Code.open{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.split{_, _, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.unpair{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.pair{_, _, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.data{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.rfl{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.norm{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.op{_, +d}:
      frs.rev(d, bs, r, h)
    case Fl.Code.push{+f, +as, +d}:
      (i, j) = h
      (has.rev(bs, r, f, List.length(&2, Fl.Atom, as), Inl{i}), frs.rev(d, bs, r, j))
    case Fl.Code.mat{_, _, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.more{_, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.num{_, _, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.len{_, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.at{_, _, _, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      (i, j) = h
      (frs.rev(x, bs, r, i), frs.rev(y, bs, r, j))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      (i, k) = h
      (l, j) = k
      (frs.rev(x, bs, r, i), (frs.rev(o, bs, r, l), frs.rev(y, bs, r, j)))
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def every.rev(xs: Bls(), +bs: Bls(), +r: Bls(), h: Every(xs, bs)) -> Every(xs, Fa.Blocks.rev(bs, r)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (i, j) = h
      (frs.rev(c, bs, r, i), every.rev(rest, bs, r, j))

# the blocks xs turned, then ys
def rev.every(xs: Bls(), +ys: Bls(), +cs: Bls(), h: Every(xs, cs), g: Every(ys, cs)) -> Every(Fa.Blocks.rev(xs, ys), cs):
  match xs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      rev.every(rest, Con{Fl.Block{f, w, n, c}, ys}, cs, j, (i, g))

def app.every(xs: Bls(), +ys: Bls(), +cs: Bls(), h: Every(xs, cs), g: Every(ys, cs)) -> Every(List.append(&2, Fl.Block, xs, ys), cs):
  match xs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      (i, app.every(rest, ys, cs, j, g))

# the blocks of the code r, after its first one and those of then, whose frames have blocks among all of these
def blocks.are(r: Fa.Flat, +f: Nt.Fn, +n: Nat, +then: Bls(), h: Out(r, Nil{}), g: @+c: Fl.Code -> @+bs: Bls() -> Every(then, Con{Fl.Block{f, Fl.Way.run{}, n, c}, List.append(&2, Fl.Block, then, bs)})) ->
  Every(Fa.Flat.blocks(r, f, n, then), Fa.Flat.blocks(r, f, n, then)):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (_, y) = h
      (z, j) = y
      +new = Fa.Blocks.rev(bs, Nil{})
      +b = {Fl.Block{f, Fl.Way.run{}, n, c} : Fl.Block}
      (frs.more(c, Con{b, then}, new, frs.rev(c, bs, Nil{}, z)), app.every(then, new, Con{b, List.append(&2, Fl.Block, then, new)}, g(c, new), every.more(new, Con{b, then}, new, rev.every(bs, Nil{}, new, every.rev(bs, bs, Nil{}, j), Unit{}))))

def args.frs(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, -bs: Bls()) -> Frs(Fa.Args.code(k, ds, xs, n), bs):
  list.frs(Fa.Args.zip(ds, xs), n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, bs, +p => +m => Unit{})

def val.frs(last: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, -bs: Bls()) -> Frs(Fa.Val.code(last, k, i, all), bs):
  match last:
    case True{}:
      Unit{}
    case False{}:
      args.frs(k, all, Fa.Vals.atoms(i), 1n+i, bs)

def vals.are(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +cs: Bls()) -> Every(Fa.Vals.blocks(ds, k, i, all), cs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (val.frs(Fa.Bools.is_nil(rest), k, i, all, cs), vals.are(rest, k, 1n+i, all, cs))

# LAW: each frame of the plain blocks of a side has a block among them
def side(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> Every(Pl.Side.blocks(s, ns, ds, d), Pl.Side.blocks(s, ns, ds, d)):
  match s d:
    case Nt.Side.call{} Cd.Def.fun{+k, +m, +c}:
      +n = List.length(&2, Bool, ds)
      (args.frs(k, ds, Fa.Atoms.levels(n, 0n), n, [Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)}]), Unit{})
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      blocks.are(Fa.Code.flat(c, Fa.Place{h, ns}, env, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, flat.is(c, h, ns, env, 0n, Nil{}, 1n, Unit{}), +c => +bs => Unit{})
    case Nt.Side.value{} Cd.Def.fun{+k, +m, +c}:
      vals.are(ds, k, 0n, ds, Fa.Vals.blocks(ds, k, 0n, ds))
    case Nt.Side.value{} Cd.Def.run{+k, +c}:
      vals.are(ds, k, 0n, ds, Fa.Vals.blocks(ds, k, 0n, ds))
    case Nt.Side.tree{} Cd.Def.fun{+k, +m, +c}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.loc{0n}])
      blocks.are(Fa.Code.flat(c, Fa.Place{h, ns}, env, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
        flat.is(c, h, ns, env, 1n, Nil{}, 4n, Unit{}), +c => +bs => ((Inr{Inr{Inr{Inl{({==}, {==})}}}}, Unit{}), ((Inr{Inr{Inr{Inl{({==}, {==})}}}}, Unit{}), (Unit{}, Unit{}))))
    case Nt.Side.tree{} Cd.Def.run{+k, +c}:
      Unit{}

# LAW: the same for the blocks that start a program
def start(+u: Nat, +ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Every(Fa.Start.flat(u, ns, c), Fa.Start.flat(u, ns, c)):
  +env = Fa.Env.of([Fl.Atom.loc{0n}])
  blocks.are(Fa.Code.flat(c, Fa.Place{Nt.Home.rt{}, ns}, env, 1n, Nil{}, 1n+u), Nt.Fn.rt{u}, 1n, Nil{}, flat.is(c, Nt.Home.rt{}, ns, env, 1n, Nil{}, 1n+u, Unit{}), +c => +bs => Unit{})
