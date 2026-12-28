# flat: the plain code of a naive code asks for no more words than its cost
# =========================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Levels/impl.bend as Lv
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ./kit.bend as Fk
import ./cost.bend as C

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# Numbers
# -------

# b is at most what it is with a more
def le.more(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      K.le.refl(b)
    case 1n+(+p):
      K.le.succ(b, Nat.add(p, b), le.more(p, b))

def le.sum(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  K.le.trans(Nat.add(a, c), Nat.add(a, d), Nat.add(b, d), K.le.mono(a, c, d, g),
    %Equal.sym(Nat, Nat.add(a, d), Nat.add(d, a), K.add.comm(a, d)) : {Nat.is_le(_, Nat.add(b, d)) == True{} : Bool}
    %Equal.sym(Nat, Nat.add(b, d), Nat.add(d, b), K.add.comm(b, d)) : {Nat.is_le(Nat.add(d, a), _) == True{} : Bool}
    K.le.mono(d, a, b, h))

def max.l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.max(0n, b0))
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      max.r(p, q)

def max.le(a: Nat, b: Nat, m: Nat, h: {Nat.is_le(a, m) == True{} : Bool}, g: {Nat.is_le(b, m) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}:
  match a b m:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n+(+p) 1n+(+q) 1n+(+r):
      max.le(p, q, r, h, g)
    case 1n+(+p) 1n+(+q) 0n:
      K.ff({Nat.is_le(Nat.max(1n+p, 1n+q), 0n) == True{} : Bool}, h)

def max.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, c) == True{} : Bool}, g: {Nat.is_le(b, d) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), Nat.max(c, d)) == True{} : Bool}:
  max.le(a, b, Nat.max(c, d), K.le.trans(a, c, Nat.max(c, d), h, max.l(c, d)), K.le.trans(b, d, Nat.max(c, d), g, max.r(c, d)))

# What a result asks for
# ----------------------

# the blocks bs ask for at most most words each
def Lows(bs: List<&2, Fl.Block>, +most: Nat) -> Data:
  match bs:
    case Nil{}:
      Ok(True{})
    case Con{Fl.Block{_, _, _, c}, rest}:
      K.P2({Nat.is_le(Fl.Code.room(c), most) == True{} : Bool}, Lows(rest, most))

# the code of r asks for at most m words, and each block for at most most
def Rm(r: Fa.Flat, m: Nat, +most: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      K.P2({Nat.is_le(Fl.Code.room(c), m) == True{} : Bool}, Lows(bs, most))

# each code that a block of c has costs at most most words
def Under(c: Cd.Code, +most: Nat) -> Data:
  match c:
    case Cd.Code.push{+f, _, d}:
      K.P2({Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, K.P2(Under(f, most), Under(d, most)))
    case Cd.Code.clo{_, +f, _, d}:
      K.P2({Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, K.P2(Under(f, most), Under(d, most)))
    case Cd.Code.exp{+f, _, d}:
      K.P2({Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, K.P2(Under(f, most), Under(d, most)))
    case Cd.Code.tup{_, _, _, d}:
      Under(d, most)
    case Cd.Code.con{_, _, d}:
      Under(d, most)
    case Cd.Code.pap{_, _, _, d}:
      Under(d, most)
    case Cd.Code.open{_, d}:
      Under(d, most)
    case Cd.Code.split{_, _, d}:
      Under(d, most)
    case Cd.Code.unpair{_, d}:
      Under(d, most)
    case Cd.Code.data{_, d}:
      Under(d, most)
    case Cd.Code.rfl{_, d}:
      Under(d, most)
    case Cd.Code.cut{_, d}:
      Under(d, most)
    case Cd.Code.mat{_, _, h, m}:
      K.P2(Under(h, most), Under(m, most))
    case Cd.Code.case{_, _, _, h, m}:
      K.P2(Under(h, most), Under(m, most))
    case Cd.Code.more{_, h, m}:
      K.P2(Under(h, most), Under(m, most))
    case _:
      Ok(True{})

# The parts of Code.flat
# ----------------------

def with.rm(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -m: Nat, +n: Nat, -most: Nat, x: Rm(r, m, most), g: @+c: Fl.Code -> {Nat.is_le(Fl.Code.room(c), m) == True{} : Bool} -> {Nat.is_le(Fl.Code.room(f(c)), n) == True{} : Bool}) -> Rm(Fa.Flat.with(r, f), n, most):
  match r:
    case Fa.Flat{+c, _, _}:
      (h, i) = x
      (Fk.with.any(z => {Nat.is_le(Fl.Code.room(z), n) == True{} : Bool}, c, f, K.le.of_zero(n), g(c, h)), i)

def or.of.rm(r: Fa.Flat, +c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -m1: Nat, -m2: Nat, +n: Nat, -most: Nat, x: Rm(r, m2, most), h: {Nat.is_le(Fl.Code.room(c), m1) == True{} : Bool},
  g: @+c: Fl.Code -> @+d: Fl.Code -> {Nat.is_le(Fl.Code.room(c), m1) == True{} : Bool} -> {Nat.is_le(Fl.Code.room(d), m2) == True{} : Bool} -> {Nat.is_le(Fl.Code.room(f(c, d)), n) == True{} : Bool}) -> Rm(Fa.Flat.or.of(r, c, f), n, most):
  match r:
    case Fa.Flat{+d, _, _}:
      (i, j) = x
      (Fk.or.any(z => {Nat.is_le(Fl.Code.room(z), n) == True{} : Bool}, c, d, f, K.le.of_zero(n), g(c, d, h, i)), j)

def or.rm(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -m1: Nat, -m2: Nat, +n: Nat, -most: Nat, x: Rm(r, m1, most),
  k: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Lows(bs, most) -> Rm(next(bs, u), m2, most), g: @+c: Fl.Code -> @+d: Fl.Code -> {Nat.is_le(Fl.Code.room(c), m1) == True{} : Bool} -> {Nat.is_le(Fl.Code.room(d), m2) == True{} : Bool} -> {Nat.is_le(Fl.Code.room(f(c, d)), n) == True{} : Bool}) -> Rm(Fa.Flat.or(r, next, f), n, most):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      or.of.rm(next(bs, u), c, f, m1, m2, n, most, k(bs, u, i), h, g)

def block.rm(r: Fa.Flat, +o: Fa.Place, w: Fl.Way, k: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, +m: Nat, -n: Nat, +most: Nat, x: Rm(r, m, most), y: {Nat.is_le(m, most) == True{} : Bool},
  g: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> Lows(bs, most) -> Rm(next(f, bs, u), n, most)) -> Rm(Fa.Flat.block(r, o, w, k, next), n, most):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      g(Fa.Place.fn(o, u), Con{Fl.Block{Fa.Place.fn(o, u), w, k, c}, bs}, 1n+u, (K.le.trans(Fl.Code.room(c), m, most, h, y), i))

# how many atoms a block captures
def Caps.few(r: Fa.Caps, k: Nat) -> Data:
  match r:
    case Fa.Caps{as, _}:
      {Nat.is_le(List.length(&2, Fl.Atom, as), k) == True{} : Bool}

def known.few(r: Fa.Caps, -a: Fl.Atom, +k: Nat, h: Caps.few(r, k)) -> Caps.few(Fa.Caps.known(a, r), 1n+k):
  match r:
    case Fa.Caps{+as, _}:
      K.le.succ(List.length(&2, Fl.Atom, as), k, h)

def con.few(r: Fa.Caps, -a: Fl.Atom, -l: Fl.Atom, -k: Nat, h: Caps.few(r, k)) -> Caps.few(Fa.Caps.con(a, l, r), 1n+k):
  match r:
    case Fa.Caps{_, _}:
      h

def caps.few(as: List<&2, Fl.Atom>, +i: Nat, +last: List<&2, Fl.Atom>) -> Caps.few(Fa.Caps.of(as, i, last), List.length(&2, Fl.Atom, as)):
  match as:
    case Nil{}:
      {==}
    case Con{Fl.Atom.imm{+v}, +rest}:
      known.few(Fa.Caps.of(rest, i, last), Fl.Atom.imm{v}, List.length(&2, Fl.Atom, rest), caps.few(rest, i, last))
    case Con{Fl.Atom.loc{+j}, +rest}:
      con.few(Fa.Caps.of(rest, 1n+i, last), Fl.Atom.loc{j}, Fl.Atom.loc{i}, List.length(&2, Fl.Atom, rest), caps.few(rest, 1n+i, last))

def atoms.length(-env: Fa.Env(), as: List<&2, Cd.Atom>) -> {List.length(&2, Fl.Atom, Fa.Atoms.flat(env, as)) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Atom, Fa.Atoms.flat(env, rest)), List.length(&2, Cd.Atom, rest), atoms.length(env, rest))

# a block captures no more than the naive code does
def caps.of(+env: Fa.Env(), +as: List<&2, Cd.Atom>, +i: Nat, +last: List<&2, Fl.Atom>) -> Caps.few(Fa.Caps.of(Fa.Atoms.flat(env, as), i, last), List.length(&2, Cd.Atom, as)):
  %atoms.length(env, as) : Caps.few(Fa.Caps.of(Fa.Atoms.flat(env, as), i, last), _)
  caps.few(Fa.Atoms.flat(env, as), i, last)

def up(r: Fa.Flat, +m: Nat, +n: Nat, -most: Nat, x: Rm(r, m, most), h: {Nat.is_le(m, n) == True{} : Bool}) -> Rm(r, n, most):
  match r:
    case Fa.Flat{+c, _, _}:
      (i, j) = x
      (K.le.trans(Fl.Code.room(c), m, n, i, h), j)

def push.rm(r: Fa.Caps, +o: Fa.Place, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, +k: Nat, +mf: Nat, +m: Nat, +most: Nat, h: Caps.few(r, k), y: {Nat.is_le(mf, most) == True{} : Bool},
  x: @+as: List<&2, Fl.Atom> -> @+n: Nat -> Rm(body(as, n), mf, most), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Lows(bs, most) -> Rm(rest(bs, u), m, most)) -> Rm(Fa.Flat.push(r, o, body, rest), Nat.add(2n+k, m), most):
  match r:
    case Fa.Caps{+as, +env}:
      +i = h
      +j = List.length(&2, Fl.Atom, as)
      +n = Nat.add(1n, j)
      block.rm(body(env, n), o, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), mf, Nat.add(2n+k, m), most, x(env, n), y,
        +f => +bs => +u => z => with.rm(rest(bs, u), c => Fl.Code.push{f, as, c}, m, Nat.add(2n+k, m), most, g(bs, u, z), +c => w => le.sum(2n+j, 2n+k, Fl.Code.room(c), m, i, w)))

def hold.rm(as: List<&2, Fl.Atom>, +w: Fl.Val, +op: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, +k: Nat, +m: Nat, -most: Nat, h: {Nat.is_le(Fl.Op.room(op), k) == True{} : Bool},
  g: @+a: Fl.Atom -> @+i: Nat -> Rm(rest(a, i), m, most)) -> Rm(Fa.Flat.hold(as, w, op, n, rest), Nat.add(k, m), most):
  match as:
    case Nil{}:
      up(rest(Fl.Atom.imm{w}, n), m, Nat.add(k, m), most, g(Fl.Atom.imm{w}, n), le.more(k, m))
    case Con{_, _}:
      with.rm(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{op, c}, m, Nat.add(k, m), most, g(Fl.Atom.loc{n}, 1n+n), +c => w => le.sum(Fl.Op.room(op), k, Fl.Code.room(c), m, h, w))

def clo.rm(r: Fa.Caps, +o: Fa.Place, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +k: Nat, +mf: Nat, +m: Nat, +most: Nat, h: Caps.few(r, k), y: {Nat.is_le(mf, most) == True{} : Bool},
  x: @+as: List<&2, Fl.Atom> -> @+i: Nat -> Rm(body(as, i), mf, most), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Lows(bs, most) -> @+a: Fl.Atom -> @+i: Nat -> Rm(rest(bs, u, a, i), m, most)) ->
  Rm(Fa.Flat.clo(r, o, d, n, body, rest), Nat.add(1n+k, m), most):
  match r:
    case Fa.Caps{+as, +env}:
      +i = h
      +j = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.rm(body(env, j), o, Fl.Way.fun{d}, j, +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)), mf, Nat.add(1n+k, m), most, x(env, j), y,
        +f => +bs => +u => z => hold.rm(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u), 1n+k, m, most, i, g(bs, u, z)))

def exp.rm(r: Fa.Caps, +o: Fa.Place, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, +k: Nat, +mf: Nat, +m: Nat, +most: Nat, h: Caps.few(r, k), y: {Nat.is_le(mf, most) == True{} : Bool},
  x: @+as: List<&2, Fl.Atom> -> @+i: Nat -> Rm(body(as, i), mf, most), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Lows(bs, most) -> @+a: Fl.Atom -> @+i: Nat -> Rm(rest(bs, u, a, i), m, most)) ->
  Rm(Fa.Flat.exp(r, o, n, body, rest), Nat.add(1n+k, m), most):
  match r:
    case Fa.Caps{+as, +env}:
      +i = h
      +j = List.length(&2, Fl.Atom, as)
      block.rm(body(env, j), o, Fl.Way.exp{}, j, +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)), mf, Nat.add(1n+k, m), most, x(env, j), y,
        +f => +bs => +u => z => hold.rm(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u), 1n+k, m, most, i, g(bs, u, z)))

def open.rm(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, +m: Nat, -most: Nat, g: @+a: Fa.Sym -> @+b: Fa.Sym -> @+k: Nat -> Rm(body(a, b, k), m, most)) -> Rm(Fa.Flat.open(s, n, body), m, most):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      g(a, b, n)
    case Fa.Sym.atom{a}:
      with.rm(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, m, m, most, g(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), +c => w => w)

# Constants and calls
# -------------------

# two components, and a pair of two words
def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

def add.two(+a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add.succ(a, 1n+b), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)))

def two.words(+a: Nat, +b: Nat, +m: Nat) -> {Nat.add(Nat.double(a), Nat.add(Nat.double(b), 2n+m)) == Nat.add(Nat.double(1n+Nat.add(a, b)), m) : Nat}:
  +x = Nat.double(a)
  +y = Nat.double(b)
  Equal.trans(Nat, Nat.add(x, Nat.add(y, 2n+m)), Nat.add(x, 2n+Nat.add(y, m)), 2n+Nat.add(Nat.double(Nat.add(a, b)), m), Equal.cong(Nat, Nat, n => Nat.add(x, n), Nat.add(y, 2n+m), 2n+Nat.add(y, m), add.two(y, m)),
    Equal.trans(Nat, Nat.add(x, 2n+Nat.add(y, m)), 2n+Nat.add(x, Nat.add(y, m)), 2n+Nat.add(Nat.double(Nat.add(a, b)), m), add.two(x, Nat.add(y, m)),
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(x, y), double.add(a, b)) : {2n+Nat.add(x, Nat.add(y, m)) == 2n+Nat.add(_, m) : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(x, Nat.add(y, m)), Nat.add(Nat.add(x, y), m), Equal.sym(Nat, Nat.add(Nat.add(x, y), m), Nat.add(x, Nat.add(y, m)), K.add.assoc(x, y, m)))))

# the words for the constant v, when the code that gets it asks for m
def Lit.or(x: Maybe<&2, Fl.Val>, m: Nat, rest: Unit -> Nat) -> Nat:
  match x:
    case Some{_}:
      m
    case None{}:
      rest(Unit{})

def Lit.words(v: Cd.Val, +m: Nat) -> Nat:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      Lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), m, u => Lit.words(a, Lit.words(b, 2n+m)))
    case _:
      m

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, -m: Nat, -r: Unit -> Nat, g: @+a: Fl.Atom -> @+i: Nat -> {Fl.Code.room(go(a, i)) == m : Nat},
  h: @w: (@+a: Fl.Atom -> @+i: Nat -> {Fl.Code.room(go(a, i)) == m : Nat}) -> {Fl.Code.room(rest(go)) == r(Unit{}) : Nat}) -> {Fl.Code.room(Fa.Lit.or(x, n, go, rest)) == Lit.or(x, m, r) : Nat}:
  match x:
    case Some{+v}:
      g(Fl.Atom.imm{v}, n)
    case None{}:
      h(g)

def lit.room(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -m: Nat, g: @+a: Fl.Atom -> @+i: Nat -> {Fl.Code.room(go(a, i)) == m : Nat}) -> {Fl.Code.room(Fa.Lit.code(v, n, go)) == Lit.words(v, m) : Nat}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go, go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), m, u => Lit.words(a, Lit.words(b, 2n+m)), g,
        w => lit.room(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), Lit.words(b, 2n+m),
          +x => +n2 => lit.room(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, 2n+m,
            +y => +n3 => Equal.cong(Nat, Nat, i => 2n+i, Fl.Code.room(go(Fl.Atom.loc{n3}, 1n+n3)), m, w(Fl.Atom.loc{n3}, 1n+n3)))))
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n)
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

def lit.pick(x: Maybe<&2, Fl.Val>, -m: Nat, -r: Unit -> Nat, -n: Nat, h: {Nat.is_le(m, n) == True{} : Bool}, g: {Nat.is_le(r(Unit{}), n) == True{} : Bool}) -> {Nat.is_le(Lit.or(x, m, r), n) == True{} : Bool}:
  match x:
    case Some{_}:
      h
    case None{}:
      g

# two words for each pair
def lit.le(v: Cd.Val, +m: Nat) -> {Nat.is_le(Lit.words(v, m), Nat.add(Nat.double(C.Val.pairs(v)), m)) == True{} : Bool}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      +pa = Nat.double(C.Val.pairs(a))
      +pb = Nat.double(C.Val.pairs(b))
      +w = Lit.words(b, 2n+m)
      lit.pick(Fc.Lit.number(Cd.Val.tup{q, a, b}), m, u => Lit.words(a, w), Nat.add(Nat.double(1n+Nat.add(C.Val.pairs(a), C.Val.pairs(b))), m), le.more(Nat.double(1n+Nat.add(C.Val.pairs(a), C.Val.pairs(b))), m),
        %two.words(C.Val.pairs(a), C.Val.pairs(b), m) : {Nat.is_le(Lit.words(a, w), _) == True{} : Bool}
        K.le.trans(Lit.words(a, w), Nat.add(pa, w), Nat.add(pa, Nat.add(pb, 2n+m)), lit.le(a, w), K.le.mono(pa, w, Nat.add(pb, 2n+m), lit.le(b, 2n+m))))
    case Cd.Val.lab{_}:
      K.le.refl(m)
    case Cd.Val.rfl{}:
      K.le.refl(m)
    case Cd.Val.opq{}:
      K.le.refl(m)
    case Cd.Val.fun{_, _, _}:
      K.le.refl(m)
    case Cd.Val.exp{_, _}:
      K.le.refl(m)
    case Cd.Val.pap{_, _, _}:
      K.le.refl(m)
    case Cd.Val.nil{}:
      K.le.refl(m)
    case Cd.Val.con{_, _}:
      K.le.refl(m)

# two words for each element of a list
def list.room(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, +m: Nat, g: @+a: Fl.Atom -> @+i: Nat -> {Fl.Code.room(go(a, i)) == m : Nat}) -> {Fl.Code.room(Fa.Atoms.list(as, n, go)) == Nat.add(Nat.double(List.length(&2, Fl.Atom, as)), m) : Nat}:
  match as:
    case Nil{}:
      g(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{+a, +rest}:
      +k = Nat.double(List.length(&2, Fl.Atom, rest))
      Equal.trans(Nat, Fl.Code.room(Fa.Atoms.list(rest, n, p => +i => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{i}, 1n+i)})), Nat.add(k, 2n+m), 2n+Nat.add(k, m),
        list.room(rest, n, p => +i => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{i}, 1n+i)}, 2n+m, +p => +i => Equal.cong(Nat, Nat, j => 2n+j, Fl.Code.room(go(Fl.Atom.loc{i}, 1n+i)), m, g(Fl.Atom.loc{i}, 1n+i))),
        Equal.trans(Nat, Nat.add(k, 2n+m), 1n+Nat.add(k, 1n+m), 2n+Nat.add(k, m), K.add.succ(k, 1n+m), Equal.cong(Nat, Nat, j => 1n+j, Nat.add(k, 1n+m), 1n+Nat.add(k, m), K.add.succ(k, m))))

def call.rm(xs: Maybe<&2, List<&2, Fl.Atom>>, -k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat) -> {Nat.is_le(Fl.Code.room(Fa.Call.code(xs, k, as, n)), Nat.double(List.length(&2, Fl.Atom, as))) == True{} : Bool}:
  match xs:
    case Some{_}:
      K.le.of_zero(Nat.double(List.length(&2, Fl.Atom, as)))
    case None{}:
      +d = Nat.double(List.length(&2, Fl.Atom, as))
      %Equal.sym(Nat, Fl.Code.room(Fa.Atoms.list(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]})), Nat.add(d, 0n), list.room(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, 0n, +p => +m => {==})) : {Nat.is_le(_, d) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(d, 0n), d, K.add.zero(d)) : {Nat.is_le(_, d) == True{} : Bool}
      K.le.refl(d)

# Stored pairs
# ------------

def Code.is_stuck(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.stuck{}:
      True{}
    case _:
      False{}

# c is stuck, or it takes the level m as a pair
def Needs(+c: Fl.Code, +m: Nat, +n: Nat) -> Data:
  Ok(Bool.or(Code.is_stuck(c), Fa.Code.needs_pair(c, m, n)))

def Flat.needs(r: Fa.Flat, +m: Nat, +n: Nat) -> Data:
  match r:
    case Fa.Flat{c, _, _}:
      Needs(c, m, n)

# a split of a stored pair asks for nothing
def saved(b: Bool, -q: Bool, -a: Fl.Atom, -d: Fl.Code, -k: Nat, h: Ok(b), w: {Nat.is_le(Fl.Code.room(d), k) == True{} : Bool}) -> {Nat.is_le(Fl.Code.room(Fa.Split.code.if(b, q, a, d)), k) == True{} : Bool}:
  match b:
    case True{}:
      w
    case False{}:
      K.ff({Nat.is_le(Fl.Code.room(Fa.Split.code.if(b, q, a, d)), k) == True{} : Bool}, h)

def three(x1: Fl.Atom, y1: Fl.Atom, x2: Fl.Atom, y2: Fl.Atom, x3: Fl.Atom, y3: Fl.Atom, c: Fl.Code) -> Fl.Code:
  Fl.Code.op{Fl.Op.con{x1, y1}, Fl.Code.op{Fl.Op.con{x2, y2}, Fl.Code.op{Fl.Op.con{x3, y3}, c}}}

# a split of a, three lists, and a code c that needs a pair
def twin.code(c: Fl.Code, +q: Bool, +a: Fl.Atom, +m: Nat, +x1: Fl.Atom, +y1: Fl.Atom, +x2: Fl.Atom, +y2: Fl.Atom, +x3: Fl.Atom, +y3: Fl.Atom, +k: Nat, h: Needs(c, m, 5n), w: {Nat.is_le(Fl.Code.room(c), k) == True{} : Bool}) ->
  {Nat.is_le(Fl.Code.room(Fa.Code.with(Fa.Code.with(Fa.Code.with(Fa.Code.with(c, d => Fl.Code.op{Fl.Op.con{x3, y3}, d}), d => Fl.Code.op{Fl.Op.con{x2, y2}, d}), d => Fl.Code.op{Fl.Op.con{x1, y1}, d}), d => Fa.Split.code(q, a, m, d))), Nat.add(6n, k)) == True{} : Bool}:
  match c:
    case Fl.Code.stuck{}:
      K.le.of_zero(6n+k)
    case Fl.Code.op{+zo, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.op{zo, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.op{zo, zc}), 6n+k, h, w)
    case Fl.Code.push{+zf, +zas, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.push{zf, zas, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.push{zf, zas, zc}), 6n+k, h, w)
    case Fl.Code.open{+za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.open{za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.open{za, zc}), 6n+k, h, w)
    case Fl.Code.split{+zd, +za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.split{zd, za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.split{zd, za, zc}), 6n+k, h, w)
    case Fl.Code.unpair{+za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.unpair{za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.unpair{za, zc}), 6n+k, h, w)
    case Fl.Code.pair{+zd, +za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.pair{zd, za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.pair{zd, za, zc}), 6n+k, h, w)
    case Fl.Code.data{+za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.data{za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.data{za, zc}), 6n+k, h, w)
    case Fl.Code.rfl{+za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.rfl{za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.rfl{za, zc}), 6n+k, h, w)
    case Fl.Code.mat{+za, +zk, +zh, +zm}:
      saved(Fa.Code.needs_pair(Fl.Code.mat{za, zk, zh, zm}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.mat{za, zk, zh, zm}), 6n+k, h, w)
    case Fl.Code.norm{+za, +zc}:
      saved(Fa.Code.needs_pair(Fl.Code.norm{za, zc}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.norm{za, zc}), 6n+k, h, w)
    case Fl.Code.arm{+za, +zk, +zn, +zh, +zo, +zm}:
      saved(Fa.Code.needs_pair(Fl.Code.arm{za, zk, zn, zh, zo, zm}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.arm{za, zk, zn, zh, zo, zm}), 6n+k, h, w)
    case Fl.Code.more{+za, +zh, +zm}:
      saved(Fa.Code.needs_pair(Fl.Code.more{za, zh, zm}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.more{za, zh, zm}), 6n+k, h, w)
    case Fl.Code.num{+zt, +za, +zh, +zm}:
      saved(Fa.Code.needs_pair(Fl.Code.num{zt, za, zh, zm}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.num{zt, za, zh, zm}), 6n+k, h, w)
    case Fl.Code.test{+zr, +za, +zb, +zh, +zm}:
      saved(Fa.Code.needs_pair(Fl.Code.test{zr, za, zb, zh, zm}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.test{zr, za, zb, zh, zm}), 6n+k, h, w)
    case Fl.Code.len{+za, +zx, +zy}:
      saved(Fa.Code.needs_pair(Fl.Code.len{za, zx, zy}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.len{za, zx, zy}), 6n+k, h, w)
    case Fl.Code.at{+za, +zv, +zi, +zx, +zy}:
      saved(Fa.Code.needs_pair(Fl.Code.at{za, zv, zi, zx, zy}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.at{za, zv, zi, zx, zy}), 6n+k, h, w)
    case Fl.Code.put{+za, +zv, +zi, +zw, +zx, +zy}:
      saved(Fa.Code.needs_pair(Fl.Code.put{za, zv, zi, zw, zx, zy}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.put{za, zv, zi, zw, zx, zy}), 6n+k, h, w)
    case Fl.Code.ret{+za}:
      saved(Fa.Code.needs_pair(Fl.Code.ret{za}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.ret{za}), 6n+k, h, w)
    case Fl.Code.eval{+za}:
      saved(Fa.Code.needs_pair(Fl.Code.eval{za}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.eval{za}), 6n+k, h, w)
    case Fl.Code.app{+zd, +zf, +zx}:
      saved(Fa.Code.needs_pair(Fl.Code.app{zd, zf, zx}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.app{zd, zf, zx}), 6n+k, h, w)
    case Fl.Code.apply{+zt, +zf, +zp}:
      saved(Fa.Code.needs_pair(Fl.Code.apply{zt, zf, zp}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.apply{zt, zf, zp}), 6n+k, h, w)
    case Fl.Code.jump{+zf, +zas}:
      saved(Fa.Code.needs_pair(Fl.Code.jump{zf, zas}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.jump{zf, zas}), 6n+k, h, w)
    case Fl.Code.min{+za, +zb}:
      saved(Fa.Code.needs_pair(Fl.Code.min{za, zb}, m, 5n), q, a, three(x1, y1, x2, y2, x3, y3, Fl.Code.min{za, zb}), 6n+k, h, w)

def twin.flat(r: Fa.Flat, +q: Bool, +a: Fl.Atom, +m: Nat, +x1: Fl.Atom, +y1: Fl.Atom, +x2: Fl.Atom, +y2: Fl.Atom, +x3: Fl.Atom, +y3: Fl.Atom, +k: Nat, -most: Nat, h: Flat.needs(r, m, 5n), w: Rm(r, k, most)) ->
  Rm(Fa.Flat.with(Fa.Flat.with(Fa.Flat.with(Fa.Flat.with(r, d => Fl.Code.op{Fl.Op.con{x3, y3}, d}), d => Fl.Code.op{Fl.Op.con{x2, y2}, d}), d => Fl.Code.op{Fl.Op.con{x1, y1}, d}), d => Fa.Split.code(q, a, m, d)), Nat.add(6n, k), most):
  match r:
    case Fa.Flat{+c, _, _}:
      (i, j) = w
      (twin.code(c, q, a, m, x1, y1, x2, y2, x3, y3, k, h, i), j)

# Codes that need a pair
# ----------------------

def with.needs(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -m: Nat, -n: Nat, g: @+c: Fl.Code -> Needs(f(c), m, n)) -> Flat.needs(Fa.Flat.with(r, f), m, n):
  match r:
    case Fa.Flat{+c, _, _}:
      Fk.with.any(z => Needs(z, m, n), c, f, {==}, g(c))

def or.of.needs(r: Fa.Flat, +c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -m: Nat, -n: Nat, g: @+c: Fl.Code -> @+d: Fl.Code -> Needs(f(c, d), m, n)) -> Flat.needs(Fa.Flat.or.of(r, c, f), m, n):
  match r:
    case Fa.Flat{+d, _, _}:
      Fk.or.any(z => Needs(z, m, n), c, d, f, {==}, g(c, d))

def or.needs(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -m: Nat, -n: Nat, g: @+c: Fl.Code -> @+d: Fl.Code -> Needs(f(c, d), m, n)) -> Flat.needs(Fa.Flat.or(r, next, f), m, n):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      or.of.needs(next(bs, u), c, f, m, n, g)

def split.needs(b: Bool, -q: Bool, +m: Nat, -d: Fl.Code) -> Needs(Fa.Split.code.if(b, q, Fl.Atom.loc{m}, d), m, 5n):
  match b:
    case True{}:
      K.eq.refl(m)
    case False{}:
      K.eq.refl(m)

def near(a: Fa.Sym, b: Fa.Sym, c: Fa.Sym) -> Fa.Env():
  Fa.Env.push(Fa.Env.push(Fa.Env.push(Lv.Levels.none(Fa.Sym), a), b), c)

def loc(m: Nat) -> Fa.Sym:
  Fa.Sym.atom{Fl.Atom.loc{m}}

# the code d, with the level m as its value 3
def takes.needs(d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +a: Fa.Sym, +b: Fa.Sym, +c: Fa.Sym, +m: Nat, +t: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, e: Ok(C.Code.takes(d))) ->
  Flat.needs(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n):
  match d:
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.split{+q, Cd.Atom.loc{3n}, +d2}:
      with.needs(Fa.Code.flat(d2, Fa.Place{h, ns}, Fa.Env.levels(2n, n, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t)), 2n+n, bs, u), d3 => Fa.Split.code(q, Fl.Atom.loc{m}, n, d3), m, 5n, +c2 => split.needs(Fa.Code.needs_pair(c2, n, 8n), q, m, c2))
    case Cd.Code.unpair{Cd.Atom.loc{3n}, +d2}:
      with.needs(Fa.Code.flat(d2, Fa.Place{h, ns}, Fa.Env.levels(3n, n, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t)), 3n+n, bs, u), d3 => Fl.Code.unpair{Fl.Atom.loc{m}, d3}, m, 5n, +c2 => K.eq.refl(m))
    case Cd.Code.case{Cd.Atom.loc{3n}, +k, +l, +d2, +d3}:
      or.needs(Fa.Code.flat(d2, Fa.Place{h, ns}, Fa.Env.levels(l, 1n+n, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t)), Nat.add(l, 1n+n), bs, u), bs2 => u2 => Fa.Code.flat(d3, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{Fl.Atom.loc{m}, Fl.Code.arm{Fl.Atom.loc{n}, k, l, ch, Fl.Code.stuck{}, cm}}, m, 5n, +ch => +cm => K.eq.refl(m))
    case Cd.Code.split{+q, Cd.Atom.lab{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.lab{g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.lab{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.lab{g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.lab{+g}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.lab{g}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.rfl{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.rfl{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.rfl{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.rfl{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.rfl{}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.rfl{}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.opq{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.opq{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.opq{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.opq{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.opq{}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.opq{}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.nil{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.nil{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.nil{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.nil{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.nil{}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.nil{}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.glo{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.glo{g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.glo{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.glo{g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.glo{+g}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.glo{g}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.bad{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.bad{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.bad{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.bad{}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.bad{}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.bad{}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.loc{0n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.loc{0n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.loc{0n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.loc{0n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.loc{0n}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.loc{0n}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.loc{1n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.loc{1n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.loc{1n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.loc{1n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.loc{1n}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.loc{1n}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.loc{2n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.loc{2n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.loc{2n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.loc{2n}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.loc{2n}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.loc{2n}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.split{+q, Cd.Atom.loc{4n+(+g)}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.loc{4n+g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{Cd.Atom.loc{4n+(+g)}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{Cd.Atom.loc{4n+g}, d2}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.case{Cd.Atom.loc{4n+(+g)}, +k, +l, +d2, +d3}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{Cd.Atom.loc{4n+g}, k, l, d2, d3}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.ret{+za}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.ret{za}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.lit{+zv}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.lit{zv}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.eval{+za}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.eval{za}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.app{+zd, +zf, +zx}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.app{zd, zf, zx}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.apply{+zt, +zf, +zp}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.apply{zt, zf, zp}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.call{+zk, +zas}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.call{zk, zas}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.jump{+zk}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.jump{zk}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.push{+zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.push{zf, zas, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.tup{+zq, +za, +zb, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.tup{zq, za, zb, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.con{+za, +zb, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.con{za, zb, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.clo{+zd, +zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.clo{zd, zf, zas, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.exp{+zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.exp{zf, zas, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.pap{+zk, +zd, +za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.pap{zk, zd, za, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.open{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{za, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.data{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.data{za, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.mat{+za, +zk, +zh, +zm}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.mat{za, zk, zh, zm}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.rfl{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.rfl{za, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.min{+za, +zb}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.min{za, zb}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.cut{+zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.cut{zas, zc}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)
    case Cd.Code.more{+za, +zh, +zm}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.more{za, zh, zm}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(a, b, c), loc(m)), t), n, bs, u), m, 5n), e)

# the code d, with the level m as the head of its value 1
def front.needs(d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +a: Fa.Sym, +i: Nat, +m: Nat, +t: Fa.Sym, +c: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, e: Ok(C.Code.is_front(d))) ->
  Flat.needs(Fa.Code.flat(d, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n):
  match d:
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.open{Cd.Atom.loc{1n}, +d2}:
      takes.needs(d2, h, ns, a, Fa.Sym.list{i, loc(m), t}, c, m, t, n, bs, u, e)
    case Cd.Code.open{Cd.Atom.lab{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.lab{g}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.rfl{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.rfl{}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.opq{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.opq{}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.nil{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.nil{}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.glo{+g}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.glo{g}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.bad{}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.bad{}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.loc{0n}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.loc{0n}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.open{Cd.Atom.loc{2n+(+g)}, +d2}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.open{Cd.Atom.loc{2n+g}, d2}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.ret{+za}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.ret{za}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.lit{+zv}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.lit{zv}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.eval{+za}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.eval{za}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.app{+zd, +zf, +zx}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.app{zd, zf, zx}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.apply{+zt, +zf, +zp}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.apply{zt, zf, zp}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.call{+zk, +zas}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.call{zk, zas}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.jump{+zk}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.jump{zk}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.push{+zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.push{zf, zas, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.tup{+zq, +za, +zb, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.tup{zq, za, zb, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.con{+za, +zb, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.con{za, zb, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.clo{+zd, +zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.clo{zd, zf, zas, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.exp{+zf, +zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.exp{zf, zas, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.pap{+zk, +zd, +za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.pap{zk, zd, za, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.split{+zd, +za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.split{zd, za, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.unpair{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.unpair{za, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.data{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.data{za, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.mat{+za, +zk, +zh, +zm}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.mat{za, zk, zh, zm}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.case{+za, +zk, +zn, +zh, +zm}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.case{za, zk, zn, zh, zm}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.rfl{+za, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.rfl{za, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.min{+za, +zb}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.min{za, zb}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.cut{+zas, +zc}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.cut{zas, zc}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)
    case Cd.Code.more{+za, +zh, +zm}:
      K.ff(Flat.needs(Fa.Code.flat(Cd.Code.more{za, zh, zm}, Fa.Place{h, ns}, near(a, Fa.Sym.list{i, loc(m), t}, c), n, bs, u), m, 5n), e)

# A split, three lists and a cut
# ------------------------------

# the code of a cut of the values x, y and z, then d
def Cut(x: Cd.Atom, y: Cd.Atom, z: Cd.Atom, d: Cd.Code) -> Cd.Code:
  Cd.Code.cut{[x, y, z], d}

def split.le(b: Bool, -q: Bool, -a: Fl.Atom, +d: Fl.Code, +k: Nat, h: {Nat.is_le(Fl.Code.room(d), k) == True{} : Bool}) -> {Nat.is_le(Fl.Code.room(Fa.Split.code.if(b, q, a, d)), Nat.add(32n, k)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.trans(Fl.Code.room(d), k, Nat.add(32n, k), h, le.more(32n, k))
    case False{}:
      h

def split3.rm(+q: Bool, +a3: Cd.Atom, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +a5: Cd.Atom, +a8: Cd.Atom, +x: Cd.Atom, +a9: Cd.Atom, +y: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  b: Lows(bs, most), ih: @+t0: Fa.Sym -> @+t1: Fa.Sym -> @+t2: Fa.Sym -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, near(t0, t1, t2), m, bs, u), k, most)) ->
  Rm(Fa.Code.flat(Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cut(x, a9, y, d)}}}}, Fa.Place{h, ns}, env, n, bs, u), Nat.add(38n, k), most):
  +o = {Fa.Place{h, ns} : Fa.Place}
  +e1 = Fa.Env.levels(2n, n, env)
  +e2 = Fa.Env.push(e1, Fa.Sym.list{2n+n, Fa.Env.sym(e1, x1), Fa.Env.sym(e1, y1)})
  +e3 = Fa.Env.push(e2, Fa.Sym.list{3n+n, Fa.Env.sym(e2, x2), Fa.Env.sym(e2, y2)})
  +e4 = Fa.Env.push(e3, Fa.Sym.list{4n+n, Fa.Env.sym(e3, a5), Fa.Env.sym(e3, a8)})
  +c3 = {Cd.Code.con{a5, a8, Cut(x, a9, y, d)} : Cd.Code}
  +c2 = {Cd.Code.con{x2, y2, c3} : Cd.Code}
  +c1 = {Cd.Code.con{x1, y1, c2} : Cd.Code}
  Fk.apart.any(z => Rm(z, Nat.add(38n, k), most), Fa.Atom.flat(env, a3), bs, u, z => Fa.Flat.with(Fa.Code.flat(c1, o, e1, 2n+n, bs, u), d2 => Fa.Split.code(q, Fa.Atom.flat(env, a3), n, d2)), ({==}, b),
    with.rm(Fa.Code.flat(c1, o, e1, 2n+n, bs, u), d2 => Fa.Split.code(q, Fa.Atom.flat(env, a3), n, d2), Nat.add(6n, k), Nat.add(38n, k), most,
      with.rm(Fa.Code.flat(c2, o, e2, 3n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(e1, x1), Fa.Atom.flat(e1, y1)}, d2}, Nat.add(4n, k), Nat.add(6n, k), most,
        with.rm(Fa.Code.flat(c3, o, e3, 4n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(e2, x2), Fa.Atom.flat(e2, y2)}, d2}, Nat.add(2n, k), Nat.add(4n, k), most,
          with.rm(Fa.Code.flat(Cut(x, a9, y, d), o, e4, 5n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(e3, a5), Fa.Atom.flat(e3, a8)}, d2}, k, Nat.add(2n, k), most,
            ih(Fa.Env.sym(e4, x), Fa.Env.sym(e4, a9), Fa.Env.sym(e4, y), 5n+n), +c => w => w), +c => w => w), +c => w => w),
      +c => w => split.le(Fa.Code.needs_pair(c, n, 8n), q, Fa.Atom.flat(env, a3), c, Nat.add(6n, k), w)))

# the same when d needs a pair in the first component of the head s of the list that is open
def free.core(+q: Bool, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +a8: Cd.Atom, +x: Cd.Atom, +y: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +s0: Fa.Sym, +s1: Fa.Sym, +s2: Fa.Sym, +s: Fa.Sym, +t: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  b: Lows(bs, most), f: Ok(C.Code.is_front(d)), ih: @+t0: Fa.Sym -> @+t1: Fa.Sym -> @+t2: Fa.Sym -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, near(t0, t1, t2), m, bs, u), k, most)) ->
  Rm(Fa.Code.flat(Cd.Code.split{q, Cd.Atom.loc{3n}, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{Cd.Atom.loc{5n}, a8, Cut(x, Cd.Atom.loc{9n}, y, d)}}}}, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(s0, s1, s2), s), t), n, bs, u), Nat.add(6n, k), most):
  +o = {Fa.Place{h, ns} : Fa.Place}
  +env = Fa.Env.push(Fa.Env.push(near(s0, s1, s2), s), t)
  +e1 = Fa.Env.levels(2n, n, env)
  +e2 = Fa.Env.push(e1, Fa.Sym.list{2n+n, Fa.Env.sym(e1, x1), Fa.Env.sym(e1, y1)})
  +e3 = Fa.Env.push(e2, Fa.Sym.list{3n+n, Fa.Env.sym(e2, x2), Fa.Env.sym(e2, y2)})
  +e4 = Fa.Env.push(e3, Fa.Sym.list{4n+n, loc(n), Fa.Env.sym(e3, a8)})
  +r = Fa.Code.flat(d, o, near(Fa.Env.sym(e4, x), Fa.Sym.list{4n+n, loc(n), Fa.Env.sym(e3, a8)}, Fa.Env.sym(e4, y)), 5n+n, bs, u)
  +c1 = {Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{Cd.Atom.loc{5n}, a8, Cut(x, Cd.Atom.loc{9n}, y, d)}}} : Cd.Code}
  Fk.apart.any(z => Rm(z, Nat.add(6n, k), most), Fa.Sym.at(s), bs, u, z => Fa.Flat.with(Fa.Code.flat(c1, o, e1, 2n+n, bs, u), d2 => Fa.Split.code(q, Fa.Sym.at(s), n, d2)), (K.le.of_zero(Nat.add(6n, k)), b),
    twin.flat(r, q, Fa.Sym.at(s), n, Fa.Atom.flat(e1, x1), Fa.Atom.flat(e1, y1), Fa.Atom.flat(e2, x2), Fa.Atom.flat(e2, y2), Fl.Atom.loc{n}, Fa.Atom.flat(e3, a8), k, most,
      front.needs(d, h, ns, Fa.Env.sym(e4, x), 4n+n, n, Fa.Env.sym(e3, a8), Fa.Env.sym(e4, y), 5n+n, bs, u, f), ih(Fa.Env.sym(e4, x), Fa.Sym.list{4n+n, loc(n), Fa.Env.sym(e3, a8)}, Fa.Env.sym(e4, y), 5n+n)))

# The same after the list is opened
# ---------------------------------

def Twin(a1: Cd.Atom, q: Bool, a3: Cd.Atom, x1: Cd.Atom, y1: Cd.Atom, x2: Cd.Atom, y2: Cd.Atom, a5: Cd.Atom, a8: Cd.Atom, x: Cd.Atom, a9: Cd.Atom, y: Cd.Atom, d: Cd.Code) -> Cd.Code:
  Cd.Code.open{a1, Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cut(x, a9, y, d)}}}}}

def yes.rm(+q: Bool, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +a8: Cd.Atom, +x: Cd.Atom, +y: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +s0: Fa.Sym, s1: Fa.Sym, +s2: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  b: Lows(bs, most), f: Ok(C.Code.is_front(d)), ih: @+t0: Fa.Sym -> @+t1: Fa.Sym -> @+t2: Fa.Sym -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, near(t0, t1, t2), m, bs, u), k, most)) ->
  Rm(Fa.Code.flat(Twin(Cd.Atom.loc{1n}, q, Cd.Atom.loc{3n}, x1, y1, x2, y2, Cd.Atom.loc{5n}, a8, x, Cd.Atom.loc{9n}, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(6n, k), most):
  match s1:
    case Fa.Sym.list{+i, +s, +t}:
      free.core(q, x1, y1, x2, y2, a8, x, y, d, h, ns, s0, Fa.Sym.list{i, s, t}, s2, s, t, n, bs, u, k, most, b, f, ih)
    case Fa.Sym.atom{+a}:
      +c = {Cd.Code.split{q, Cd.Atom.loc{3n}, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{Cd.Atom.loc{5n}, a8, Cut(x, Cd.Atom.loc{9n}, y, d)}}}} : Cd.Code}
      with.rm(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(near(s0, Fa.Sym.atom{a}, s2), loc(n)), loc(1n+n)), 2n+n, bs, u), d2 => Fl.Code.open{a, d2}, Nat.add(6n, k), Nat.add(6n, k), most,
        free.core(q, x1, y1, x2, y2, a8, x, y, d, h, ns, s0, Fa.Sym.atom{a}, s2, loc(n), loc(1n+n), 2n+n, bs, u, k, most, b, f, ih), +c => w => w)

def loc.eq(a: Cd.Atom, +i: Nat, h: Ok(C.Atom.is_loc(a, i))) -> {a == Cd.Atom.loc{i} : Cd.Atom}:
  match a:
    case Cd.Atom.loc{+j}:
      Equal.cong(Nat, Cd.Atom, n => Cd.Atom.loc{n}, j, i, K.eq.nat(j, i, h))
    case Cd.Atom.lab{+g}:
      K.ff({Cd.Atom.lab{g} == Cd.Atom.loc{i} : Cd.Atom}, h)
    case Cd.Atom.rfl{}:
      K.ff({Cd.Atom.rfl{} == Cd.Atom.loc{i} : Cd.Atom}, h)
    case Cd.Atom.opq{}:
      K.ff({Cd.Atom.opq{} == Cd.Atom.loc{i} : Cd.Atom}, h)
    case Cd.Atom.nil{}:
      K.ff({Cd.Atom.nil{} == Cd.Atom.loc{i} : Cd.Atom}, h)
    case Cd.Atom.glo{+g}:
      K.ff({Cd.Atom.glo{g} == Cd.Atom.loc{i} : Cd.Atom}, h)
    case Cd.Atom.bad{}:
      K.ff({Cd.Atom.bad{} == Cd.Atom.loc{i} : Cd.Atom}, h)

def no.rm(+a1: Cd.Atom, +q: Bool, +a3: Cd.Atom, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +a5: Cd.Atom, +a8: Cd.Atom, +x: Cd.Atom, +a9: Cd.Atom, +y: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +s0: Fa.Sym, +s1: Fa.Sym, +s2: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  +b: Lows(bs, most), ih: @+t0: Fa.Sym -> @+t1: Fa.Sym -> @+t2: Fa.Sym -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, near(t0, t1, t2), m, bs, u), k, most)) -> Rm(Fa.Code.flat(Twin(a1, q, a3, x1, y1, x2, y2, a5, a8, x, a9, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(38n, k), most):
  +c = {Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cut(x, a9, y, d)}}}} : Cd.Code}
  +e = near(s0, s1, s2)
  open.rm(Fa.Env.sym(e, a1), n, s => t => n2 => Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(e, s), t), n2, bs, u), Nat.add(38n, k), most,
    +s => +t => +n2 => split3.rm(q, a3, x1, y1, x2, y2, a5, a8, x, a9, y, d, h, ns, Fa.Env.push(Fa.Env.push(e, s), t), n2, bs, u, k, most, b, ih))

def twin.rm(v: Bool, +a1: Cd.Atom, +q: Bool, +a3: Cd.Atom, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +a5: Cd.Atom, +a8: Cd.Atom, +x: Cd.Atom, +a9: Cd.Atom, +y: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +s0: Fa.Sym, +s1: Fa.Sym, +s2: Fa.Sym, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  +e: {(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d)) == v : Bool}, +b: Lows(bs, most), ih: @+t0: Fa.Sym -> @+t1: Fa.Sym -> @+t2: Fa.Sym -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, near(t0, t1, t2), m, bs, u), k, most)) ->
  Rm(Fa.Code.flat(Twin(a1, q, a3, x1, y1, x2, y2, a5, a8, x, a9, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(C.Twin.cost(v), k), most):
  match v:
    case True{}:
      +p1 = C.Atom.is_loc(a1, 1n)
      +p3 = Bool.and(p1, C.Atom.is_loc(a3, 3n))
      +p5 = Bool.and(p3, C.Atom.is_loc(a5, 5n))
      +p9 = Bool.and(p5, C.Atom.is_loc(a9, 9n))
      +f = K.and.r(p9, C.Code.is_front(d), e)
      +e9 = K.and.l(p9, C.Code.is_front(d), e)
      +e5 = K.and.l(p5, C.Atom.is_loc(a9, 9n), e9)
      +e3 = K.and.l(p3, C.Atom.is_loc(a5, 5n), e5)
      %Equal.sym(Cd.Atom, a1, Cd.Atom.loc{1n}, loc.eq(a1, 1n, K.and.l(p1, C.Atom.is_loc(a3, 3n), e3))) : Rm(Fa.Code.flat(Twin(_, q, a3, x1, y1, x2, y2, a5, a8, x, a9, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(6n, k), most)
      %Equal.sym(Cd.Atom, a3, Cd.Atom.loc{3n}, loc.eq(a3, 3n, K.and.r(p1, C.Atom.is_loc(a3, 3n), e3))) : Rm(Fa.Code.flat(Twin(Cd.Atom.loc{1n}, q, _, x1, y1, x2, y2, a5, a8, x, a9, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(6n, k), most)
      %Equal.sym(Cd.Atom, a5, Cd.Atom.loc{5n}, loc.eq(a5, 5n, K.and.r(p3, C.Atom.is_loc(a5, 5n), e5))) : Rm(Fa.Code.flat(Twin(Cd.Atom.loc{1n}, q, Cd.Atom.loc{3n}, x1, y1, x2, y2, _, a8, x, a9, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(6n, k), most)
      %Equal.sym(Cd.Atom, a9, Cd.Atom.loc{9n}, loc.eq(a9, 9n, K.and.r(p5, C.Atom.is_loc(a9, 9n), e9))) : Rm(Fa.Code.flat(Twin(Cd.Atom.loc{1n}, q, Cd.Atom.loc{3n}, x1, y1, x2, y2, Cd.Atom.loc{5n}, a8, x, _, y, d), Fa.Place{h, ns}, near(s0, s1, s2), n, bs, u), Nat.add(6n, k), most)
      yes.rm(q, x1, y1, x2, y2, a8, x, y, d, h, ns, s0, s1, s2, n, bs, u, k, most, b, f, ih)
    case False{}:
      no.rm(a1, q, a3, x1, y1, x2, y2, a5, a8, x, a9, y, d, h, ns, s0, s1, s2, n, bs, u, k, most, b, ih)

# Codes
# -----

# the cost of an open looks at the code after it only right after a cut
def open.far(a: Cd.Atom, d: Cd.Code) -> {C.Code.cost(Cd.Code.open{a, d}, False{}) == C.Code.cost(d, False{}) : Nat}:
  match d:
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{Con{_, Con{_, Con{_, Nil{}}}}, _}}}}}:
      {==}
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.ret{_}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.lit{_}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.eval{_}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.app{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.apply{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.call{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.jump{_}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.push{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.tup{_, _, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.clo{_, _, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.exp{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.pap{_, _, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.open{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.split{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.unpair{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.data{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.mat{_, _, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.case{_, _, _, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.rfl{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.min{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.cut{_, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.more{_, _, _}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.stuck{}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.ret{_}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.lit{_}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.eval{_}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.app{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.apply{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.call{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.jump{_}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.push{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.tup{_, _, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.clo{_, _, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.exp{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.pap{_, _, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.open{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.split{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.unpair{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.data{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.mat{_, _, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.case{_, _, _, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.rfl{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.min{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.more{_, _, _}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.stuck{}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.ret{_}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.lit{_}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.eval{_}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.app{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.apply{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.call{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.jump{_}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.push{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.tup{_, _, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.clo{_, _, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.exp{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.pap{_, _, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.open{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.split{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.unpair{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.data{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.mat{_, _, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.case{_, _, _, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.rfl{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.min{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.more{_, _, _}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.stuck{}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.ret{_}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.lit{_}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.eval{_}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.app{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.apply{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.call{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.jump{_}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.push{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.tup{_, _, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.clo{_, _, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.exp{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.pap{_, _, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.open{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.split{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.unpair{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.data{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.mat{_, _, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.case{_, _, _, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.rfl{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.min{_, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.more{_, _, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.stuck{}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{Nil{}, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{Con{_, Nil{}}, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{Con{_, Con{_, Nil{}}}, _}}}}}:
      {==}
    case Cd.Code.split{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{Con{_, Con{_, Con{_, Con{_, _}}}}, _}}}}}:
      {==}

# what is known of the environment of a code: it is right after a cut of three values, or
# it can be any one
type View is Data:
  View.near{a: Fa.Sym, b: Fa.Sym, c: Fa.Sym}
  View.any{env: Fa.Env()}

def View.env(v: View) -> Fa.Env():
  match v:
    case View.near{a, b, c}:
      near(a, b, c)
    case View.any{env}:
      env

def View.is_near(v: View) -> Bool:
  match v:
    case View.near{_, _, _}:
      True{}
    case View.any{_}:
      False{}

def other(+a: Cd.Atom, +d: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +k: Nat, +most: Nat,
  ih: @+env2: Fa.Env() -> @+m: Nat -> Rm(Fa.Code.flat(d, Fa.Place{h, ns}, env2, m, bs, u), k, most)) -> Rm(Fa.Code.flat(Cd.Code.open{a, d}, Fa.Place{h, ns}, env, n, bs, u), k, most):
  open.rm(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), k, most, +s => +t => +n2 => ih(Fa.Env.push(Fa.Env.push(env, s), t), n2))

def flat.rm(c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +v: View, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +most: Nat, l: Under(c, most), +b: Lows(bs, most)) ->
  Rm(Fa.Code.flat(c, Fa.Place{h, ns}, View.env(v), n, bs, u), C.Code.cost(c, View.is_near(v)), most):
  match c v:
    case Cd.Code.ret{_} _:
      ({==}, b)
    case Cd.Code.eval{_} _:
      ({==}, b)
    case Cd.Code.app{_, _, _} _:
      ({==}, b)
    case Cd.Code.apply{_, _, _} _:
      ({==}, b)
    case Cd.Code.min{_, _} _:
      ({==}, b)
    case Cd.Code.jump{_} _:
      ({==}, b)
    case Cd.Code.stuck{} _:
      ({==}, b)
    case Cd.Code.lit{+x} _:
      +w = Nat.double(C.Val.pairs(x))
      (%Equal.sym(Nat, Fl.Code.room(Fa.Lit.code(x, n, a => m => Fl.Code.ret{a})), Lit.words(x, 0n), lit.room(x, n, a => m => Fl.Code.ret{a}, 0n, +a => +m => {==})) : {Nat.is_le(_, w) == True{} : Bool}
        %K.add.zero(w) : {Nat.is_le(Lit.words(x, 0n), _) == True{} : Bool}
        lit.le(x, 0n), b)
    case Cd.Code.call{+k, +as} +w:
      +xs = Fa.Atoms.flat(View.env(w), as)
      (%atoms.length(View.env(w), as) : {Nat.is_le(Fl.Code.room(Fa.Call.code(Fa.Atoms.fit(Fa.Place.args(Fa.Place{h, ns}, k), xs), k, xs, n)), Nat.double(_)) == True{} : Bool}
        call.rm(Fa.Atoms.fit(Fa.Place.args(Fa.Place{h, ns}, k), xs), k, xs, n), b)
    case Cd.Code.push{+f, +as, +d} +w:
      (y, l2) = l
      (lf, ld) = l2
      push.rm(Fa.Caps.of(Fa.Atoms.flat(View.env(w), as), 1n, [Fl.Atom.loc{0n}]), Fa.Place{h, ns}, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, Fa.Place{h, ns}, View.env(w), n, bs2, u2), List.length(&2, Cd.Atom, as), C.Code.cost(f, False{}), C.Code.cost(d, False{}), most,
        caps.of(View.env(w), as, 1n, [Fl.Atom.loc{0n}]), y, +as2 => +n2 => flat.rm(f, h, ns, View.any{Fa.Env.of(as2)}, n2, bs, u, most, lf, b), +bs2 => +u2 => z => flat.rm(d, h, ns, View.any{View.env(w)}, n, bs2, u2, most, ld, z))
    case Cd.Code.clo{+q, +f, +as, +d} +w:
      (y, l2) = l
      (lf, ld) = l2
      clo.rm(Fa.Caps.of(Fa.Atoms.flat(View.env(w), as), 1n, [Fl.Atom.loc{0n}]), Fa.Place{h, ns}, q, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(View.env(w), Fa.Sym.atom{a}), n2, bs2, u2), List.length(&2, Cd.Atom, as), C.Code.cost(f, False{}), C.Code.cost(d, False{}), most,
        caps.of(View.env(w), as, 1n, [Fl.Atom.loc{0n}]), y, +as2 => +n2 => flat.rm(f, h, ns, View.any{Fa.Env.of(as2)}, n2, bs, u, most, lf, b), +bs2 => +u2 => +z => +a => +n2 => flat.rm(d, h, ns, View.any{Fa.Env.push(View.env(w), Fa.Sym.atom{a})}, n2, bs2, u2, most, ld, z))
    case Cd.Code.exp{+f, +as, +d} +w:
      (y, l2) = l
      (lf, ld) = l2
      exp.rm(Fa.Caps.of(Fa.Atoms.flat(View.env(w), as), 0n, Nil{}), Fa.Place{h, ns}, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(View.env(w), Fa.Sym.atom{a}), n2, bs2, u2), List.length(&2, Cd.Atom, as), C.Code.cost(f, False{}), C.Code.cost(d, False{}), most,
        caps.of(View.env(w), as, 0n, Nil{}), y, +as2 => +n2 => flat.rm(f, h, ns, View.any{Fa.Env.of(as2)}, n2, bs, u, most, lf, b), +bs2 => +u2 => +z => +a => +n2 => flat.rm(d, h, ns, View.any{Fa.Env.push(View.env(w), Fa.Sym.atom{a})}, n2, bs2, u2, most, ld, z))
    case Cd.Code.tup{+q, +a, +a2, +d} +w:
      with.rm(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(View.env(w), n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(View.env(w), a), Fa.Atom.flat(View.env(w), a2)}, d2}, C.Code.cost(d, False{}), 2n+C.Code.cost(d, False{}), most, flat.rm(d, h, ns, View.any{Fa.Env.level(View.env(w), n)}, 1n+n, bs, u, most, l, b), +c2 => x => x)
    case Cd.Code.con{+a, +a2, +d} +w:
      with.rm(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(View.env(w), Fa.Sym.list{n, Fa.Env.sym(View.env(w), a), Fa.Env.sym(View.env(w), a2)}), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(View.env(w), a), Fa.Atom.flat(View.env(w), a2)}, d2}, C.Code.cost(d, False{}), 2n+C.Code.cost(d, False{}), most, flat.rm(d, h, ns, View.any{Fa.Env.push(View.env(w), Fa.Sym.list{n, Fa.Env.sym(View.env(w), a), Fa.Env.sym(View.env(w), a2)})}, 1n+n, bs, u, most, l, b), +c2 => x => x)
    case Cd.Code.pap{+k, +q, +a, +d} +w:
      with.rm(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(View.env(w), n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [Fa.Atom.flat(View.env(w), a)]}, d2}, C.Code.cost(d, False{}), 2n+C.Code.cost(d, False{}), most, flat.rm(d, h, ns, View.any{Fa.Env.level(View.env(w), n)}, 1n+n, bs, u, most, l, b), +c2 => x => x)
    case Cd.Code.split{+q, +a, +d} +w:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(2n, n, View.env(w)), 2n+n, bs, u)
      +k = C.Code.cost(d, False{})
      Fk.apart.any(z => Rm(z, Nat.add(32n, k), most), Fa.Atom.flat(View.env(w), a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(View.env(w), a), n, d2)), ({==}, b),
        with.rm(r, d2 => Fa.Split.code(q, Fa.Atom.flat(View.env(w), a), n, d2), k, Nat.add(32n, k), most, flat.rm(d, h, ns, View.any{Fa.Env.levels(2n, n, View.env(w))}, 2n+n, bs, u, most, l, b), +c2 => x => split.le(Fa.Code.needs_pair(c2, n, 8n), q, Fa.Atom.flat(View.env(w), a), c2, k, x)))
    case Cd.Code.unpair{+a, +d} +w:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(3n, n, View.env(w)), 3n+n, bs, u)
      +k = C.Code.cost(d, False{})
      Fk.apart.any(z => Rm(z, Nat.add(32n, k), most), Fa.Atom.flat(View.env(w), a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(View.env(w), a), d2}), ({==}, b), with.rm(r, d2 => Fl.Code.unpair{Fa.Atom.flat(View.env(w), a), d2}, k, Nat.add(32n, k), most, flat.rm(d, h, ns, View.any{Fa.Env.levels(3n, n, View.env(w))}, 3n+n, bs, u, most, l, b), +c2 => x => x))
    case Cd.Code.data{+a, +d} +w:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, View.env(w), n, bs, u)
      +k = C.Code.cost(d, False{})
      +y = flat.rm(d, h, ns, View.any{View.env(w)}, n, bs, u, most, l, b)
      Fk.test.any(z => Rm(z, k, most), Fa.Atom.flat(View.env(w), a), v2 => Fl.Val.is_data(v2), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(View.env(w), a), d2}, (K.le.of_zero(k), b), y, with.rm(r, d2 => Fl.Code.data{Fa.Atom.flat(View.env(w), a), d2}, k, k, most, y, +c2 => x => x))
    case Cd.Code.rfl{+a, +d} +w:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, View.env(w), n, bs, u)
      +k = C.Code.cost(d, False{})
      +y = flat.rm(d, h, ns, View.any{View.env(w)}, n, bs, u, most, l, b)
      Fk.test.any(z => Rm(z, k, most), Fa.Atom.flat(View.env(w), a), v2 => Fa.Val.is_rfl(v2), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(View.env(w), a), d2}, (K.le.of_zero(k), b), y, with.rm(r, d2 => Fl.Code.rfl{Fa.Atom.flat(View.env(w), a), d2}, k, k, most, y, +c2 => x => x))
    case Cd.Code.more{+a, +c1, +c2} +w:
      (l1, l20) = l
      +l2 = l20
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, View.env(w), n, bs, u)
      +k1 = C.Code.cost(c1, False{})
      +k2 = C.Code.cost(c2, False{})
      +m = Nat.max(k1, k2)
      +y = flat.rm(c1, h, ns, View.any{View.env(w)}, n, bs, u, most, l1, b)
      Fk.more.any(z => Rm(z, m, most), Fa.Env.sym(View.env(w), a), z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs, u), z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(View.env(w), a), ch, cm}), up(r, k1, m, most, y, max.l(k1, k2)), up(Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs, u), k2, m, most, flat.rm(c2, h, ns, View.any{View.env(w)}, n, bs, u, most, l2, b), max.r(k1, k2)),
        or.rm(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(View.env(w), a), ch, cm}, k1, k2, m, most, y, +bs2 => +u2 => z => flat.rm(c2, h, ns, View.any{View.env(w)}, n, bs2, u2, most, l2, z), +ch => +cm => x => z => max.two(Fl.Code.room(ch), Fl.Code.room(cm), k1, k2, x, z)))
    case Cd.Code.mat{+a, +j, +c1, +c2} +w:
      (l1, l20) = l
      +l2 = l20
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, View.env(w), n, bs, u)
      +k1 = C.Code.cost(c1, False{})
      +k2 = C.Code.cost(c2, False{})
      +m = Nat.max(k1, k2)
      +y = flat.rm(c1, h, ns, View.any{View.env(w)}, n, bs, u, most, l1, b)
      Fk.mat.any(z => Rm(z, m, most), Fa.Atom.flat(View.env(w), a), j, bs, u, z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs, u), z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(View.env(w), a), j, ch, cm}), (K.le.of_zero(m), b), up(r, k1, m, most, y, max.l(k1, k2)), up(Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs, u), k2, m, most, flat.rm(c2, h, ns, View.any{View.env(w)}, n, bs, u, most, l2, b), max.r(k1, k2)),
        or.rm(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(View.env(w), a), j, ch, cm}, k1, k2, m, most, y, +bs2 => +u2 => z => flat.rm(c2, h, ns, View.any{View.env(w)}, n, bs2, u2, most, l2, z), +ch => +cm => x => z => max.two(Fl.Code.room(ch), Fl.Code.room(cm), k1, k2, x, z)))
    case Cd.Code.case{+a, +j, +i, +c1, +c2} +w:
      (l1, l2) = l
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, Fa.Env.levels(i, 1n+n, View.env(w)), Nat.add(i, 1n+n), bs, u)
      +k1 = C.Code.cost(c1, False{})
      +k2 = C.Code.cost(c2, False{})
      +x0 = Fl.Arm.room(j, i)
      +m = Nat.max(Nat.add(x0, k1), k2)
      Fk.apart.any(z => Rm(z, Nat.add(24n, m), most), Fa.Atom.flat(View.env(w), a), bs, u, z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(View.env(w), a), Fl.Code.arm{Fl.Atom.loc{n}, j, i, ch, Fl.Code.stuck{}, cm}}), ({==}, b),
        or.rm(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, View.env(w), 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(View.env(w), a), Fl.Code.arm{Fl.Atom.loc{n}, j, i, ch, Fl.Code.stuck{}, cm}}, k1, k2, Nat.add(24n, m), most, flat.rm(c1, h, ns, View.any{Fa.Env.levels(i, 1n+n, View.env(w))}, Nat.add(i, 1n+n), bs, u, most, l1, b), +bs2 => +u2 => z => flat.rm(c2, h, ns, View.any{View.env(w)}, 1n+n, bs2, u2, most, l2, z),
          +ch => +cm => x => z => max.two(Nat.add(x0, Fl.Code.room(ch)), Fl.Code.room(cm), Nat.add(x0, k1), k2, K.le.mono(x0, Fl.Code.room(ch), k1, x), z)))
    case Cd.Code.cut{Nil{}, +d} +w:
      flat.rm(d, h, ns, View.any{Fa.Env.cut(Nil{}, View.env(w), Lv.Levels.none(Fa.Sym))}, n, bs, u, most, l, b)
    case Cd.Code.cut{Con{+z1, Nil{}}, +d} +w:
      flat.rm(d, h, ns, View.any{Fa.Env.cut([z1], View.env(w), Lv.Levels.none(Fa.Sym))}, n, bs, u, most, l, b)
    case Cd.Code.cut{Con{+z1, Con{+z2, Nil{}}}, +d} +w:
      flat.rm(d, h, ns, View.any{Fa.Env.cut([z1, z2], View.env(w), Lv.Levels.none(Fa.Sym))}, n, bs, u, most, l, b)
    case Cd.Code.cut{Con{+z1, Con{+z2, Con{+z3, Con{+z4, +z5}}}}, +d} +w:
      flat.rm(d, h, ns, View.any{Fa.Env.cut(Con{z1, Con{z2, Con{z3, Con{z4, z5}}}}, View.env(w), Lv.Levels.none(Fa.Sym))}, n, bs, u, most, l, b)
    case Cd.Code.cut{Con{+z1, Con{+z2, Con{+z3, Nil{}}}}, +d} +w:
      flat.rm(d, h, ns, View.near{Fa.Env.sym(View.env(w), z1), Fa.Env.sym(View.env(w), z2), Fa.Env.sym(View.env(w), z3)}, n, bs, u, most, l, b)
    case Cd.Code.open{+a, +d} View.any{+env}:
      %Equal.sym(Nat, C.Code.cost(Cd.Code.open{a, d}, False{}), C.Code.cost(d, False{}), open.far(a, d)) : Rm(Fa.Code.flat(Cd.Code.open{a, d}, Fa.Place{h, ns}, env, n, bs, u), _, most)
      open.rm(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), C.Code.cost(d, False{}), most,
        +s => +t => +n2 => flat.rm(d, h, ns, View.any{Fa.Env.push(Fa.Env.push(env, s), t)}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a1, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.cut{Con{+z1, Con{+a9, Con{+z3, Nil{}}}}, +d}}}}}} View.near{+s0, +s1, +s2}:
      twin.rm(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d), a1, q1, a3, x1, y1, x2, y2, a5, a8, z1, a9, z3, d, h, ns, s0, s1, s2, n, bs, u, C.Code.cost(d, True{}), most, {==}, b,
        +t0 => +t1 => +t2 => +m => flat.rm(d, h, ns, View.near{t0, t1, t2}, m, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.ret{+za}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.ret{za}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.ret{za}, False{}), most, +env => +n2 => flat.rm(Cd.Code.ret{za}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.lit{+zv}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.lit{zv}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.lit{zv}, False{}), most, +env => +n2 => flat.rm(Cd.Code.lit{zv}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.eval{+za}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.eval{za}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.eval{za}, False{}), most, +env => +n2 => flat.rm(Cd.Code.eval{za}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.app{+zd, +zf, +zx}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.app{zd, zf, zx}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.app{zd, zf, zx}, False{}), most, +env => +n2 => flat.rm(Cd.Code.app{zd, zf, zx}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.apply{+zt, +zf, +zp}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.apply{zt, zf, zp}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.apply{zt, zf, zp}, False{}), most, +env => +n2 => flat.rm(Cd.Code.apply{zt, zf, zp}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.call{+zk, +zas}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.call{zk, zas}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.call{zk, zas}, False{}), most, +env => +n2 => flat.rm(Cd.Code.call{zk, zas}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.jump{+zk}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.jump{zk}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.jump{zk}, False{}), most, +env => +n2 => flat.rm(Cd.Code.jump{zk}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.push{+zf, +zas, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.push{zf, zas, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.push{zf, zas, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.push{zf, zas, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.tup{+zq, +za, +zb, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.tup{zq, za, zb, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.tup{zq, za, zb, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.tup{zq, za, zb, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.con{+za, +zb, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.con{za, zb, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.con{za, zb, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.con{za, zb, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.clo{+zd, +zf, +zas, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.clo{zd, zf, zas, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.clo{zd, zf, zas, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.clo{zd, zf, zas, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.exp{+zf, +zas, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.exp{zf, zas, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.exp{zf, zas, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.exp{zf, zas, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.pap{+zk, +zd, +za, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.pap{zk, zd, za, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.pap{zk, zd, za, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.pap{zk, zd, za, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.open{+za, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.open{za, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.open{za, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.open{za, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.unpair{+za, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.unpair{za, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.unpair{za, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.unpair{za, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.data{+za, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.data{za, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.data{za, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.data{za, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.mat{+za, +zk, +zh, +zm}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.mat{za, zk, zh, zm}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.mat{za, zk, zh, zm}, False{}), most, +env => +n2 => flat.rm(Cd.Code.mat{za, zk, zh, zm}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.case{+za, +zk, +zn, +zh, +zm}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.case{za, zk, zn, zh, zm}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.case{za, zk, zn, zh, zm}, False{}), most, +env => +n2 => flat.rm(Cd.Code.case{za, zk, zn, zh, zm}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.rfl{+za, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.rfl{za, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.rfl{za, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.rfl{za, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.min{+za, +zb}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.min{za, zb}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.min{za, zb}, False{}), most, +env => +n2 => flat.rm(Cd.Code.min{za, zb}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.cut{+zas, +zc}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.cut{zas, zc}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.cut{zas, zc}, False{}), most, +env => +n2 => flat.rm(Cd.Code.cut{zas, zc}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.more{+za, +zh, +zm}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.more{za, zh, zm}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.more{za, zh, zm}, False{}), most, +env => +n2 => flat.rm(Cd.Code.more{za, zh, zm}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.stuck{}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.stuck{}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.stuck{}, False{}), most, +env => +n2 => flat.rm(Cd.Code.stuck{}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.ret{+za}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.ret{za}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.ret{za}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.ret{za}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.lit{+zv}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.lit{zv}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.lit{zv}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.lit{zv}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.eval{+za}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.eval{za}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.eval{za}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.eval{za}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.app{+zd, +zf, +zx}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.app{zd, zf, zx}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.app{zd, zf, zx}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.app{zd, zf, zx}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.apply{+zt, +zf, +zp}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.apply{zt, zf, zp}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.apply{zt, zf, zp}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.apply{zt, zf, zp}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.call{+zk, +zas}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.call{zk, zas}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.call{zk, zas}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.call{zk, zas}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.jump{+zk}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.jump{zk}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.jump{zk}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.jump{zk}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.push{+zf, +zas, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.push{zf, zas, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.push{zf, zas, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.push{zf, zas, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.tup{+zq, +za, +zb, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.tup{zq, za, zb, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.tup{zq, za, zb, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.tup{zq, za, zb, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.clo{+zd, +zf, +zas, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.clo{zd, zf, zas, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.clo{zd, zf, zas, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.clo{zd, zf, zas, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.exp{+zf, +zas, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.exp{zf, zas, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.exp{zf, zas, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.exp{zf, zas, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.pap{+zk, +zd, +za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.pap{zk, zd, za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.pap{zk, zd, za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.pap{zk, zd, za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.open{+za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.open{za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.open{za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.open{za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.split{+zd, +za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.split{zd, za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.split{zd, za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.split{zd, za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.unpair{+za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.unpair{za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.unpair{za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.unpair{za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.data{+za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.data{za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.data{za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.data{za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.mat{+za, +zk, +zh, +zm}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.mat{za, zk, zh, zm}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.mat{za, zk, zh, zm}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.mat{za, zk, zh, zm}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.case{+za, +zk, +zn, +zh, +zm}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.case{za, zk, zn, zh, zm}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.case{za, zk, zn, zh, zm}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.case{za, zk, zn, zh, zm}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.rfl{+za, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.rfl{za, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.rfl{za, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.rfl{za, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.min{+za, +zb}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.min{za, zb}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.min{za, zb}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.min{za, zb}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.cut{+zas, +zc}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.cut{zas, zc}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.cut{zas, zc}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.cut{zas, zc}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.more{+za, +zh, +zm}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.more{za, zh, zm}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.more{za, zh, zm}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.more{za, zh, zm}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.stuck{}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.stuck{}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.stuck{}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.stuck{}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.ret{+za}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.ret{za}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.ret{za}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.ret{za}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.lit{+zv}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.lit{zv}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.lit{zv}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.lit{zv}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.eval{+za}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.eval{za}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.eval{za}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.eval{za}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.app{+zd, +zf, +zx}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.app{zd, zf, zx}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.app{zd, zf, zx}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.app{zd, zf, zx}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.apply{+zt, +zf, +zp}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.apply{zt, zf, zp}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.apply{zt, zf, zp}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.apply{zt, zf, zp}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.call{+zk, +zas}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.call{zk, zas}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.call{zk, zas}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.call{zk, zas}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.jump{+zk}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.jump{zk}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.jump{zk}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.jump{zk}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.push{+zf, +zas, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.push{zf, zas, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.push{zf, zas, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.push{zf, zas, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.tup{+zq, +za, +zb, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.tup{zq, za, zb, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.tup{zq, za, zb, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.tup{zq, za, zb, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.clo{+zd, +zf, +zas, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.clo{zd, zf, zas, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.clo{zd, zf, zas, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.clo{zd, zf, zas, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.exp{+zf, +zas, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.exp{zf, zas, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.exp{zf, zas, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.exp{zf, zas, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.pap{+zk, +zd, +za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.pap{zk, zd, za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.pap{zk, zd, za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.pap{zk, zd, za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.open{+za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.open{za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.open{za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.open{za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.split{+zd, +za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.split{zd, za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.split{zd, za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.split{zd, za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.unpair{+za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.unpair{za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.unpair{za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.unpair{za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.data{+za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.data{za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.data{za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.data{za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.mat{+za, +zk, +zh, +zm}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.mat{za, zk, zh, zm}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.mat{za, zk, zh, zm}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.mat{za, zk, zh, zm}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.case{+za, +zk, +zn, +zh, +zm}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.case{za, zk, zn, zh, zm}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.case{za, zk, zn, zh, zm}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.case{za, zk, zn, zh, zm}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.rfl{+za, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.rfl{za, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.rfl{za, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.rfl{za, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.min{+za, +zb}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.min{za, zb}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.min{za, zb}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.min{za, zb}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.cut{+zas, +zc}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.cut{zas, zc}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.cut{zas, zc}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.cut{zas, zc}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.more{+za, +zh, +zm}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.more{za, zh, zm}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.more{za, zh, zm}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.more{za, zh, zm}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.stuck{}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.stuck{}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.stuck{}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.stuck{}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.ret{+za}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.ret{za}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.ret{za}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.ret{za}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.lit{+zv}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.lit{zv}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.lit{zv}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.lit{zv}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.eval{+za}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.eval{za}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.eval{za}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.eval{za}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.app{+zd, +zf, +zx}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.app{zd, zf, zx}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.app{zd, zf, zx}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.app{zd, zf, zx}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.apply{+zt, +zf, +zp}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.apply{zt, zf, zp}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.apply{zt, zf, zp}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.apply{zt, zf, zp}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.call{+zk, +zas}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.call{zk, zas}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.call{zk, zas}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.call{zk, zas}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.jump{+zk}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.jump{zk}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.jump{zk}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.jump{zk}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.push{+zf, +zas, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.push{zf, zas, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.push{zf, zas, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.push{zf, zas, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.tup{+zq, +za, +zb, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.tup{zq, za, zb, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.tup{zq, za, zb, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.tup{zq, za, zb, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.clo{+zd, +zf, +zas, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.clo{zd, zf, zas, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.clo{zd, zf, zas, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.clo{zd, zf, zas, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.exp{+zf, +zas, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.exp{zf, zas, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.exp{zf, zas, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.exp{zf, zas, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.pap{+zk, +zd, +za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.pap{zk, zd, za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.pap{zk, zd, za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.pap{zk, zd, za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.open{+za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.open{za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.open{za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.open{za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.split{+zd, +za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.split{zd, za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.split{zd, za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.split{zd, za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.unpair{+za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.unpair{za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.unpair{za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.unpair{za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.data{+za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.data{za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.data{za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.data{za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.mat{+za, +zk, +zh, +zm}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.mat{za, zk, zh, zm}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.mat{za, zk, zh, zm}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.mat{za, zk, zh, zm}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.case{+za, +zk, +zn, +zh, +zm}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.case{za, zk, zn, zh, zm}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.case{za, zk, zn, zh, zm}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.case{za, zk, zn, zh, zm}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.rfl{+za, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.rfl{za, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.rfl{za, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.rfl{za, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.min{+za, +zb}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.min{za, zb}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.min{za, zb}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.min{za, zb}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.cut{+zas, +zc}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.cut{zas, zc}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.cut{zas, zc}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.cut{zas, zc}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.more{+za, +zh, +zm}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.more{za, zh, zm}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.more{za, zh, zm}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.more{za, zh, zm}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.stuck{}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.stuck{}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.stuck{}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.stuck{}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.ret{+za}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.ret{za}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.ret{za}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.ret{za}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.lit{+zv}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.lit{zv}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.lit{zv}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.lit{zv}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.eval{+za}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.eval{za}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.eval{za}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.eval{za}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.app{+zd, +zf, +zx}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.app{zd, zf, zx}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.app{zd, zf, zx}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.app{zd, zf, zx}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.apply{+zt, +zf, +zp}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.apply{zt, zf, zp}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.apply{zt, zf, zp}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.apply{zt, zf, zp}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.call{+zk, +zas}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.call{zk, zas}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.call{zk, zas}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.call{zk, zas}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.jump{+zk}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.jump{zk}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.jump{zk}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.jump{zk}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.push{+zf, +zas, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.push{zf, zas, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.push{zf, zas, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.push{zf, zas, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.tup{+zq, +za, +zb, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.tup{zq, za, zb, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.tup{zq, za, zb, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.tup{zq, za, zb, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.con{+za, +zb, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.con{za, zb, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.con{za, zb, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.con{za, zb, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.clo{+zd, +zf, +zas, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.clo{zd, zf, zas, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.clo{zd, zf, zas, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.clo{zd, zf, zas, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.exp{+zf, +zas, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.exp{zf, zas, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.exp{zf, zas, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.exp{zf, zas, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.pap{+zk, +zd, +za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.pap{zk, zd, za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.pap{zk, zd, za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.pap{zk, zd, za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.open{+za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.open{za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.open{za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.open{za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.split{+zd, +za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.split{zd, za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.split{zd, za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.split{zd, za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.unpair{+za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.unpair{za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.unpair{za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.unpair{za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.data{+za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.data{za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.data{za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.data{za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.mat{+za, +zk, +zh, +zm}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.mat{za, zk, zh, zm}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.mat{za, zk, zh, zm}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.mat{za, zk, zh, zm}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.case{+za, +zk, +zn, +zh, +zm}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.case{za, zk, zn, zh, zm}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.case{za, zk, zn, zh, zm}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.case{za, zk, zn, zh, zm}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.rfl{+za, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.rfl{za, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.rfl{za, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.rfl{za, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.min{+za, +zb}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.min{za, zb}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.min{za, zb}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.min{za, zb}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.more{+za, +zh, +zm}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.more{za, zh, zm}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.more{za, zh, zm}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.more{za, zh, zm}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.stuck{}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.stuck{}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.stuck{}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.stuck{}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.cut{Nil{}, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Nil{}, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Nil{}, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Nil{}, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.cut{Con{+z1, Nil{}}, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Nil{}}, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Nil{}}, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Nil{}}, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.cut{Con{+z1, Con{+z2, Nil{}}}, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Nil{}}}, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Nil{}}}, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Nil{}}}, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
    case Cd.Code.open{+a, Cd.Code.split{+q1, +a3, Cd.Code.con{+x1, +y1, Cd.Code.con{+x2, +y2, Cd.Code.con{+a5, +a8, Cd.Code.cut{Con{+z1, Con{+z2, Con{+z3, Con{+z4, +z5}}}}, +zc}}}}}} View.near{+s0, +s1, +s2}:
      other(a, Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Con{z3, Con{z4, z5}}}}, zc}}}}}, h, ns, near(s0, s1, s2), n, bs, u, C.Code.cost(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Con{z3, Con{z4, z5}}}}, zc}}}}}, False{}), most, +env => +n2 => flat.rm(Cd.Code.split{q1, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, Cd.Code.con{a5, a8, Cd.Code.cut{Con{z1, Con{z2, Con{z3, Con{z4, z5}}}}, zc}}}}}, h, ns, View.any{env}, n2, bs, u, most, l, b))
