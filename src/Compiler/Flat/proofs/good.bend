# flat: each instruction of a plain block can be written, and each jump is known
# ==============================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Levels/impl.bend as Lv
import ../../Levels/proofs/all.bend as La
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./const.bend as Co
import ./kit.bend as Fk
import ../../../Shared/proofs/nums.bend as Nu

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# What is right
# -------------

# what the jumps are checked against: the signatures of the book, or nothing (any)
type Sigs is Data:
  Sigs{any: Bool, sg: Nm.Trie<Nv.Sig>}

# the def k is a function; it is none
def Fun(k: List<&2, Word(8n)>, x: Sigs) -> Data:
  match x:
    case Sigs{any, sg}:
      Ok(Bool.or(any, Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))))

def Run(k: List<&2, Word(8n)>, x: Sigs) -> Data:
  match x:
    case Sigs{any, sg}:
      Ok(Bool.or(any, Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg))))

# a jump to f with n values goes to the calls or the code of a def of the book, or to the
# block of the runtime that joins two lists
def Known(+f: Nt.Fn, +n: Nat, x: Sigs, ns: Nm.Trie<Fc.Info>) -> Data:
  match x:
    case Sigs{any, sg}:
      Ok(Bool.or(any, Pl.Jump.is_known(Pl.Jump{f, n}, Nil{}, sg, ns)))

# Select can write the instructions of c, but for the words that they ask for (Code.fits),
# and its jumps are known
def Good(c: Fl.Code, +sg: Sigs, +ns: Nm.Trie<Fc.Info>) -> Data:
  match c:
    case Fl.Code.op{o, d}:
      K.P2(Ok(Fl.Op.fits(o)), Good(d, sg, ns))
    case Fl.Code.push{_, as, d}:
      K.P2(Ok(Fl.Atoms.hold(as, 2n)), Good(d, sg, ns))
    case Fl.Code.open{a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.split{_, a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.unpair{a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.pair{_, a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.data{a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.rfl{a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.norm{a, d}:
      K.P2(Ok(Fl.Atom.fits(a)), Good(d, sg, ns))
    case Fl.Code.mat{a, _, h, m}:
      K.P2(Ok(Fl.Atom.fits(a)), K.P2(Good(h, sg, ns), Good(m, sg, ns)))
    case Fl.Code.more{a, h, m}:
      K.P2(Ok(Fl.Atom.fits(a)), K.P2(Good(h, sg, ns), Good(m, sg, ns)))
    case Fl.Code.arm{a, _, _, h, o, m}:
      K.P2(Ok(Fl.Atom.fits(a)), K.P2(Good(h, sg, ns), K.P2(Good(o, sg, ns), Good(m, sg, ns))))
    # Flat makes none of these
    case Fl.Code.num{_, _, _, _}:
      Ok(False{})
    case Fl.Code.test{_, _, _, _, _}:
      Ok(False{})
    case Fl.Code.len{_, _, _}:
      Ok(False{})
    case Fl.Code.at{_, _, _, _, _}:
      Ok(False{})
    case Fl.Code.put{_, _, _, _, _, _}:
      Ok(False{})
    case Fl.Code.ret{a}:
      Ok(Fl.Atom.fits(a))
    case Fl.Code.eval{a}:
      Ok(Fl.Atom.fits(a))
    case Fl.Code.app{_, f, x}:
      K.P2(Ok(Fl.Atom.fits(f)), Ok(Fl.Atom.fits(x)))
    case Fl.Code.apply{_, f, p}:
      K.P2(Ok(Fl.Atom.fits(f)), Ok(Fl.Atom.fits(p)))
    case Fl.Code.min{a, b}:
      K.P2(Ok(Fl.Atom.fits(a)), Ok(Fl.Atom.fits(b)))
    case Fl.Code.jump{f, +as}:
      K.P2(Ok(Fl.Atoms.fit(as)), Known(f, List.length(&2, Fl.Atom, as), sg, ns))
    case Fl.Code.stuck{}:
      Ok(True{})

def Goods(bs: List<&2, Fl.Block>, +sg: Sigs, +ns: Nm.Trie<Fc.Info>) -> Data:
  match bs:
    case Nil{}:
      Ok(True{})
    case Con{Fl.Block{_, w, n, c}, rest}:
      K.P2(K.P2(Ok(Fl.Way.fits(w, n)), Good(c, sg, ns)), Goods(rest, sg, ns))

def Nice(r: Fa.Flat, +sg: Sigs, +ns: Nm.Trie<Fc.Info>) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      K.P2(Good(c, sg, ns), Goods(bs, sg, ns))

# what a level is fits, and what is known of its parts
def Sym.fits(s: Fa.Sym) -> Data:
  match s:
    case Fa.Sym.atom{a}:
      Ok(Fl.Atom.fits(a))
    case Fa.Sym.list{_, a, b}:
      K.P2(Sym.fits(a), Sym.fits(b))

def Env.fits(env: Fa.Env()) -> Data:
  La.Levels.all(Fa.Sym, s => Sym.fits(s), env)

# at most three captured values: so a cell holds them
def Few(as: List<&2, Cd.Atom>) -> Data:
  Ok(Nat.is_le(List.length(&2, Cd.Atom, as), 3n))

# what the naive code c is: each call has an argument and is of a function, each jump is to
# a def that is none, and no code captures many values
def Calm(c: Cd.Code, +sg: Sigs) -> Data:
  match c:
    case Cd.Code.call{k, as}:
      K.P2(Ok(Nat.is_lt(0n, List.length(&2, Cd.Atom, as))), Fun(k, sg))
    case Cd.Code.jump{k}:
      Run(k, sg)
    case Cd.Code.push{f, as, d}:
      K.P2(Few(as), K.P2(Calm(f, sg), Calm(d, sg)))
    case Cd.Code.clo{_, f, as, d}:
      K.P2(Few(as), K.P2(Calm(f, sg), Calm(d, sg)))
    case Cd.Code.exp{f, as, d}:
      K.P2(Few(as), K.P2(Calm(f, sg), Calm(d, sg)))
    case Cd.Code.tup{_, _, _, d}:
      Calm(d, sg)
    case Cd.Code.con{_, _, d}:
      Calm(d, sg)
    case Cd.Code.pap{_, _, _, d}:
      Calm(d, sg)
    case Cd.Code.open{_, d}:
      Calm(d, sg)
    case Cd.Code.split{_, _, d}:
      Calm(d, sg)
    case Cd.Code.unpair{_, d}:
      Calm(d, sg)
    case Cd.Code.data{_, d}:
      Calm(d, sg)
    case Cd.Code.rfl{_, d}:
      Calm(d, sg)
    case Cd.Code.cut{_, d}:
      Calm(d, sg)
    case Cd.Code.mat{_, _, h, m}:
      K.P2(Calm(h, sg), Calm(m, sg))
    case Cd.Code.case{_, _, _, h, m}:
      K.P2(Calm(h, sg), Calm(m, sg))
    case Cd.Code.more{_, h, m}:
      K.P2(Calm(h, sg), Calm(m, sg))
    case _:
      Ok(True{})

# Environments
# ------------

def at.fits(s: Fa.Sym, h: Sym.fits(s)) -> Ok(Fl.Atom.fits(Fa.Sym.at(s))):
  match s:
    case Fa.Sym.atom{_}:
      h
    case Fa.Sym.list{_, _, _}:
      {==}

def sym.fits(+env: Fa.Env(), a: Cd.Atom, h: Env.fits(env)) -> Sym.fits(Fa.Env.sym(env, a)):
  match a:
    case Cd.Atom.loc{+i}:
      La.at(Fa.Sym, s => Sym.fits(s), env, i, Fa.Sym.imm(Fl.Val.nil{}), {==}, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def atom.fits(+env: Fa.Env(), +a: Cd.Atom, h: Env.fits(env)) -> Ok(Fl.Atom.fits(Fa.Atom.flat(env, a))):
  at.fits(Fa.Env.sym(env, a), sym.fits(env, a, h))

def atoms.fit(+env: Fa.Env(), as: List<&2, Cd.Atom>, +h: Env.fits(env)) -> Ok(Fl.Atoms.fit(Fa.Atoms.flat(env, as))):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.and.i(Fl.Atom.fits(Fa.Atom.flat(env, a)), Fl.Atoms.fit(Fa.Atoms.flat(env, rest)), atom.fits(env, a, h), atoms.fit(env, rest, h))

def atoms.length(-env: Fa.Env(), as: List<&2, Cd.Atom>) -> {List.length(&2, Fl.Atom, Fa.Atoms.flat(env, as)) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %Equal.sym(Nat, List.length(&2, Fl.Atom, Fa.Atoms.flat(env, rest)), List.length(&2, Cd.Atom, rest), atoms.length(env, rest)) : {1n+_ == 1n+List.length(&2, Cd.Atom, rest) : Nat}
      {==}

def push.fits(+env: Fa.Env(), +s: Fa.Sym, h: Env.fits(env), g: Sym.fits(s)) -> Env.fits(Fa.Env.push(env, s)):
  La.push(Fa.Sym, s => Sym.fits(s), env, s, g, h)

def levels.fit(n: Nat, +i: Nat, +env: Fa.Env(), h: Env.fits(env)) -> Env.fits(Fa.Env.levels(n, i, env)):
  match n:
    case 0n:
      h
    case 1n+p:
      levels.fit(p, 1n+i, Fa.Env.level(env, i), push.fits(env, Fa.Sym.atom{Fl.Atom.loc{i}}, h, {==}))

def with.fits(as: List<&2, Fl.Atom>, +env: Fa.Env(), g: Ok(Fl.Atoms.fit(as)), h: Env.fits(env)) -> Env.fits(Fa.Env.with(as, env)):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      +g2 = g
      with.fits(rest, Fa.Env.push(env, Fa.Sym.atom{a}), K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g2), push.fits(env, Fa.Sym.atom{a}, h, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), g2)))

def of.fits(+as: List<&2, Fl.Atom>, g: Ok(Fl.Atoms.fit(as))) -> Env.fits(Fa.Env.of(as)):
  with.fits(as, Lv.Levels.none(Fa.Sym), g, {==})

def cut.fits(as: List<&2, Cd.Atom>, +env: Fa.Env(), +new: Fa.Env(), +h: Env.fits(env), g: Env.fits(new)) -> Env.fits(Fa.Env.cut(as, env, new)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      cut.fits(rest, env, Fa.Env.push(new, Fa.Env.sym(env, a)), h, push.fits(new, Fa.Env.sym(env, a), g, sym.fits(env, a, h)))

# Captured values
# ---------------

# the atoms fit, and there are at most m of them
def Held(as: List<&2, Fl.Atom>, m: Nat) -> Data:
  match as m:
    case Nil{} _:
      Ok(True{})
    case Con{_, _} 0n:
      Ok(False{})
    case Con{a, rest} 1n+p:
      K.P2(Ok(Fl.Atom.fits(a)), Held(rest, p))

def Caps.fit(r: Fa.Caps, m: Nat) -> Data:
  match r:
    case Fa.Caps{as, env}:
      K.P2(Held(as, m), Ok(Fl.Atoms.fit(env)))

def held.of(as: List<&2, Fl.Atom>, m: Nat, h: Ok(Fl.Atoms.fit(as)), g: Ok(Nat.is_le(List.length(&2, Fl.Atom, as), m))) -> Held(as, m):
  match as m:
    case Nil{} _:
      {==}
    case Con{+a, +rest} 0n:
      K.zero.succ(Ok(False{}), List.length(&2, Fl.Atom, rest), Equal.sym(Nat, 1n+List.length(&2, Fl.Atom, rest), 0n, K.le.zero(1n+List.length(&2, Fl.Atom, rest), g)))
    case Con{+a, +rest} 1n+p:
      +h2 = h
      (K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h2), held.of(rest, p, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h2), g))

def held.up(as: List<&2, Fl.Atom>, m: Nat, h: Held(as, m)) -> Held(as, 1n+m):
  match as m:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.ff(Held(as, 1n), h)
    case Con{+a, +rest} 1n+(+p):
      (x, y) = h
      (x, held.up(rest, p, y))

def held.fit(as: List<&2, Fl.Atom>, m: Nat, h: Held(as, m)) -> Ok(Fl.Atoms.fit(as)):
  match as m:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.ff(Ok(Fl.Atoms.fit(as)), h)
    case Con{+a, +rest} 1n+(+p):
      (x, y) = h
      K.and.i(Fl.Atom.fits(a), Fl.Atoms.fit(rest), x, held.fit(rest, p, y))

def held.few(as: List<&2, Fl.Atom>, m: Nat, h: Held(as, m)) -> Ok(Nat.is_le(List.length(&2, Fl.Atom, as), m)):
  match as m:
    case Nil{} +m0:
      K.le.of_zero(m0)
    case Con{_, _} 0n:
      K.ff(Ok(Nat.is_le(List.length(&2, Fl.Atom, as), 0n)), h)
    case Con{_, +rest} 1n+(+p):
      (_, y) = h
      held.few(rest, p, y)

def known.fit(r: Fa.Caps, +a: Fl.Atom, +m: Nat, x: Ok(Fl.Atom.fits(a)), y: Caps.fit(r, m)) -> Caps.fit(Fa.Caps.known(a, r), 1n+m):
  match r:
    case Fa.Caps{+as, +env}:
      (h, g) = y
      (held.up(as, m, h), K.and.i(Fl.Atom.fits(a), Fl.Atoms.fit(env), x, g))

def con.fit(r: Fa.Caps, -j: Nat, -i: Nat, -m: Nat, y: Caps.fit(r, m)) -> Caps.fit(Fa.Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, r), 1n+m):
  match r:
    case Fa.Caps{_, _}:
      (h, g) = y
      (({==}, h), g)

# what a block captures of the atoms as: no more, and all of it fits
def caps.fit(as: List<&2, Fl.Atom>, +i: Nat, +last: List<&2, Fl.Atom>, m: Nat, h: Held(as, m), g: Ok(Fl.Atoms.fit(last))) -> Caps.fit(Fa.Caps.of(as, i, last), m):
  match as m:
    case Nil{} _:
      ({==}, g)
    case Con{_, _} 0n:
      K.ff(Caps.fit(Fa.Caps.of(as, i, last), 0n), h)
    case Con{Fl.Atom.imm{+v}, +rest} 1n+(+p):
      (x, y) = h
      known.fit(Fa.Caps.of(rest, i, last), Fl.Atom.imm{v}, p, x, caps.fit(rest, i, last, p, y, g))
    case Con{Fl.Atom.loc{+j}, +rest} 1n+(+p):
      (_, y) = h
      con.fit(Fa.Caps.of(rest, 1n+i, last), j, i, p, caps.fit(rest, 1n+i, last, p, y, g))

# a cell holds at most three values and two more words. (Case by case: Bend counts up to
# the limit of a cell when the number of values is not known.)
def two(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, -n: Bool, x: Ok(Fl.Atom.fits(a)), y: Ok(Fl.Atoms.fit(rest)), z: Ok(n)) -> Ok(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atoms.fit(rest)), n)):
  K.and.i(Bool.and(Fl.Atom.fits(a), Fl.Atoms.fit(rest)), n, K.and.i(Fl.Atom.fits(a), Fl.Atoms.fit(rest), x, y), z)

def hold.frame(as: List<&2, Fl.Atom>, h: Held(as, 3n)) -> Ok(Fl.Atoms.hold(as, 2n)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, Nil{}}:
      (x, y) = h
      two(a, Nil{}, Nat.is_le(3n, Nt.Cell.limit()), x, {==}, {==})
    case Con{+a, Con{+b, Nil{}}}:
      (x, y) = h
      two(a, [b], Nat.is_le(4n, Nt.Cell.limit()), x, held.fit([b], 2n, y), {==})
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      (x, y) = h
      two(a, [b, c], Nat.is_le(5n, Nt.Cell.limit()), x, held.fit([b, c], 2n, y), {==})
    case Con{_, Con{_, Con{_, Con{_, _}}}}:
      (_, y) = h
      (_, z) = y
      (_, w) = z
      K.ff(Ok(Fl.Atoms.hold(as, 2n)), w)

def hold.fun(as: List<&2, Fl.Atom>, h: Held(as, 3n)) -> Ok(Fl.Atoms.hold(as, 1n)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, Nil{}}:
      (x, y) = h
      two(a, Nil{}, Nat.is_le(2n, Nt.Cell.limit()), x, {==}, {==})
    case Con{+a, Con{+b, Nil{}}}:
      (x, y) = h
      two(a, [b], Nat.is_le(3n, Nt.Cell.limit()), x, held.fit([b], 2n, y), {==})
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      (x, y) = h
      two(a, [b, c], Nat.is_le(4n, Nt.Cell.limit()), x, held.fit([b, c], 2n, y), {==})
    case Con{_, Con{_, Con{_, Con{_, _}}}}:
      (_, y) = h
      (_, z) = y
      (_, w) = z
      K.ff(Ok(Fl.Atoms.hold(as, 1n)), w)

# so many values that a block captured, and its argument
def held.way(n: Nat, h: Ok(Nat.is_le(n, 4n))) -> Ok(Fl.Held.fits(n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n+(+p):
      K.zero.succ(Ok(Fl.Held.fits(5n+p)), p, Equal.sym(Nat, 1n+p, 0n, K.le.zero(1n+p, h)))

# Constants and calls
# -------------------

def lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Co.Fit(x, False{}),
  g: @+a: Fl.Atom -> @+m: Nat -> Ok(Fl.Atom.fits(a)) -> Good(go(a, m), sg, ns),
  k: @w: (@+a: Fl.Atom -> @+m: Nat -> Ok(Fl.Atom.fits(a)) -> Good(go(a, m), sg, ns)) -> Good(rest(go), sg, ns)) -> Good(Fa.Lit.or(x, n, go, rest), sg, ns):
  match x:
    case Some{+v}:
      g(Fl.Atom.imm{v}, n, h)
    case None{}:
      k(g)

# the code of a constant, when the code that gets it is good
def lit.good(v: Cd.Val, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>,
  g: @+a: Fl.Atom -> @+m: Nat -> Ok(Fl.Atom.fits(a)) -> Good(go(a, m), sg, ns)) -> Good(Fa.Lit.code(v, n, go), sg, ns):
  match v:
    case Cd.Val.lab{+k}:
      g(Fl.Atom.imm{Fl.Val.lab{k}}, n, {==})
    case Cd.Val.tup{+q, +a, +b}:
      lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go,
        go2 => Fa.Lit.code(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), sg, ns, Co.number.fits(Cd.Val.tup{q, a, b}), g,
        w => lit.good(a, n, x => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), sg, ns,
          +x => +n2 => hx => lit.good(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, sg, ns,
            +y => +n3 => hy => (K.and.i(Fl.Atom.fits(x), Fl.Atom.fits(y), hx, hy), w(Fl.Atom.loc{n3}, 1n+n3, {==})))))
    case Cd.Val.rfl{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.opq{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.fun{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.exp{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.pap{_, _, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.nil{}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})
    case Cd.Val.con{_, _}:
      g(Fl.Atom.imm{Fl.Val.rfl{}}, n, {==})

# the code that makes the list of the values as
def list.good(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Ok(Fl.Atoms.fit(as)),
  g: @+a: Fl.Atom -> @+m: Nat -> Ok(Fl.Atom.fits(a)) -> Good(go(a, m), sg, ns)) -> Good(Fa.Atoms.list(as, n, go), sg, ns):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{Fl.Val.nil{}}, n, {==})
    case Con{+a, +rest}:
      +h2 = h
      list.good(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)}, sg, ns, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h2),
        +p => +m => hp => (K.and.i(Fl.Atom.fits(a), Fl.Atom.fits(p), K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h2), hp), g(Fl.Atom.loc{m}, 1n+m, {==})))

# the values of a call at once: they fit, and are as many as the arguments ds
def Args.fit(m: Maybe<&2, List<&2, Fl.Atom>>, +ds: List<&2, Bool>) -> Data:
  match m:
    case Some{+xs}:
      K.P2(Ok(Fl.Atoms.fit(xs)), {List.length(&2, Bool, ds) == List.length(&2, Fl.Atom, xs) : Nat})
    case None{}:
      Ok(True{})

def args.con(ok: Bool, +x: Fl.Atom, r: Maybe<&2, List<&2, Fl.Atom>>, -d: Bool, +ds: List<&2, Bool>, h: Ok(Fl.Atom.fits(x)), g: Args.fit(r, ds)) -> Args.fit(Fa.Atoms.fit.con(ok, x, r), Con{d, ds}):
  match ok r:
    case True{} Some{+xs}:
      (i, e) = g
      (K.and.i(Fl.Atom.fits(x), Fl.Atoms.fit(xs), h, i), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, ds), List.length(&2, Fl.Atom, xs), e))
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def args.fit(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, h: Ok(Fl.Atoms.fit(as))) -> Args.fit(Fa.Atoms.fit(ds, as), ds):
  match ds as:
    case Nil{} Nil{}:
      ({==}, {==})
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+x, +as2}}:
      +g = h
      args.con(Sd.Name.is_eq(q, Cd.Name.quan(d)), x, Fa.Atoms.fit(rest, as2), d, rest, K.and.l(Fl.Atom.fits(x), Fl.Atoms.fit(as2), g), args.fit(rest, as2, K.and.r(Fl.Atom.fits(x), Fl.Atoms.fit(as2), g)))
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}}:
      {==}
    case Con{_, _} Con{Fl.Atom.loc{_}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.rfl{}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.opq{}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nat{_}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.u32{_}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.odd{_}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nil{}}, _}:
      {==}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, _}:
      {==}

def or.l(a: Bool, b: Bool, h: Ok(a)) -> Ok(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Ok(b), h)

def or.r(a: Bool, -b: Bool, h: Ok(b)) -> Ok(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def known.call(+k: List<&2, Word(8n)>, +n: Nat, x: Sigs, +ns: Nm.Trie<Fc.Info>, h: Ok(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), n)), g: Fun(k, x)) -> Known(Nt.Fn.call(k), n, x, ns):
  match x:
    case Sigs{True{}, _}:
      {==}
    case Sigs{False{}, +sg}:
      or.l(Bool.and(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))), Bool.and(Nat.is_eq(n, 0n), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg))),
        K.and.i(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg)), h, g))

def known.run(+k: List<&2, Word(8n)>, x: Sigs, +ns: Nm.Trie<Fc.Info>, g: Run(k, x)) -> Known(Nt.Fn.call(k), 0n, x, ns):
  match x:
    case Sigs{True{}, _}:
      {==}
    case Sigs{False{}, +sg}:
      or.r(Bool.and(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), 0n), Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))), Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg)), g)

def known.tree(-k: List<&2, Word(8n)>, x: Sigs, -ns: Nm.Trie<Fc.Info>, g: Fun(k, x)) -> Known(Nt.Fn.tree(k), 1n, x, ns):
  match x:
    case Sigs{True{}, _}:
      {==}
    case Sigs{False{}, _}:
      g

def tree.good(+k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat, +sg: Sigs, +ns: Nm.Trie<Fc.Info>, h: Ok(Fl.Atoms.fit(as)), +g: Fun(k, sg)) ->
  Good(Fa.Atoms.list(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}), sg, ns):
  list.good(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, sg, ns, h, +p => +m => x => (K.and.i(Fl.Atom.fits(p), True{}, x, {==}), known.tree(k, sg, ns, g)))

def call.of(xs: Maybe<&2, List<&2, Fl.Atom>>, +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat, +sg: Sigs, +ns: Nm.Trie<Fc.Info>, x: Args.fit(xs, ds),
  i: @+m: Nat -> @+e: {List.length(&2, Bool, ds) == m : Nat} -> Ok(Pl.Info.takes(Nm.Trie.get(Fc.Info, k, ns), m)), h: Ok(Fl.Atoms.fit(as)), +g: Fun(k, sg)) -> Good(Fa.Call.code(xs, k, as, n), sg, ns):
  match xs:
    case Some{+xs0}:
      (y, e) = x
      (y, known.call(k, List.length(&2, Fl.Atom, xs0), sg, ns, i(List.length(&2, Fl.Atom, xs0), e), g))
    case None{}:
      tree.good(k, as, n, sg, ns, h, g)

def call.info(i: Maybe<&2, Fc.Info>, +k: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n: Nat, +sg: Sigs, +ns: Nm.Trie<Fc.Info>, +e: {Nm.Trie.get(Fc.Info, k, ns) == i : Maybe<&2, Fc.Info>},
  l: Ok(Nat.is_lt(0n, List.length(&2, Fl.Atom, as))), +h: Ok(Fl.Atoms.fit(as)), +g: Fun(k, sg)) -> Good(Fa.Call.code(Fa.Atoms.fit(Fc.Info.args(i), as), k, as, n), sg, ns):
  match i as:
    case Some{Fc.Info{+ds, +p, +q, +r, +il}} +as0:
      call.of(Fa.Atoms.fit(ds, as0), ds, k, as0, n, sg, ns, args.fit(ds, as0, h),
        +m => +e2 =>
          %Equal.sym(Maybe<&2, Fc.Info>, Nm.Trie.get(Fc.Info, k, ns), Some{Fc.Info{ds, p, q, r, il}}, e) : Ok(Pl.Info.takes(_, m))
          %e2 : Ok(Nat.is_eq(List.length(&2, Bool, ds), _))
          K.eq.refl(List.length(&2, Bool, ds)), h, g)
    case None{} Nil{}:
      K.ff(Good(Fa.Call.code(Fa.Atoms.fit(Fc.Info.args(None{}), Nil{}), k, Nil{}, n), sg, ns), l)
    case None{} Con{+a, +rest}:
      tree.good(k, Con{a, rest}, n, sg, ns, h, g)

# The parts of Code.flat
# ----------------------

def with.nice(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, x: Nice(r, sg, ns), g: @+c: Fl.Code -> Good(c, sg, ns) -> Good(f(c), sg, ns)) -> Nice(Fa.Flat.with(r, f), sg, ns):
  match r:
    case Fa.Flat{+c, _, _}:
      (h, i) = x
      (Fk.with.any(z => Good(z, sg, ns), c, f, {==}, g(c, h)), i)

def or.of.nice(r: Fa.Flat, +c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, x: Nice(r, sg, ns), h: Good(c, sg, ns), g: @+c: Fl.Code -> @+d: Fl.Code -> Good(c, sg, ns) -> Good(d, sg, ns) -> Good(f(c, d), sg, ns)) ->
  Nice(Fa.Flat.or.of(r, c, f), sg, ns):
  match r:
    case Fa.Flat{+d, _, _}:
      (i, j) = x
      (Fk.or.any(z => Good(z, sg, ns), c, d, f, {==}, g(c, d, h, i)), j)

def or.nice(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, x: Nice(r, sg, ns),
  k: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Goods(bs, sg, ns) -> Nice(next(bs, u), sg, ns), g: @+c: Fl.Code -> @+d: Fl.Code -> Good(c, sg, ns) -> Good(d, sg, ns) -> Good(f(c, d), sg, ns)) -> Nice(Fa.Flat.or(r, next, f), sg, ns):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      or.of.nice(next(bs, u), c, f, sg, ns, k(bs, u, i), h, g)

def way.fits(w: Fl.Way, +n: Nat, h: Ok(Nat.is_le(n, 4n))) -> Ok(Fl.Way.fits(w, n)):
  match w:
    case Fl.Way.run{}:
      K.le.trans(n, 4n, Nu.n39(), h, {==})
    case Fl.Way.fun{_}:
      held.way(n, h)
    case Fl.Way.exp{}:
      held.way(n, h)
    case Fl.Way.frame{}:
      held.way(n, h)

def block.nice(r: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +n: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, x: Nice(r, sg, ns), y: Ok(Nat.is_le(n, 4n)),
  g: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> Goods(bs, sg, ns) -> Nice(next(f, bs, u), sg, ns)) -> Nice(Fa.Flat.block(r, o, w, n, next), sg, ns):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      (h, i) = x
      g(Fa.Place.fn(o, u), Con{Fl.Block{Fa.Place.fn(o, u), w, n, c}, bs}, 1n+u, ((way.fits(w, n, y), h), i))

def push.nice(r: Fa.Caps, +o: Fa.Place, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Caps.fit(r, 3n),
  x: @+as: List<&2, Fl.Atom> -> @+n: Nat -> Ok(Fl.Atoms.fit(as)) -> Nice(body(as, n), sg, ns), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Goods(bs, sg, ns) -> Nice(rest(bs, u), sg, ns)) -> Nice(Fa.Flat.push(r, o, body, rest), sg, ns):
  match r:
    case Fa.Caps{+as, +env}:
      (i0, j) = h
      +i = i0
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.nice(body(env, n), o, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), sg, ns, x(env, n, j), held.few(as, 3n, i),
        +f => +bs => +u => y => with.nice(rest(bs, u), c => Fl.Code.push{f, as, c}, sg, ns, g(bs, u, y), +c => z => (hold.frame(as, i), z)))

def hold.nice(as: List<&2, Fl.Atom>, w: Fl.Val, -o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, x: Ok(Fl.Val.is_flat(w)), y: Ok(Fl.Op.fits(o)),
  g: @+a: Fl.Atom -> @+k: Nat -> Ok(Fl.Atom.fits(a)) -> Nice(rest(a, k), sg, ns)) -> Nice(Fa.Flat.hold(as, w, o, n, rest), sg, ns):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{w}, n, x)
    case Con{_, _}:
      with.nice(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, sg, ns, g(Fl.Atom.loc{n}, 1n+n, {==}), +c => z => (y, z))

def clo.nice(r: Fa.Caps, +o: Fa.Place, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Caps.fit(r, 3n),
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Ok(Fl.Atoms.fit(as)) -> Nice(body(as, k), sg, ns),
  g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Goods(bs, sg, ns) -> @+a: Fl.Atom -> @+k: Nat -> Ok(Fl.Atom.fits(a)) -> Nice(rest(bs, u, a, k), sg, ns)) -> Nice(Fa.Flat.clo(r, o, d, n, body, rest), sg, ns):
  match r:
    case Fa.Caps{+as, +env}:
      (i0, j) = h
      +i = i0
      +k = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.nice(body(env, k), o, Fl.Way.fun{d}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)), sg, ns, x(env, k, j), held.few(as, 3n, i),
        +f => +bs => +u => y => hold.nice(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u), sg, ns, {==}, hold.fun(as, i), g(bs, u, y)))

def exp.nice(r: Fa.Caps, +o: Fa.Place, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Caps.fit(r, 3n),
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Ok(Fl.Atoms.fit(as)) -> Nice(body(as, k), sg, ns),
  g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Goods(bs, sg, ns) -> @+a: Fl.Atom -> @+k: Nat -> Ok(Fl.Atom.fits(a)) -> Nice(rest(bs, u, a, k), sg, ns)) -> Nice(Fa.Flat.exp(r, o, n, body, rest), sg, ns):
  match r:
    case Fa.Caps{+as, +env}:
      (i0, j) = h
      +i = i0
      +k = List.length(&2, Fl.Atom, as)
      block.nice(body(env, k), o, Fl.Way.exp{}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)), sg, ns, x(env, k, j), K.le.trans(k, 3n, 4n, held.few(as, 3n, i), {==}),
        +f => +bs => +u => y => hold.nice(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u), sg, ns, {==}, hold.fun(as, i), g(bs, u, y)))

def open.nice(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Sym.fits(s),
  g: @+a: Fa.Sym -> @+b: Fa.Sym -> @+k: Nat -> Sym.fits(a) -> Sym.fits(b) -> Nice(body(a, b, k), sg, ns)) -> Nice(Fa.Flat.open(s, n, body), sg, ns):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      (i, j) = h
      g(a, b, n, i, j)
    case Fa.Sym.atom{a}:
      +h2 = h
      with.nice(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, sg, ns, g(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n, {==}, {==}), +c => z => (h2, z))

def split.if(b: Bool, -q: Bool, -a: Fl.Atom, -d: Fl.Code, -sg: Sigs, -ns: Nm.Trie<Fc.Info>, h: Ok(Fl.Atom.fits(a)), g: Good(d, sg, ns)) -> Good(Fa.Split.code.if(b, q, a, d), sg, ns):
  match b:
    case True{}:
      (h, g)
    case False{}:
      (h, g)

# Codes
# -----

# what a block captures of the naive atoms as
def caps.of(+env: Fa.Env(), +as: List<&2, Cd.Atom>, +i: Nat, +last: List<&2, Fl.Atom>, h: Env.fits(env), f: Few(as), g: Ok(Fl.Atoms.fit(last))) -> Caps.fit(Fa.Caps.of(Fa.Atoms.flat(env, as), i, last), 3n):
  +xs = Fa.Atoms.flat(env, as)
  caps.fit(xs, i, last, 3n, held.of(xs, 3n, atoms.fit(env, as, h),
    %Equal.sym(Nat, List.length(&2, Fl.Atom, xs), List.length(&2, Cd.Atom, as), atoms.length(env, as)) : Ok(Nat.is_le(_, 3n))
    f), g)

def flat.nice(c: Cd.Code, +h: Nt.Home, +sg: Sigs, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, k: Calm(c, sg), +e: Env.fits(env), +b: Goods(bs, sg, ns)) ->
  Nice(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, bs, u), sg, ns):
  match c:
    case Cd.Code.ret{+a}:
      (atom.fits(env, a, e), b)
    case Cd.Code.lit{+v}:
      (lit.good(v, n, a => m => Fl.Code.ret{a}, sg, ns, +a => +m => x => x), b)
    case Cd.Code.eval{+a}:
      (atom.fits(env, a, e), b)
    case Cd.Code.app{_, +f, +x}:
      ((atom.fits(env, f, e), atom.fits(env, x, e)), b)
    case Cd.Code.apply{_, +f, +x}:
      ((atom.fits(env, f, e), atom.fits(env, x, e)), b)
    case Cd.Code.min{+f, +x}:
      ((atom.fits(env, f, e), atom.fits(env, x, e)), b)
    case Cd.Code.call{+j, +as}:
      (l, g) = k
      +xs = Fa.Atoms.flat(env, as)
      (call.info(Nm.Trie.get(Fc.Info, j, ns), j, xs, n, sg, ns, {==},
        %Equal.sym(Nat, List.length(&2, Fl.Atom, xs), List.length(&2, Cd.Atom, as), atoms.length(env, as)) : Ok(Nat.is_lt(0n, _))
        l, atoms.fit(env, as, e), g), b)
    case Cd.Code.jump{+j}:
      (({==}, known.run(j, sg, ns, k)), b)
    case Cd.Code.stuck{}:
      ({==}, b)
    case Cd.Code.push{+f, +as, +d}:
      (l, k2) = k
      (kf, kd) = k2
      push.nice(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), Fa.Place{h, ns}, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs2, u2), sg, ns,
        caps.of(env, as, 1n, [Fl.Atom.loc{0n}], e, l, {==}), +as2 => +n2 => y => flat.nice(f, h, sg, ns, Fa.Env.of(as2), n2, bs, u, kf, of.fits(as2, y), b), +bs2 => +u2 => +y => flat.nice(d, h, sg, ns, env, n, bs2, u2, kd, e, y))
    case Cd.Code.tup{+q, +a, +a2, +d}:
      +x = K.and.i(Fl.Atom.fits(Fa.Atom.flat(env, a)), Fl.Atom.fits(Fa.Atom.flat(env, a2)), atom.fits(env, a, e), atom.fits(env, a2, e))
      with.nice(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, a2)}, d2}, sg, ns,
        flat.nice(d, h, sg, ns, Fa.Env.level(env, n), 1n+n, bs, u, k, push.fits(env, Fa.Sym.atom{Fl.Atom.loc{n}}, e, {==}), b), +c => z => (x, z))
    case Cd.Code.con{+a, +a2, +d}:
      +s = {Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, a2)} : Fa.Sym}
      +x = K.and.i(Fl.Atom.fits(Fa.Atom.flat(env, a)), Fl.Atom.fits(Fa.Atom.flat(env, a2)), atom.fits(env, a, e), atom.fits(env, a2, e))
      with.nice(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, s), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, a2)}, d2}, sg, ns,
        flat.nice(d, h, sg, ns, Fa.Env.push(env, s), 1n+n, bs, u, k, push.fits(env, s, e, (sym.fits(env, a, e), sym.fits(env, a2, e))), b), +c => z => (x, z))
    case Cd.Code.clo{+l, +f, +as, +d}:
      (few, k2) = k
      (kf, kd) = k2
      clo.nice(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), Fa.Place{h, ns}, l, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), sg, ns, caps.of(env, as, 1n, [Fl.Atom.loc{0n}], e, few, {==}),
        +as2 => +n2 => y => flat.nice(f, h, sg, ns, Fa.Env.of(as2), n2, bs, u, kf, of.fits(as2, y), b), +bs2 => +u2 => +y => +a => +n2 => z => flat.nice(d, h, sg, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, kd, push.fits(env, Fa.Sym.atom{a}, e, z), y))
    case Cd.Code.exp{+f, +as, +d}:
      (few, k2) = k
      (kf, kd) = k2
      exp.nice(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), Fa.Place{h, ns}, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), sg, ns, caps.of(env, as, 0n, Nil{}, e, few, {==}),
        +as2 => +n2 => y => flat.nice(f, h, sg, ns, Fa.Env.of(as2), n2, bs, u, kf, of.fits(as2, y), b), +bs2 => +u2 => +y => +a => +n2 => z => flat.nice(d, h, sg, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, kd, push.fits(env, Fa.Sym.atom{a}, e, z), y))
    case Cd.Code.pap{+j, +l, +a, +d}:
      +x = two(Fa.Atom.flat(env, a), Nil{}, Nat.is_le(2n, Nt.Cell.limit()), atom.fits(env, a, e), {==}, {==})
      with.nice(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, l), [Fa.Atom.flat(env, a)]}, d2}, sg, ns,
        flat.nice(d, h, sg, ns, Fa.Env.level(env, n), 1n+n, bs, u, k, push.fits(env, Fa.Sym.atom{Fl.Atom.loc{n}}, e, {==}), b), +c => z => (x, z))
    case Cd.Code.cut{+as, +d}:
      flat.nice(d, h, sg, ns, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u, k, cut.fits(as, env, Lv.Levels.none(Fa.Sym), e, {==}), b)
    case Cd.Code.open{+a, +d}:
      open.nice(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), sg, ns, sym.fits(env, a, e),
        +s => +t => +n2 => y => z => flat.nice(d, h, sg, ns, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u, k, push.fits(Fa.Env.push(env, s), t, push.fits(env, s, e, y), z), b))
    case Cd.Code.split{+q, +a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(2n, n, env), 2n+n, bs, u)
      +x = atom.fits(env, a, e)
      Fk.apart.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2)), ({==}, b),
        with.nice(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2), sg, ns, flat.nice(d, h, sg, ns, Fa.Env.levels(2n, n, env), 2n+n, bs, u, k, levels.fit(2n, n, env, e), b),
          +c => z => split.if(Fa.Code.needs_pair(c, n, 8n), q, Fa.Atom.flat(env, a), c, sg, ns, x, z)))
    case Cd.Code.unpair{+a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(3n, n, env), 3n+n, bs, u)
      +x = atom.fits(env, a, e)
      Fk.apart.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}), ({==}, b),
        with.nice(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}, sg, ns, flat.nice(d, h, sg, ns, Fa.Env.levels(3n, n, env), 3n+n, bs, u, k, levels.fit(3n, n, env, e), b), +c => z => (x, z)))
    case Cd.Code.data{+a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      +x = atom.fits(env, a, e)
      +y = flat.nice(d, h, sg, ns, env, n, bs, u, k, e, b)
      Fk.test.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), v => Fl.Val.is_data(v), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, ({==}, b), y,
        with.nice(r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, sg, ns, y, +c => z => (x, z)))
    case Cd.Code.rfl{+a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      +x = atom.fits(env, a, e)
      +y = flat.nice(d, h, sg, ns, env, n, bs, u, k, e, b)
      Fk.test.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), v => Fa.Val.is_rfl(v), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, ({==}, b), y,
        with.nice(r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, sg, ns, y, +c => z => (x, z)))
    case Cd.Code.more{+a, +c1, +c2}:
      (k1, k20) = k
      +k2 = k20
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      +x = atom.fits(env, a, e)
      +y = flat.nice(c1, h, sg, ns, env, n, bs, u, k1, e, b)
      Fk.more.any(z => Nice(z, sg, ns), Fa.Env.sym(env, a), z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}), y, flat.nice(c2, h, sg, ns, env, n, bs, u, k2, e, b),
        or.nice(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}, sg, ns, y, +bs2 => +u2 => +w => flat.nice(c2, h, sg, ns, env, n, bs2, u2, k2, e, w),
          +ch => +cm => p => q => (x, (p, q))))
    case Cd.Code.mat{+a, +j, +c1, +c2}:
      (k1, k20) = k
      +k2 = k20
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      +x = atom.fits(env, a, e)
      +y = flat.nice(c1, h, sg, ns, env, n, bs, u, k1, e, b)
      Fk.mat.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), j, bs, u, z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), j, ch, cm}), ({==}, b), y, flat.nice(c2, h, sg, ns, env, n, bs, u, k2, e, b),
        or.nice(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), j, ch, cm}, sg, ns, y, +bs2 => +u2 => +w => flat.nice(c2, h, sg, ns, env, n, bs2, u2, k2, e, w),
          +ch => +cm => p => q => (x, (p, q))))
    case Cd.Code.case{+a, +j, +l, +c1, +c2}:
      (k1, k2) = k
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u)
      +x = atom.fits(env, a, e)
      Fk.apart.any(z => Nice(z, sg, ns), Fa.Atom.flat(env, a), bs, u,
        z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, j, l, ch, Fl.Code.stuck{}, cm}}), ({==}, b),
        or.nice(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, j, l, ch, Fl.Code.stuck{}, cm}}, sg, ns,
          flat.nice(c1, h, sg, ns, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u, k1, levels.fit(l, 1n+n, env, e), b), +bs2 => +u2 => +w => flat.nice(c2, h, sg, ns, env, 1n+n, bs2, u2, k2, e, w),
          +ch => +cm => p => q => (x, ({==}, (p, ({==}, q))))))
