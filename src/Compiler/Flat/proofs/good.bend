# flat: each instruction of a plain block can be written, and each jump is known
# ==============================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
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

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# What is right
# -------------

# a jump to f with n values goes to the calls or the code of a def of the book, or to the
# block of the runtime that joins two lists
def Known(+f: Nt.Fn, +n: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Data:
  Ok(Pl.Jump.is_known(Pl.Jump{f, n}, Nil{}, sg, ns))

# Select can write the instructions of c, but for the words that they ask for (Code.fits),
# and its jumps are known
def Good(c: Fl.Code, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Data:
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
    # Flat makes none of these two
    case Fl.Code.num{_, _, _, _}:
      Ok(False{})
    case Fl.Code.test{_, _, _, _, _}:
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

def Goods(bs: List<&2, Fl.Block>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Data:
  match bs:
    case Nil{}:
      Ok(True{})
    case Con{Fl.Block{_, w, n, c}, rest}:
      K.P2(K.P2(Ok(Fl.Way.fits(w, n)), Good(c, sg, ns)), Goods(rest, sg, ns))

def Nice(r: Fa.Flat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> Data:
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
def Calm(c: Cd.Code, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match c:
    case Cd.Code.call{k, as}:
      K.P2(Ok(Nat.is_lt(0n, List.length(&2, Cd.Atom, as))), Ok(Pl.Sig.is_fun(Nm.Trie.get(Nv.Sig, k, sg))))
    case Cd.Code.jump{k}:
      Ok(Pl.Sig.is_run(Nm.Trie.get(Nv.Sig, k, sg)))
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

# a cell holds at most three values and two more words
def hold.fits(as: List<&2, Fl.Atom>, +i: Nat, h: Held(as, 3n), g: Ok(Nat.is_le(Nat.add(i, 3n), Nt.Cell.limit()))) -> Ok(Fl.Atoms.hold(as, i)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      (x, y0) = h
      +y = y0
      +n = List.length(&2, Fl.Atom, rest)
      K.and.i(Bool.and(Fl.Atom.fits(a), Fl.Atoms.fit(rest)), Nat.is_le(Nat.add(i, 1n+n), Nt.Cell.limit()), K.and.i(Fl.Atom.fits(a), Fl.Atoms.fit(rest), x, held.fit(rest, 2n, y)),
        K.le.trans(Nat.add(i, 1n+n), Nat.add(i, 3n), Nt.Cell.limit(), K.le.mono(i, 1n+n, 3n, held.few(rest, 2n, y)), g))

def held.way(n: Nat, h: Ok(Nat.is_le(n, 4n))) -> Ok(Fl.Held.fits(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.trans(2n+p, 5n, Nt.Cell.limit(), h, {==})
