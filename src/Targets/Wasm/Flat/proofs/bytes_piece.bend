# flat: the bytes of a code that is put together from pieces
# ==========================================================
#
# What Emit writes for an instruction is a list of pieces (Pc). Put.all gives the code, and
# Cost.all counts its bytes as a linear expression, which Naive/proofs/lin.bend can compare. all:
# the code has no more bytes than that.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Link/impl.bend as Lk
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ../../../../Compiler/Flat/proofs/bytes.bend as By

def Is() -> Data:
  List<&2, Em.Instr>

def Z(xs: Is()) -> Nat:
  Sc.Code.size(xs)

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Where a code is
# ---------------

# the register hp: in its global, or in the local h, less the bytes of the new cells
type Reg is Data:
  Reg.global{}
  Reg.local{h: U32}

def Reg.hp(w: Reg, p: Nat) -> Em.Hp:
  match w:
    case Reg.global{}:
      Em.Hp.global{}
    case Reg.local{h}:
      Em.Hp.local{h, U32.from_nat(p)}

# t: the local for a word that is used twice; p: the bytes of the new cells
def Here(t: U32, w: Reg, p: Nat) -> Em.At:
  Em.At{t, Reg.hp(w, p)}

def Reg.ok(w: Reg, r: Nat) -> Data:
  match w:
    case Reg.global{}:
      Unit
    case Reg.local{h}:
      {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}

# late: there may be new cells, and before a call the code pays By.Late for their p bytes
def Some(late: Bool, p: Nat) -> Data:
  match late:
    case False{}:
      {p == 0n : Nat}
    case True{}:
      Unit

# o bytes are enough for p, as a constant and as an offset, and for the offsets of the next words
def Pend(+o: Nat, +p: Nat) -> Data:
  K.P2({Nat.is_le(2n, o) == True{} : Bool}, K.P2({Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(p)), o) == True{} : Bool},
    K.P2({Nat.is_le(Lk.Uleb.room(U32.from_nat(p)), o) == True{} : Bool}, K.P2({Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), o) == True{} : Bool}, {Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), o) == True{} : Bool}))))

# Words that are cheap to push
# ----------------------------

# the bytes of the index j
def Idx(j: Nat) -> Nat:
  Lk.Uleb.room(U32.from_nat(j))

# x is a local, and it takes at most n bytes to push its array as a tree
def Tree.cheap(x: Nt.Exp, +n: Nat) -> Data:
  match x:
    case Nt.Exp.loc{j}:
      {Nat.is_le(100n+Nat.mul(3n, Idx(j)), n) == True{} : Bool}
    case _:
      Empty

# it takes at most n bytes to push e
def Cheap(e: Nt.Exp, +n: Nat) -> Data:
  match e:
    case Nt.Exp.loc{j}:
      {Nat.is_le(1n+Idx(j), n) == True{} : Bool}
    case Nt.Exp.load{Nt.Exp.loc{j}, i}:
      K.P2({Nat.is_lt(i, 16n) == True{} : Bool}, {Nat.is_le(5n+Idx(j), n) == True{} : Bool})
    case Nt.Exp.imm{v}:
      {Nat.is_le(Z(Em.Wd.put(v, Nil{})), n) == True{} : Bool}
    case Nt.Exp.if{o, +x, y, a, b}:
      K.P2({Nt.Exp.if{o, x, y, a, b} == Sl.Exp.tree(x) : Nt.Exp}, Tree.cheap(x, n))
    case _:
      Empty

# Pieces
# ------

type Pc is Data:
  Pc.op{o: Em.Opcode}
  Pc.i32{x: U32}
  # a constant that Bend can count, and one of at most n bytes
  Pc.i64{hi: U32, lo: U32}
  Pc.num{hi: U32, lo: U32, n: Nat}
  Pc.mask{m: Em.Mask}
  Pc.ctor{k: List<&2, Word(8n)>, flags: U32, lo: U32}
  Pc.kind{k: List<&2, Word(8n)>}
  # the word w, of at most n bytes
  Pc.word{w: Nt.Wd, n: Nat}
  Pc.get{i: U32}
  Pc.tee{i: U32}
  # set the next local l: the number v says the bytes of its index
  Pc.bind{l: Nat, v: Nat}
  Pc.reg{i: U32}
  Pc.reg_set{i: U32}
  # the offset a has at most n bytes; as many as an offset has
  Pc.load{a: U32, n: Nat}
  Pc.store{a: U32}
  Pc.call{u: U32}
  Pc.jump{f: Nt.Fn, n: Nat}
  Pc.goto{t: U32}
  Pc.if{a: List<&2, Pc>, b: List<&2, Pc>}
  Pc.when{a: List<&2, Pc>}
  # the word e, of at most as many bytes as the number v says
  Pc.exp{e: Nt.Exp, v: Nat}
  # the code xs to the end
  Pc.code{xs: List<&2, Em.Instr>, v: Nat}
  # before a call, and after it
  Pc.save{}
  Pc.back{}
  # all of hp in its local, where there are no new cells
  Pc.fill{}

# the code of the pieces, then x
def Put.all(ps: List<&2, Pc>, +t: U32, +w: Reg, +p: Nat, x: Is()) -> Is():
  match ps:
    case Nil{}:
      x
    case Con{Pc.op{o}, rest}:
      Con{Em.Instr.op{o}, Put.all(rest, t, w, p, x)}
    case Con{Pc.i32{y}, rest}:
      Con{Em.Instr.i32{y}, Put.all(rest, t, w, p, x)}
    case Con{Pc.i64{hi, lo}, rest}:
      Con{Em.Instr.i64{hi, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.num{hi, lo, _}, rest}:
      Con{Em.Instr.i64{hi, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.mask{m}, rest}:
      Con{Em.Instr.mask{m}, Put.all(rest, t, w, p, x)}
    case Con{Pc.ctor{k, flags, lo}, rest}:
      Con{Em.Instr.ctor{k, flags, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.kind{k}, rest}:
      Con{Em.Instr.kind{k}, Put.all(rest, t, w, p, x)}
    case Con{Pc.word{v, _}, rest}:
      Em.Wd.put(v, Put.all(rest, t, w, p, x))
    case Con{Pc.get{i}, rest}:
      Con{Em.Instr.get{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.tee{i}, rest}:
      Con{Em.Instr.tee{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.bind{k, _}, rest}:
      Con{Em.Instr.set{U32.from_nat(k)}, Put.all(rest, t, w, p, x)}
    case Con{Pc.reg{i}, rest}:
      Con{Em.Instr.reg{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.reg_set{i}, rest}:
      Con{Em.Instr.reg_set{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.load{a, _}, rest}:
      Con{Em.Instr.load{a}, Put.all(rest, t, w, p, x)}
    case Con{Pc.store{a}, rest}:
      Con{Em.Instr.store{a}, Put.all(rest, t, w, p, x)}
    case Con{Pc.call{u}, rest}:
      Con{Em.Instr.call{u}, Put.all(rest, t, w, p, x)}
    case Con{Pc.jump{f, _}, rest}:
      Con{Em.Instr.jump{f}, Put.all(rest, t, w, p, x)}
    case Con{Pc.goto{y}, rest}:
      Con{Em.Instr.goto{y}, Put.all(rest, t, w, p, x)}
    case Con{Pc.if{a, b}, rest}:
      Con{Em.Instr.if{Put.all(a, t, w, p, Nil{}), Put.all(b, t, w, p, Nil{})}, Put.all(rest, t, w, p, x)}
    case Con{Pc.when{a}, rest}:
      Con{Em.Instr.when{Put.all(a, t, w, p, Nil{})}, Put.all(rest, t, w, p, x)}
    case Con{Pc.exp{e, _}, rest}:
      Em.Exp.put(e, Here(t, w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.code{xs, _}, _}:
      xs
    case Con{Pc.save{}, rest}:
      Em.Hp.save(Reg.hp(w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.back{}, rest}:
      Em.Hp.load(Reg.hp(w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.fill{}, rest}:
      Em.Hp.fill(Reg.hp(w, 0n), Put.all(rest, t, w, p, x))

# their bytes. The numbers 0, 1 and 2 are Late, r and o
def Cost.all(ps: List<&2, Pc>) -> Li.Ex:
  match ps:
    case Nil{}:
      Li.Ex.k{0n}
    case Con{Pc.op{_}, rest}:
      Li.Ex.add{Li.Ex.k{1n}, Cost.all(rest)}
    case Con{Pc.i32{_}, rest}:
      Li.Ex.add{Li.Ex.k{2n}, Cost.all(rest)}
    case Con{Pc.i64{hi, lo}, rest}:
      Li.Ex.add{Li.Ex.k{1n+Sc.Sleb.room(10n, hi, lo)}, Cost.all(rest)}
    case Con{Pc.num{_, _, n}, rest}:
      Li.Ex.add{Li.Ex.k{1n+n}, Cost.all(rest)}
    case Con{Pc.mask{m}, rest}:
      Li.Ex.add{Li.Ex.k{1n+Sc.Mask.size(m)}, Cost.all(rest)}
    case Con{Pc.ctor{_, _, _}, rest}:
      Li.Ex.add{Li.Ex.k{11n}, Cost.all(rest)}
    case Con{Pc.kind{_}, rest}:
      Li.Ex.add{Li.Ex.k{5n}, Cost.all(rest)}
    case Con{Pc.word{_, n}, rest}:
      Li.Ex.add{Li.Ex.k{n}, Cost.all(rest)}
    case Con{Pc.get{_}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Cost.all(rest)}
    case Con{Pc.tee{_}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Cost.all(rest)}
    case Con{Pc.bind{_, v}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{v}}, Cost.all(rest)}
    case Con{Pc.reg{_}, rest}:
      Li.Ex.add{Li.Ex.k{2n}, Cost.all(rest)}
    case Con{Pc.reg_set{_}, rest}:
      Li.Ex.add{Li.Ex.k{2n}, Cost.all(rest)}
    case Con{Pc.load{_, n}, rest}:
      Li.Ex.add{Li.Ex.k{2n+n}, Cost.all(rest)}
    case Con{Pc.store{_}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Cost.all(rest)}
    case Con{Pc.call{u}, rest}:
      Li.Ex.add{Li.Ex.k{1n+Lk.Uleb.room(u)}, Cost.all(rest)}
    case Con{Pc.jump{_, n}, rest}:
      Li.Ex.add{Li.Ex.k{1n+n}, Cost.all(rest)}
    case Con{Pc.goto{y}, rest}:
      Li.Ex.add{Li.Ex.k{2n+Lk.Uleb.room(y)}, Cost.all(rest)}
    case Con{Pc.if{a, b}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Cost.all(a), Cost.all(b)}}, Cost.all(rest)}
    case Con{Pc.when{a}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Cost.all(a)}, Cost.all(rest)}
    case Con{Pc.exp{_, v}, rest}:
      Li.Ex.add{Li.Ex.v{v}, Cost.all(rest)}
    case Con{Pc.code{_, v}, rest}:
      Li.Ex.add{Li.Ex.v{v}, Cost.all(rest)}
    case Con{Pc.save{}, rest}:
      Li.Ex.add{Li.Ex.v{0n}, Cost.all(rest)}
    case Con{Pc.back{}, rest}:
      Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Cost.all(rest)}
    case Con{Pc.fill{}, rest}:
      Li.Ex.add{Li.Ex.k{0n}, Cost.all(rest)}

# what the pieces say of their numbers. env: the numbers; r: the bytes of the index of a local
def All.ok(ps: List<&2, Pc>, +r: Nat, +o: Nat, +env: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pc.num{hi, lo, n}, rest}:
      K.P2({Nat.is_le(Sc.Sleb.room(10n, hi, lo), n) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.word{v, n}, rest}:
      K.P2({Nat.is_le(Z(Em.Wd.put(v, Nil{})), n) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.get{i}, rest}:
      K.P2({Nat.is_le(Lk.Uleb.room(i), r) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.tee{i}, rest}:
      K.P2({Nat.is_le(Lk.Uleb.room(i), r) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.bind{k, v}, rest}:
      K.P2({Lk.Uleb.room(U32.from_nat(k)) == Li.nth(env, v) : Nat}, All.ok(rest, r, o, env))
    case Con{Pc.load{a, n}, rest}:
      K.P2({Nat.is_le(Lk.Uleb.room(a), n) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.store{a}, rest}:
      K.P2({Nat.is_le(Lk.Uleb.room(a), o) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.jump{f, n}, rest}:
      K.P2({Nat.is_le(Sc.Fn.size(f), n) == True{} : Bool}, All.ok(rest, r, o, env))
    case Con{Pc.if{a, b}, rest}:
      K.P2(All.ok(a, r, o, env), K.P2(All.ok(b, r, o, env), All.ok(rest, r, o, env)))
    case Con{Pc.when{a}, rest}:
      K.P2(All.ok(a, r, o, env), All.ok(rest, r, o, env))
    case Con{Pc.exp{e, v}, rest}:
      K.P2(Cheap(e, Li.nth(env, v)), All.ok(rest, r, o, env))
    case Con{Pc.code{xs, v}, _}:
      {Nat.is_le(Z(xs), Li.nth(env, v)) == True{} : Bool}
    case Con{_, rest}:
      All.ok(rest, r, o, env)

# Sums
# ----

# a code of a bytes before x
def lead(+a: Nat, +b: Nat, +x: Nat, +c: Nat, +z: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(x, Nat.add(c, z)) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, x), Nat.add(Nat.add(b, c), z)) == True{} : Bool}:
  Li.lin([a, b, x, c, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

# two ways a and b, and then x; one way a, and then x
def ways(+a: Nat, +ca: Nat, +b: Nat, +cb: Nat, +x: Nat, +c: Nat, +z: Nat, h: {Nat.is_le(a, Nat.add(ca, 0n)) == True{} : Bool}, i: {Nat.is_le(b, Nat.add(cb, 0n)) == True{} : Bool}, g: {Nat.is_le(x, Nat.add(c, z)) == True{} : Bool}) ->
  {Nat.is_le(2n+Nat.add(a, 1n+Nat.add(b, 1n+x)), Nat.add(Nat.add(4n+Nat.add(ca, cb), c), z)) == True{} : Bool}:
  Li.lin([a, ca, b, cb, x, c, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}],
    Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}, {==}, (h, (i, (g, {==}))))

def way(+a: Nat, +ca: Nat, +x: Nat, +c: Nat, +z: Nat, h: {Nat.is_le(a, Nat.add(ca, 0n)) == True{} : Bool}, g: {Nat.is_le(x, Nat.add(c, z)) == True{} : Bool}) -> {Nat.is_le(2n+Nat.add(a, 1n+x), Nat.add(Nat.add(3n+ca, c), z)) == True{} : Bool}:
  Li.lin([a, ca, x, c, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}],
    Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

# n bytes are enough for a before nothing: so they are before x
def tail(+a: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(Nat.add(a, 0n), n) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, x), Nat.add(n, x)) == True{} : Bool}:
  Li.lin([a, n, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def tail.le(+a: Nat, +n: Nat, +x: Nat, h: {Nat.is_le(a, n) == True{} : Bool}) -> {Nat.is_le(3n+Nat.add(a, x), Nat.add(3n+n, x)) == True{} : Bool}:
  Li.lin([a, n, x], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (h, {==}))

def goto.add(+a: Nat, +x: Nat, +c: Nat, +z: Nat, g: {Nat.is_le(x, Nat.add(c, z)) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, 1n+x), Nat.add(Nat.add(2n+a, c), z)) == True{} : Bool}:
  Li.lin([a, x, c, z], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (g, {==}))

# a code to the end
def last(+a: Nat, +n: Nat, +c: Nat, +z: Nat, h: {Nat.is_le(a, n) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(Nat.add(n, c), z)) == True{} : Bool}:
  Li.lin([a, n, c, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (h, {==}))

# Words
# -----

def ref.put(+hi: U32, f: Nt.Fn, +x: Is(), +n: Nat, h: {Nat.is_le(Z(Em.Ref.put(hi, f, Nil{})), n) == True{} : Bool}) -> {Nat.is_le(Z(Em.Ref.put(hi, f, x)), Nat.add(n, Z(x))) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      tail(5n+Sc.High.size(hi), n, Z(x), h)
    case Nt.Fn.rt{+u}:
      tail(1n+Sc.Sleb.room(10n, hi, U32.from_nat(u)), n, Z(x), h)

def const.put(+hi: U32, +lo: U32, +x: Is(), +n: Nat, h: {Nat.is_le(Z(Em.I64(hi, lo, Nil{})), n) == True{} : Bool}) -> {Nat.is_le(Z(Em.I64(hi, lo, x)), Nat.add(n, Z(x))) == True{} : Bool}:
  tail(1n+Sc.Sleb.room(10n, hi, lo), n, Z(x), h)

def ptr.put(c: Nt.Cell, +d: Bool, u: Bool, +a: U32, +x: Is(), +n: Nat, h: {Nat.is_le(Z(Em.Ptr.put(c, d, u, a, Nil{})), n) == True{} : Bool}) -> {Nat.is_le(Z(Em.Ptr.put(c, d, u, a, x)), Nat.add(n, Z(x))) == True{} : Bool}:
  match c:
    case Nt.Cell.ctor{_, _}:
      match u:
        case False{}:
          tail(11n, n, Z(x), h)
        case True{}:
          tail(11n, n, Z(x), h)
    case Nt.Cell.pair{+q}:
      match u:
        case False{}:
          const.put(Em.Hi(Em.Kind.pair(q), Em.Wd.ptr.flags(d, 2n)), a, x, n, h)
        case True{}:
          const.put(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), a, x, n, h)
    case Nt.Cell.con{}:
      match u:
        case False{}:
          const.put(Em.Hi(Em.Kind.con(), Em.Wd.ptr.flags(d, 2n)), a, x, n, h)
        case True{}:
          const.put(Em.Hi(Em.Kind.con(), U32.or(64, Em.Wd.ptr.flags(d, 2n))), a, x, n, h)
    case Nt.Cell.fun{}:
      match u:
        case False{}:
          const.put(Em.Hi(Em.Kind.fun(), Em.Wd.ptr.flags(d, 0n)), a, x, n, h)
        case True{}:
          const.put(Em.Hi(Em.Kind.fun(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), a, x, n, h)
    case Nt.Cell.exp{}:
      match u:
        case False{}:
          const.put(Em.Hi(Em.Kind.exp(), Em.Wd.ptr.flags(d, 0n)), a, x, n, h)
        case True{}:
          const.put(Em.Hi(Em.Kind.exp(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), a, x, n, h)
    case Nt.Cell.frame{}:
      match u:
        case False{}:
          const.put(Em.Hi(Em.Kind.frame(), Em.Wd.ptr.flags(d, 0n)), a, x, n, h)
        case True{}:
          const.put(Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), a, x, n, h)

# The bytes of the constants that are long: each is counted here only

def big.label() -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.label(), 0), 0), 7n) == True{} : Bool}:
  {==}

def big.nat() -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.nat(), 0), 0), 7n) == True{} : Bool}:
  {==}

def big.nat.data() -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.nat(), Em.Flag.data()), 1), 7n) == True{} : Bool}:
  {==}

def big.bool() -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(33, 0), 0), 7n) == True{} : Bool}:
  {==}

def big.one() -> {Nat.is_le(Sc.Sleb.room(10n, Em.Hi(1, 0), 0), 6n) == True{} : Bool}:
  {==}

def big.low() -> {Nat.is_le(Sc.Sleb.room(10n, 0, 4294967295), 5n) == True{} : Bool}:
  {==}

def wd.nil() -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.nil{}, Nil{})), 8n) == True{} : Bool}:
  {==}

def wd.rfl() -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.rfl{}, Nil{})), 7n) == True{} : Bool}:
  {==}

def wd.zero() -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.nat{0n}, Nil{})), 8n) == True{} : Bool}:
  {==}

def wd.wnil() -> {Nat.is_le(Z(Em.Wd.put(Nt.Wd.word{0n, WNil{}}, Nil{})), 8n) == True{} : Bool}:
  {==}

# a word that is a constant. Bend finds the first instruction of the word, and then the same text
def wd.const(-u: Is(), -v: Is(), +hi: U32, +lo: U32, +x: Is(), +n: Nat, eu: {Em.I64(hi, lo, Nil{}) == u : List<&2, Em.Instr>}, ev: {Em.I64(hi, lo, x) == v : List<&2, Em.Instr>}, h: {Nat.is_le(Z(u), n) == True{} : Bool}) -> {Nat.is_le(Z(v), Nat.add(n, Z(x))) == True{} : Bool}:
  %ev : {Nat.is_le(Z(_), Nat.add(n, Z(x))) == True{} : Bool}
  const.put(hi, lo, x, n, (%Equal.sym(List<&2, Em.Instr>, Em.I64(hi, lo, Nil{}), u, eu) : {Nat.is_le(Z(_), n) == True{} : Bool}; h))

# a word that has n bytes before nothing
def wd.put(v: Nt.Wd, +x: Is(), +n: Nat, h: {Nat.is_le(Z(Em.Wd.put(v, Nil{})), n) == True{} : Bool}) -> {Nat.is_le(Z(Em.Wd.put(v, x)), Nat.add(n, Z(x))) == True{} : Bool}:
  match v:
    case Nt.Wd.ptr{+c, +d, +a, +uw15}:
      ptr.put(c, d, uw15, Em.Eight(a), x, n, h)
    case Nt.Wd.ctor{_}:
      tail(11n, n, Z(x), h)
    case Nt.Wd.odd{_}:
      tail(11n, n, Z(x), h)
    case Nt.Wd.lab{_}:
      tail(5n+Sc.High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), n, Z(x), h)
    case Nt.Wd.rfl{}:
      wd.const(Em.Wd.put(Nt.Wd.rfl{}, Nil{}), Em.Wd.put(Nt.Wd.rfl{}, x), Em.Hi(Em.Kind.rfl(), Em.Flag.data()), 0, x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.rfl(), Em.Flag.data()), 0, Nil{}), Em.Wd.put(Nt.Wd.rfl{}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.rfl(), Em.Flag.data()), 0, x), Em.Wd.put(Nt.Wd.rfl{}, x), {==}), h)
    case Nt.Wd.opq{}:
      wd.const(Em.Wd.put(Nt.Wd.opq{}, Nil{}), Em.Wd.put(Nt.Wd.opq{}, x), Em.Hi(Em.Kind.opq(), 0), 0, x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.opq(), 0), 0, Nil{}), Em.Wd.put(Nt.Wd.opq{}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.opq(), 0), 0, x), Em.Wd.put(Nt.Wd.opq{}, x), {==}), h)
    case Nt.Wd.nil{}:
      wd.const(Em.Wd.put(Nt.Wd.nil{}, Nil{}), Em.Wd.put(Nt.Wd.nil{}, x), Em.Hi(Em.Kind.nil(), 0), 0, x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.nil(), 0), 0, Nil{}), Em.Wd.put(Nt.Wd.nil{}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.nil(), 0), 0, x), Em.Wd.put(Nt.Wd.nil{}, x), {==}), h)
    case Nt.Wd.nat{+m}:
      wd.const(Em.Wd.put(Nt.Wd.nat{m}, Nil{}), Em.Wd.put(Nt.Wd.nat{m}, x), Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(m), x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(m), Nil{}), Em.Wd.put(Nt.Wd.nat{m}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(m), x), Em.Wd.put(Nt.Wd.nat{m}, x), {==}), h)
    case Nt.Wd.word{+m, +y}:
      wd.const(Em.Wd.put(Nt.Wd.word{m, y}, Nil{}), Em.Wd.put(Nt.Wd.word{m, y}, x), Em.Hi(Em.Kind.word(m), Em.Flag.data()), U32{Sd.Word.resize(m, 32n, y)}, x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.word(m), Em.Flag.data()), U32{Sd.Word.resize(m, 32n, y)}, Nil{}), Em.Wd.put(Nt.Wd.word{m, y}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.word(m), Em.Flag.data()), U32{Sd.Word.resize(m, 32n, y)}, x), Em.Wd.put(Nt.Wd.word{m, y}, x), {==}), h)
    case Nt.Wd.u32{+y}:
      wd.const(Em.Wd.put(Nt.Wd.u32{y}, Nil{}), Em.Wd.put(Nt.Wd.u32{y}, x), Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{y}, x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{y}, Nil{}), Em.Wd.put(Nt.Wd.u32{y}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{y}, x), Em.Wd.put(Nt.Wd.u32{y}, x), {==}), h)
    case Nt.Wd.fun{+f}:
      ref.put(Em.Hi(Em.Kind.fun(), 0), f, x, n, h)
    case Nt.Wd.exp{+f}:
      ref.put(Em.Hi(Em.Kind.exp(), 0), f, x, n, h)
    case Nt.Wd.none{}:
      tail(2n, n, Z(x), h)
    case Nt.Wd.hdr{+m, +f}:
      ref.put(Em.Hi(Em.Kind.hdr(m), 0), f, x, n, h)
    case Nt.Wd.fwd{+a}:
      wd.const(Em.Wd.put(Nt.Wd.fwd{a}, Nil{}), Em.Wd.put(Nt.Wd.fwd{a}, x), Em.Hi(Em.Kind.fwd(), 0), Em.Eight(a), x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.fwd(), 0), Em.Eight(a), Nil{}), Em.Wd.put(Nt.Wd.fwd{a}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Kind.fwd(), 0), Em.Eight(a), x), Em.Wd.put(Nt.Wd.fwd{a}, x), {==}), h)
    case Nt.Wd.adr{+a}:
      wd.const(Em.Wd.put(Nt.Wd.adr{a}, Nil{}), Em.Wd.put(Nt.Wd.adr{a}, x), U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), x, n, K.heads.eq(Em.Instr, Em.I64(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), Nil{}), Em.Wd.put(Nt.Wd.adr{a}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), x), Em.Wd.put(Nt.Wd.adr{a}, x), {==}), h)
    case Nt.Wd.num{+m}:
      wd.const(Em.Wd.put(Nt.Wd.num{m}, Nil{}), Em.Wd.put(Nt.Wd.num{m}, x), 0, U32.from_nat(m), x, n, K.heads.eq(Em.Instr, Em.I64(0, U32.from_nat(m), Nil{}), Em.Wd.put(Nt.Wd.num{m}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, U32.from_nat(m), x), Em.Wd.put(Nt.Wd.num{m}, x), {==}), h)
    case Nt.Wd.slot{+a, +m}:
      wd.const(Em.Wd.put(Nt.Wd.slot{a, m}, Nil{}), Em.Wd.put(Nt.Wd.slot{a, m}, x), U32.from_nat(m), Em.Eight(a), x, n, K.heads.eq(Em.Instr, Em.I64(U32.from_nat(m), Em.Eight(a), Nil{}), Em.Wd.put(Nt.Wd.slot{a, m}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(U32.from_nat(m), Em.Eight(a), x), Em.Wd.put(Nt.Wd.slot{a, m}, x), {==}), h)
    case Nt.Wd.raw{+z}:
      wd.const(Em.Wd.put(Nt.Wd.raw{z}, Nil{}), Em.Wd.put(Nt.Wd.raw{z}, x), 0, 0, x, n, K.heads.eq(Em.Instr, Em.I64(0, 0, Nil{}), Em.Wd.put(Nt.Wd.raw{z}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, 0, x), Em.Wd.put(Nt.Wd.raw{z}, x), {==}), h)
    case Nt.Wd.flat{+y, +z}:
      wd.const(Em.Wd.put(Nt.Wd.flat{y, z}, Nil{}), Em.Wd.put(Nt.Wd.flat{y, z}, x), 0, 0, x, n, K.heads.eq(Em.Instr, Em.I64(0, 0, Nil{}), Em.Wd.put(Nt.Wd.flat{y, z}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, 0, x), Em.Wd.put(Nt.Wd.flat{y, z}, x), {==}), h)
    case Nt.Wd.arr{+ax, +sx, +kx, uw16}:
      match uw16:
        case False{}:
          wd.const(Em.Wd.put(Nt.Wd.arr{ax, sx, kx, False{}}, Nil{}), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, False{}}, x), Em.Hi(Em.Flat.kind(sx, kx), Em.Flag.data()), Em.Eight(ax), x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Flat.kind(sx, kx), Em.Flag.data()), Em.Eight(ax), Nil{}), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, False{}}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Flat.kind(sx, kx), Em.Flag.data()), Em.Eight(ax), x), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, False{}}, x), {==}), h)
        case True{}:
          wd.const(Em.Wd.put(Nt.Wd.arr{ax, sx, kx, True{}}, Nil{}), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, True{}}, x), Em.Hi(Em.Flat.kind(sx, kx), U32.or(64, Em.Flag.data())), Em.Eight(ax), x, n, K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Flat.kind(sx, kx), U32.or(64, Em.Flag.data())), Em.Eight(ax), Nil{}), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, True{}}, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Em.Hi(Em.Flat.kind(sx, kx), U32.or(64, Em.Flag.data())), Em.Eight(ax), x), Em.Wd.put(Nt.Wd.arr{ax, sx, kx, True{}}, x), {==}), h)

def no.less(-G: Type, j: Nat, h: {Nat.is_lt(j, 0n) == True{} : Bool}) -> G:
  match j:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

# the offset of one of the first 16 words of a cell
def near(i: Nat, h: {Nat.is_lt(i, 16n) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room(Em.Eight(i)), 1n) == True{} : Bool}:
  match i:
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
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      no.less({Nat.is_le(Lk.Uleb.room(Em.Eight(16n+j)), 1n) == True{} : Bool}, j, h)

def none(-G: Type, h: Empty) -> G:
  match h:

def loc.put(+r: Nat, +n: Nat, +z: Nat, h: {Nat.is_le(1n+r, n) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(r, z), Nat.add(n, z)) == True{} : Bool}:
  Li.lin([r, n, z], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def load.put(+r: Nat, +o: Nat, +n: Nat, +z: Nat, k: {Nat.is_le(o, 1n) == True{} : Bool}, g: {Nat.is_le(5n+r, n) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(r, 3n+Nat.add(o, z)), Nat.add(n, z)) == True{} : Bool}:
  Li.lin([r, o, n, z], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (k, (g, {==})))

# an array as a tree
def five(+x: U32) -> {Nat.is_le(Lk.Uleb.room(x), 5n) == True{} : Bool}:
  Sm.room.le(5n, x)

def tree.put(x: Nt.Exp, +n: Nat, at: Em.At, +c: Is(), h: Tree.cheap(x, n)) -> {Nat.is_le(Z(Em.Exp.put(Sl.Exp.tree(x), at, c)), Nat.add(n, Z(c))) == True{} : Bool}:
  match x at:
    case Nt.Exp.loc{+j} Em.At{+t, _}:
      +i = Idx(j)
      +u = Lk.Uleb.room(t)
      Li.lin([i, u, Z(c), n], [Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.k{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{1n+Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0)}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n+Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), 1)}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.k{1n}}}}}}}}}}}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (five(t), (h, {==})))
    case Nt.Exp.imm{_} _:
      match h:
    case Nt.Exp.reg{_} _:
      match h:
    case Nt.Exp.load{_, _} _:
      match h:
    case Nt.Exp.field{_, _, _} _:
      match h:
    case Nt.Exp.byte{_, _} _:
      match h:
    case Nt.Exp.op{_, _, _} _:
      match h:
    case Nt.Exp.if{_, _, _, _, _} _:
      match h:

# a cheap word
def exp.put(e: Nt.Exp, +n: Nat, +at: Em.At, +x: Is(), h: Cheap(e, n)) -> {Nat.is_le(Z(Em.Exp.put(e, at, x)), Nat.add(n, Z(x))) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{+j}:
      loc.put(Idx(j), n, Z(x), h)
    case Nt.Exp.imm{+v}:
      wd.put(v, x, n, h)
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i}:
      (k, g) = h
      load.put(Idx(j), Lk.Uleb.room(Em.Eight(i)), n, Z(x), near(i, k), g)
    case Nt.Exp.load{Nt.Exp.imm{+v}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.imm{v}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.reg{+v}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.reg{v}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.load{+y, +j}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.load{y, j}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.field{+k, +y, +j}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.field{k, y, j}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.byte{+y, +z}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.byte{y, z}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.op{+o, +y, +z}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.op{o, y, z}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.load{Nt.Exp.if{+o, +y, +z, +a, +b}, +i}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.if{o, y, z, a, b}, i}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.reg{+v}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.reg{v}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.field{+k, +y, +j}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.field{k, y, j}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.byte{+y, +z}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.byte{y, z}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.op{+o, +y, +z}:
      none({Nat.is_le(Z(Em.Exp.put(Nt.Exp.op{o, y, z}, at, x)), Nat.add(n, Z(x))) == True{} : Bool}, h)
    case Nt.Exp.if{+o, +y, +z, +a, +b}:
      (+e2, g) = h
      %Equal.sym(Nt.Exp, Nt.Exp.if{o, y, z, a, b}, Sl.Exp.tree(y), e2) : {Nat.is_le(Z(Em.Exp.put(_, at, x)), Nat.add(n, Z(x))) == True{} : Bool}
      tree.put(y, n, at, x, g)

def over(+a: Nat, +x: Nat) -> {Nat.is_le(x, Nat.add(a, x)) == True{} : Bool}:
  Li.lin([a, x], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})

# what new cells of p bytes take before a call
def save.add(+h: Nat, +r: Nat, +q: Nat, +o: Nat, +z: Nat, e: {Nat.is_le(h, r) == True{} : Bool}, g: {Nat.is_le(q, o) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(h, 1n+Nat.add(q, 3n+z)), Nat.add(5n+Nat.add(r, o), z)) == True{} : Bool}:
  Li.lin([h, r, q, o, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (e, (g, {==})))

def save.if(b: Bool, +h: U32, +r: Nat, +o: Nat, +p: Nat, +x: Is(), e: {Nat.is_le(Lk.Uleb.room(h), r) == True{} : Bool}, g: {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(p)), o) == True{} : Bool}) -> {Nat.is_le(Z(Em.Hp.save.if(b, h, U32.from_nat(p), x)), Nat.add(5n+Nat.add(r, o), Z(x))) == True{} : Bool}:
  match b:
    case True{}:
      over(5n+Nat.add(r, o), Z(x))
    case False{}:
      save.add(Lk.Uleb.room(h), r, Sc.Sleb.room(10n, 0, U32.from_nat(p)), o, Z(x), e, g)

def save.put(w: Reg, +r: Nat, +o: Nat, late: Bool, +p: Nat, +x: Is(), reg: Reg.ok(w, r), some: Some(late, p), pend: Pend(o, p)) -> {Nat.is_le(Z(Em.Hp.save(Reg.hp(w, p), x)), Nat.add(By.Late(late, r, o), Z(x))) == True{} : Bool}:
  match w late:
    case Reg.global{} +c:
      over(By.Late(c, r, o), Z(x))
    case Reg.local{+h} False{}:
      %Equal.sym(Nat, p, 0n, some) : {Nat.is_le(Z(Em.Hp.save(Reg.hp(Reg.local{h}, _), x)), Z(x)) == True{} : Bool}
      K.le.refl(Z(x))
    case Reg.local{+h} True{}:
      (_, q) = pend
      (g, _) = q
      save.if(U32.is_zero(U32.from_nat(p)), h, r, o, p, x, reg, g)

def back.put(w: Reg, +r: Nat, -p: Nat, +x: Is(), reg: Reg.ok(w, r)) -> {Nat.is_le(Z(Em.Hp.load(Reg.hp(w, p), x)), Nat.add(3n+r, Z(x))) == True{} : Bool}:
  match w:
    case Reg.global{}:
      over(3n+r, Z(x))
    case Reg.local{+h}:
      tail.le(Lk.Uleb.room(h), r, Z(x), reg)

def fill.put(w: Reg, +x: Is()) -> {Nat.is_le(Z(Em.Hp.fill(Reg.hp(w, 0n), x)), Z(x)) == True{} : Bool}:
  match w:
    case Reg.global{}:
      K.le.refl(Z(x))
    case Reg.local{_}:
      K.le.refl(Z(x))

# All pieces
# ----------

def front(+q: Nat, +b: Nat, +x: Nat, +c: Nat, +z: Nat, h: {Nat.is_le(q, Nat.add(b, x)) == True{} : Bool}, g: {Nat.is_le(x, Nat.add(c, z)) == True{} : Bool}) -> {Nat.is_le(q, Nat.add(Nat.add(b, c), z)) == True{} : Bool}:
  Li.lin([q, b, x, c, z], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

def same.le(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

# FACT: the code of the pieces has at most the bytes that they cost
def all(ps: List<&2, Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Reg, +p: Nat, +vs: List<&2, Nat>, +reg: Reg.ok(w, r), +some: Some(late, p), +pend: Pend(o, p), +x: Is(), ok: All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}})) ->
  {Nat.is_le(Z(Put.all(ps, t, w, p, x)), Nat.add(Li.ev(Cost.all(ps), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x))) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.le.refl(Z(x))
    case Con{Pc.op{_}, +rest}:
      lead(1n, 1n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.i32{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.i64{+hi, +lo}, +rest}:
      lead(1n+Sc.Sleb.room(10n, hi, lo), 1n+Sc.Sleb.room(10n, hi, lo), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), K.le.refl(1n+Sc.Sleb.room(10n, hi, lo)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.num{+hi, +lo, +n}, +rest}:
      (g, ok2) = ok
      lead(1n+Sc.Sleb.room(10n, hi, lo), 1n+n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.mask{+m}, +rest}:
      lead(1n+Sc.Mask.size(m), 1n+Sc.Mask.size(m), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), K.le.refl(1n+Sc.Mask.size(m)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.ctor{_, _, _}, +rest}:
      lead(11n, 11n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.kind{_}, +rest}:
      lead(5n, 5n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.word{+v, +n}, +rest}:
      (g, ok2) = ok
      front(Z(Em.Wd.put(v, Put.all(rest, t, w, p, x))), n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), wd.put(v, Put.all(rest, t, w, p, x), n, g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.get{+i}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(i), 1n+r, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.tee{+i}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(i), 1n+r, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.bind{+k, +v}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(U32.from_nat(k)), 1n+Li.nth(Con{By.Late(late, r, o), Con{r, Con{o, vs}}}, v), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), same.le(Lk.Uleb.room(U32.from_nat(k)), Li.nth(Con{By.Late(late, r, o), Con{r, Con{o, vs}}}, v), g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.reg{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.reg_set{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.load{+a, +n}, +rest}:
      (g, ok2) = ok
      lead(2n+Lk.Uleb.room(a), 2n+n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.store{+a}, +rest}:
      (g, ok2) = ok
      lead(2n+Lk.Uleb.room(a), 2n+o, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.call{+u}, +rest}:
      lead(1n+Lk.Uleb.room(u), 1n+Lk.Uleb.room(u), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), K.le.refl(1n+Lk.Uleb.room(u)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.jump{+f, +n}, +rest}:
      (g, ok2) = ok
      lead(1n+Sc.Fn.size(f), 1n+n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.goto{+y}, +rest}:
      goto.add(Lk.Uleb.room(y), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.if{+a, +b}, +rest}:
      (g, ok2) = ok
      (i, ok3) = ok2
      ways(Z(Put.all(a, t, w, p, Nil{})), Li.ev(Cost.all(a), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(Put.all(b, t, w, p, Nil{})), Li.ev(Cost.all(b), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x),
        all(a, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, g), all(b, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, i), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok3))
    case Con{Pc.when{+a}, +rest}:
      (g, ok2) = ok
      way(Z(Put.all(a, t, w, p, Nil{})), Li.ev(Cost.all(a), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), all(a, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.exp{+e, +v}, +rest}:
      (g, ok2) = ok
      front(Z(Em.Exp.put(e, Here(t, w, p), Put.all(rest, t, w, p, x))), Li.nth(Con{By.Late(late, r, o), Con{r, Con{o, vs}}}, v), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), exp.put(e, Li.nth(Con{By.Late(late, r, o), Con{r, Con{o, vs}}}, v), Here(t, w, p), Put.all(rest, t, w, p, x), g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.code{+xs, +v}, +rest}:
      last(Z(xs), Li.nth(Con{By.Late(late, r, o), Con{r, Con{o, vs}}}, v), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), ok)
    case Con{Pc.save{}, +rest}:
      front(Z(Em.Hp.save(Reg.hp(w, p), Put.all(rest, t, w, p, x))), By.Late(late, r, o), Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), save.put(w, r, o, late, p, Put.all(rest, t, w, p, x), reg, some, pend), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.back{}, +rest}:
      front(Z(Em.Hp.load(Reg.hp(w, p), Put.all(rest, t, w, p, x))), 3n+r, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), back.put(w, r, p, Put.all(rest, t, w, p, x), reg), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.fill{}, +rest}:
      front(Z(Em.Hp.fill(Reg.hp(w, 0n), Put.all(rest, t, w, p, x))), 0n, Z(Put.all(rest, t, w, p, x)), Li.ev(Cost.all(rest), Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(x), fill.put(w, Put.all(rest, t, w, p, x)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
