# Link: what a test of the count of fields says
# =============================================
#
# The test Nt.Test.count{k, i} looks only at how many fields the word has: Native says
# something of it when the word has the label k.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./ops_view.bend as Vw

def out(c: Bool, +i: Nat, +j: Nat, -b: Bool, e: {Nt.Test.count.if(c, i, j) == Some{b} : Maybe<&2, Bool>}) -> {Nat.is_eq(i, j) == b : Bool}:
  match c:
    case True{}:
      K.some.inj(Bool, Nat.is_eq(i, j), b, e)
    case False{}:
      K.none.some(Bool, {Nat.is_eq(i, j) == b : Bool}, b, e)

# not of another label
def other(-G: Type, c: Bool, -i: Nat, -j: Nat, -b: Bool, h: {c == False{} : Bool}, e: {Nt.Test.count.if(c, i, j) == Some{b} : Maybe<&2, Bool>}) -> G:
  match c:
    case True{}:
      K.ft(G, h)
    case False{}:
      K.none.some(Bool, G, b, e)

def zero.ne(c: Nat, h: {Nat.is_lt(0n, c) == True{} : Bool}) -> {False{} == Nat.is_eq(0n, c) : Bool}:
  match c:
    case 0n:
      K.ff({False{} == Nat.is_eq(0n, 0n) : Bool}, h)
    case 1n+_:
      {==}

def big.ne(i: Nat, c: Nat, m: Nat, h: {Nat.is_lt(i, m) == False{} : Bool}, g: {Nat.is_lt(c, m) == True{} : Bool}) -> {False{} == Nat.is_eq(i, c) : Bool}:
  match i c m:
    case 0n 0n 0n:
      K.ff({False{} == Nat.is_eq(0n, 0n) : Bool}, g)
    case 0n 0n 1n+m0:
      K.ft({False{} == Nat.is_eq(0n, 0n) : Bool}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n++i0 1n++c0 0n:
      K.ff({False{} == Nat.is_eq(1n+i0, 1n+c0) : Bool}, g)
    case 1n+i0 1n+c0 1n+m0:
      big.ne(i0, c0, m0, h, g)

# the number of fields of a word that has a cell
def celled.some(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, o: Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u})) -> {Nat.is_lt(0n, c) == True{} : Bool}:
  (_, h) = o
  (_, h2) = h
  (h0, _) = h2
  h0

def celled.zero(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, o: Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u})) -> {False{} == Nat.is_eq(0n, c) : Bool}:
  zero.ne(c, celled.some(n, k, c, d, a, u, o))

def celled.big(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, o: Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}) -> {False{} == Nat.is_eq(1n+p, c) : Bool}:
  (_, h) = o
  (_, h2) = h
  (_, h3) = h2
  big.ne(1n+p, c, 16n, hp, h3)

# A label that is no name of a number
# -----------------------------------

def none.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Plain(x) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{j, 0n}, v, y), v => Ct.Plain(v), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, j), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, j), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => other({Ct.Plain(Nt.Wd.nat{0n}) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 0n, 0n, b, Sp.not.zero(j, s), e)},
    +c => Vw.Then{o => +e => other({Ct.Plain(Nt.Wd.nat{1n+c}) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 0n, 1n, b, Sp.not.succ(j, s), e)},
    Vw.Then{o => +e => other({Ct.Plain(Nt.Wd.word{0n, WNil{}}) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, 0n, b, Sp.not.wnil(j, s), e)},
    +c => +b0 => +x0 => Vw.Then{o => +e => other({Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}}) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 0n, 2n, b, Sp.not.wcon(j, s), e)},
    +x0 => Vw.Then{o => +e => other({Ct.Plain(Nt.Wd.u32{x0}) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 0n, 1n, b, Sp.not.u32(j, s), e)}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => _ => _ => _ => Vw.Mute{{==}})

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Counts(x, 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{j, 1n+p}, v, y), v => Ct.Counts(v, 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => other({Ct.Counts(Nt.Wd.nat{0n}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 1n+p, 0n, b, Sp.not.zero(j, s), e)},
    +c => Vw.Then{o => +e => other({Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 1n+p, 1n, b, Sp.not.succ(j, s), e)},
    Vw.Then{o => +e => other({Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 1n+p, 0n, b, Sp.not.wnil(j, s), e)},
    +c => +b0 => +x0 => Vw.Then{o => +e => other({Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)},
    +x0 => Vw.Then{o => +e => other({Ct.Counts(Nt.Wd.u32{x0}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{j, 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 1n+p, 0n, b, Sp.not.zero(j, s), e)},
    _ => Vw.Then{o => +e => other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 1n+p, 1n, b, Sp.not.succ(j, s), e)},
    Vw.Then{o => +e => other({False{} == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 1n+p, 0n, b, Sp.not.wnil(j, s), e)},
    _ => _ => _ => Vw.Then{o => +e => other({False{} == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)},
    _ => Vw.Then{o => +e => other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => _ => _ => _ => Vw.Mute{{==}})

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, v, y), v => Bool.or(Ct.Packed(v), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Same{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), False{}), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, v, y), v => Bool.or(Ct.Packed(v), Ct.Counts(v, 1n)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))},
    Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), False{}), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, v, y), v => Bool.or(Ct.Packed(v), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))},
    _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), False{}), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, v, y), v => Bool.or(Ct.Packed(v), Ct.Counts(v, 2n)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 2n), Nat.is_eq(2n, c), b, Q.neq.sym(c, 2n), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), False{}), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, v, y), v => Bool.or(Ct.Packed(v), Ct.Counts(v, 1n)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, celled.zero(n, k, c, d0, a0, u0, o), out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), b, v => Re.Ok(n, v), o, e,
    +k => +c => _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, v, y), v => Bool.and(Bool.not(Ct.Packed(v)), False{}), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, celled.big(n, k, c, d0, a0, u0, o, p, hp), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))},
    _ => _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    +k => Vw.Then{o => +e => out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)}, _ => Vw.Same{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}}, Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => _ => Vw.Mute{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Mute{{==}})
