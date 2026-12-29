# Link: what a test of a constructor with a cell says
# ===================================================
#
# The test Nt.Test.exact{k, i}: the word has the label k and i fields.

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
import ./asks_count.bend as Co
import ./ops_view.bend as Vw

def and.first(a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {False{} == Bool.and(a, b) : Bool}:
  match a:
    case True{}:
      K.ft({False{} == Bool.and(True{}, b) : Bool}, h)
    case False{}:
      {==}

def and.second(a: Bool, b: Bool, h: {False{} == b : Bool}) -> {False{} == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def and.same(a: Bool) -> {Bool.and(a, a) == Bool.and(a, True{}) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.again(a: Bool, -b: Bool) -> {Bool.and(a, Bool.and(a, b)) == Bool.and(a, b) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# A label that is no name of a number
# -----------------------------------

def none.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.exact{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, j) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{j, 0n}, v, y), v => Ct.Bare(v, j), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, j), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, j), K.and.t(Sd.Name.is_eq(k, j))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, e))},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, e))},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{j, 1n+p}, v, y), v => Ct.Celled(v, j, 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw290 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw290}, j, 1n+p), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, e))},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{j, 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, e))},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, v, y), v => Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, v), Ct.Lab(v, Nt.Name.zero())), Bool.or(Ct.Packed(v), Ct.Bare(v, Nt.Name.zero()))), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw308 => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw308}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw308}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw308}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw308}, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, Co.celled.some(n, k, c, d, a, uw308, o))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Bare(Nt.Wd.ctor{k}, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Bare(Nt.Wd.odd{k}, Nt.Name.zero()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, False{}, b, e))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.zero()) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, v, y), v => Ct.Bare(v, Nt.Name.zero()), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.zero()), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.zero()), K.and.t(Sd.Name.is_eq(k, Nt.Name.zero()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, v, y), v => Ct.Celled(v, Nt.Name.zero(), 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw326 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw326}, Nt.Name.zero(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, v, y), v => Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, v), Ct.Lab(v, Nt.Name.succ())), Bool.or(Ct.Packed(v), Ct.Celled(v, Nt.Name.succ(), 1n))), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw344 => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw344}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Nt.Name.succ(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.succ())), K.some.inj(Bool, False{}, b, e))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.succ()) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, v, y), v => Ct.Bare(v, Nt.Name.succ()), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.succ()), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.succ()), K.and.t(Sd.Name.is_eq(k, Nt.Name.succ()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, v, y), v => Ct.Celled(v, Nt.Name.succ(), 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw362 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw362}, Nt.Name.succ(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, v, y), v => Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, v), Ct.Lab(v, Pg.Program.name.wnil())), Bool.or(Ct.Packed(v), Ct.Bare(v, Pg.Program.name.wnil()))), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw380 => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw380}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw380}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw380}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw380}, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, Co.celled.some(n, k, c, d, a, uw380, o))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Bare(Nt.Wd.ctor{k}, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Bare(Nt.Wd.odd{k}, Pg.Program.name.wnil()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, False{}, b, e))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, v, y), v => Ct.Bare(v, Pg.Program.name.wnil()), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wnil()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wnil()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wnil()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, v, y), v => Ct.Celled(v, Pg.Program.name.wnil(), 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw398 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw398}, Pg.Program.name.wnil(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, v, y), v => Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, v), Ct.Lab(v, Pg.Program.name.wcon())), Bool.or(Ct.Packed(v), Ct.Celled(v, Pg.Program.name.wcon(), 2n))), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw416 => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw416}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), and.again(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 2n), Nat.is_eq(2n, c), Q.neq.sym(c, 2n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Pg.Program.name.wcon(), 2n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), K.some.inj(Bool, False{}, b, e))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, v, y), v => Ct.Bare(v, Pg.Program.name.wcon()), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wcon()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wcon()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, v, y), v => Ct.Celled(v, Pg.Program.name.wcon(), 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw434 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw434}, Pg.Program.name.wcon(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, v, y), v => Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, v), Ct.Lab(v, Nt.Name.u32())), Bool.or(Ct.Packed(v), Ct.Celled(v, Nt.Name.u32(), 1n))), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw452 => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw452}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Nt.Name.u32(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.u32())), K.some.inj(Bool, False{}, b, e))},
    _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.u32()) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, v, y), v => Ct.Bare(v, Nt.Name.u32()), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.u32()), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.u32()), K.and.t(Sd.Name.is_eq(k, Nt.Name.u32()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, v, y), v => Ct.Celled(v, Nt.Name.u32(), 1n+p), b, v => Re.Ok(n, v), o, e,
    +k => +c => +d => +a => +uw470 => Vw.Then{o => +e => Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw470}, Nt.Name.u32(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, v, y), v => False{}, b, v => Re.Ok(n, v), o, e,
    +k => +c => +d0 => +a0 => +u0 => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))},
    _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    +k => Vw.Then{o => +e => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})
