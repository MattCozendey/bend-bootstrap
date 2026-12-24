# Link: what a test of a constructor with a cell says
# ===================================================
#
# The test Nt.Test.exact{k, i}: the word has the label k and i fields.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./asks_count.bend as Co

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
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, j), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, j), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, j), K.and.t(Sd.Name.is_eq(k, j))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, j), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, j), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, j), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, j), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, j), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, j), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, j), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, j) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, j) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, j) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, j) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, j) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, j) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, j) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, j) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, j), b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, j, 1n+p), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, j, 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, j, 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, j, 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, j, 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, j, 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, j, 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, j, 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, j, 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, j, 1n+p), b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Bare(Nt.Wd.ctor{k}, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Bare(Nt.Wd.odd{k}, Nt.Name.zero()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Bare(Nt.Wd.lab{k}, Nt.Name.zero()))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Bare(Nt.Wd.rfl{}, Nt.Name.zero()))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Bare(Nt.Wd.opq{}, Nt.Name.zero()))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Bare(Nt.Wd.nil{}, Nt.Name.zero()))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Bare(Nt.Wd.nat{0n}, Nt.Name.zero()))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.zero()))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Bare(Nt.Wd.word{0n, WNil{}}, Nt.Name.zero()))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero()))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Bare(Nt.Wd.u32{x0}, Nt.Name.zero()))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Bare(Nt.Wd.fun{f}, Nt.Name.zero()))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Bare(Nt.Wd.exp{f}, Nt.Name.zero()))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Bare(Nt.Wd.none{}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Bare(Nt.Wd.hdr{c, f}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Bare(Nt.Wd.fwd{a}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Bare(Nt.Wd.adr{a}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Bare(Nt.Wd.num{c}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Bare(Nt.Wd.slot{a, c}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Bare(Nt.Wd.raw{bs}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Bare(Nt.Wd.flat{ws, pg}, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.arr{a, s, k}), Ct.Lab(Nt.Wd.arr{a, s, k}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k}), Ct.Bare(Nt.Wd.arr{a, s, k}, Nt.Name.zero()))), b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.zero()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.zero()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.zero()), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.zero()), K.and.t(Sd.Name.is_eq(k, Nt.Name.zero()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, Nt.Name.zero()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, Nt.Name.zero()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, Nt.Name.zero()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, Nt.Name.zero()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, Nt.Name.zero()), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.zero()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{0n, WNil{}}, Nt.Name.zero()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.u32{x0}, Nt.Name.zero()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, Nt.Name.zero()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, Nt.Name.zero()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, Nt.Name.zero()), b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.zero(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{0n, WNil{}}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.u32{x0}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, Nt.Name.zero(), 1n+p), b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Celled(Nt.Wd.ctor{k}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Nt.Name.succ(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.succ())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Celled(Nt.Wd.lab{k}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Celled(Nt.Wd.rfl{}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Celled(Nt.Wd.opq{}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Celled(Nt.Wd.nil{}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Celled(Nt.Wd.nat{0n}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Celled(Nt.Wd.word{0n, WNil{}}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Celled(Nt.Wd.u32{x0}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Celled(Nt.Wd.fun{f}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Celled(Nt.Wd.exp{f}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Celled(Nt.Wd.none{}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Celled(Nt.Wd.hdr{c, f}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Celled(Nt.Wd.fwd{a}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Celled(Nt.Wd.adr{a}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Celled(Nt.Wd.num{c}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Celled(Nt.Wd.slot{a, c}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Celled(Nt.Wd.raw{bs}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Celled(Nt.Wd.flat{ws, pg}, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.arr{a, s, k}), Ct.Lab(Nt.Wd.arr{a, s, k}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k}), Ct.Celled(Nt.Wd.arr{a, s, k}, Nt.Name.succ(), 1n))), b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.succ()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.succ()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.succ()), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.succ()), K.and.t(Sd.Name.is_eq(k, Nt.Name.succ()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, Nt.Name.succ()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, Nt.Name.succ()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, Nt.Name.succ()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, Nt.Name.succ()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, Nt.Name.succ()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{0n}, Nt.Name.succ()), b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{0n, WNil{}}, Nt.Name.succ()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.u32{x0}, Nt.Name.succ()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, Nt.Name.succ()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, Nt.Name.succ()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, Nt.Name.succ()), b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.succ(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{0n}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{0n, WNil{}}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.u32{x0}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, Nt.Name.succ(), 1n+p), b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Bare(Nt.Wd.ctor{k}, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Bare(Nt.Wd.odd{k}, Pg.Program.name.wnil()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Bare(Nt.Wd.lab{k}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Bare(Nt.Wd.rfl{}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Bare(Nt.Wd.opq{}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Bare(Nt.Wd.nil{}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Bare(Nt.Wd.nat{0n}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Bare(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Bare(Nt.Wd.u32{x0}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Bare(Nt.Wd.fun{f}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Bare(Nt.Wd.exp{f}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Bare(Nt.Wd.none{}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Bare(Nt.Wd.hdr{c, f}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Bare(Nt.Wd.fwd{a}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Bare(Nt.Wd.adr{a}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Bare(Nt.Wd.num{c}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Bare(Nt.Wd.slot{a, c}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Bare(Nt.Wd.raw{bs}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Bare(Nt.Wd.flat{ws, pg}, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.arr{a, s, k}), Ct.Lab(Nt.Wd.arr{a, s, k}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k}), Ct.Bare(Nt.Wd.arr{a, s, k}, Pg.Program.name.wnil()))), b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wnil()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wnil()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wnil()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{0n}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.u32{x0}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, Pg.Program.name.wnil()), b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wnil(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{0n}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.u32{x0}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, Pg.Program.name.wnil(), 1n+p), b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), and.again(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 2n), Nat.is_eq(2n, c), Q.neq.sym(c, 2n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Celled(Nt.Wd.ctor{k}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Pg.Program.name.wcon(), 2n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Celled(Nt.Wd.lab{k}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Celled(Nt.Wd.rfl{}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Celled(Nt.Wd.opq{}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Celled(Nt.Wd.nil{}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Celled(Nt.Wd.nat{0n}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Celled(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Celled(Nt.Wd.u32{x0}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Celled(Nt.Wd.fun{f}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Celled(Nt.Wd.exp{f}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Celled(Nt.Wd.none{}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Celled(Nt.Wd.hdr{c, f}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Celled(Nt.Wd.fwd{a}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Celled(Nt.Wd.adr{a}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Celled(Nt.Wd.num{c}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Celled(Nt.Wd.slot{a, c}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Celled(Nt.Wd.raw{bs}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Celled(Nt.Wd.flat{ws, pg}, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.arr{a, s, k}), Ct.Lab(Nt.Wd.arr{a, s, k}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k}), Ct.Celled(Nt.Wd.arr{a, s, k}, Pg.Program.name.wcon(), 2n))), b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wcon()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wcon()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{0n}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.u32{x0}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, Pg.Program.name.wcon()), b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Pg.Program.name.wcon(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{0n}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.u32{x0}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, Pg.Program.name.wcon(), 1n+p), b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ctor{k}), Ct.Celled(Nt.Wd.ctor{k}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Celled(Nt.Wd.odd{k}, Nt.Name.u32(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.u32())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Celled(Nt.Wd.lab{k}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Celled(Nt.Wd.rfl{}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Celled(Nt.Wd.opq{}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Celled(Nt.Wd.nil{}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Celled(Nt.Wd.nat{0n}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Celled(Nt.Wd.word{0n, WNil{}}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Celled(Nt.Wd.u32{x0}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Celled(Nt.Wd.fun{f}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Celled(Nt.Wd.exp{f}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Celled(Nt.Wd.none{}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Celled(Nt.Wd.hdr{c, f}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Celled(Nt.Wd.fwd{a}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Celled(Nt.Wd.adr{a}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Celled(Nt.Wd.num{c}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Celled(Nt.Wd.slot{a, c}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Celled(Nt.Wd.raw{bs}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Celled(Nt.Wd.flat{ws, pg}, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.arr{a, s, k}), Ct.Lab(Nt.Wd.arr{a, s, k}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k}), Ct.Celled(Nt.Wd.arr{a, s, k}, Nt.Name.u32(), 1n))), b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.u32()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.u32()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.u32()), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.u32()), K.and.t(Sd.Name.is_eq(k, Nt.Name.u32()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.odd{k}, Nt.Name.u32()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.lab{k}, Nt.Name.u32()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.rfl{}, Nt.Name.u32()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.opq{}, Nt.Name.u32()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nil{}, Nt.Name.u32()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{0n}, Nt.Name.u32()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.u32()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{0n, WNil{}}, Nt.Name.u32()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32()), b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.fun{f}, Nt.Name.u32()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.exp{f}, Nt.Name.u32()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.none{}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.hdr{c, f}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.fwd{a}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.adr{a}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.num{c}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.slot{a, c}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.raw{bs}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(Nt.Wd.flat{ws, pg}, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k}, Nt.Name.u32()), b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a}, Nt.Name.u32(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.odd{k}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.lab{k}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.rfl{}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.opq{}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nil{}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{0n}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{0n, WNil{}}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.fun{f}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.exp{f}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.none{}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.hdr{c, f}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.fwd{a}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.adr{a}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.num{c}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.slot{a, c}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.raw{bs}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(Nt.Wd.flat{ws, pg}, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k}, Nt.Name.u32(), 1n+p), b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k}:
      K.some.inj(Bool, False{}, b, e)
