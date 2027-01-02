# Link: what a test of a constructor with a cell says
# ===================================================
#
# The test Nt.Test.exact{k, i}: the word has the label k and i fields.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./asks_count.bend as Co

def and.first(a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {False{} == Bool.and(a, b) : Bool}:
  match a:
    case True{}:
      K.ft({False{} == Bool.and(a, b) : Bool}, h)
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
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw282}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw283}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw284}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw285}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw286}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw287}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw288}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, j), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, j), K.and.t(Sd.Name.is_eq(k, j))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(0n, 1n)), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(0n, 2n)), b, e))
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(0n, 1n)), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, j) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw289}:
      K.some.inj(Bool, Ct.Bare(x, j), b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw290}:
      Equal.trans(Bool, Ct.Celled(x, j, 1n+p), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw291}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw292}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw293}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw294}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw295}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw296}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw297}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n), Sp.not.zero(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n), Sp.not.succ(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n), Sp.not.wnil(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, j, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw298}:
      K.some.inj(Bool, Ct.Celled(x, j, 1n+p), b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, and.first(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n), Sp.not.wcon(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n)), b, e))
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, and.first(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n), Sp.not.u32(j, s)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n)), b, e))
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw308}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw309}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw310}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw311}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw312}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw313}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw314}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw315}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.zero())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.zero()))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero()))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw316}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))), b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.zero()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw318}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw319}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw320}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw321}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw322}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw323}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw324}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.zero()), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.zero()), K.and.t(Sd.Name.is_eq(k, Nt.Name.zero()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.zero()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.zero()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw325}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.zero()), b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw326}:
      Equal.trans(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw327}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw328}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw329}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw330}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw331}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw332}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw333}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw334}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.zero(), 1n+p), b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw344}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw345}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw346}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw347}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw348}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw349}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw350}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw351}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.succ())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw352}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))), b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.succ()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw354}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw355}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw356}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw357}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw358}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw359}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw360}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.succ()), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.succ()), K.and.t(Sd.Name.is_eq(k, Nt.Name.succ()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.succ()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw361}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.succ()), b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw362}:
      Equal.trans(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw363}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw364}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw365}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw366}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw367}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw368}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw369}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw370}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.succ(), 1n+p), b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw380}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw381}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw382}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw383}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw384}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw385}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw386}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw387}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, and.same(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw388}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))), b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw390}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw391}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw392}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw393}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw394}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw395}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw396}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wnil()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wnil()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wnil()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw397}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wnil()), b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw398}:
      Equal.trans(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw399}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw400}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw401}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw402}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw403}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw404}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw405}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw406}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wnil(), 1n+p), b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw416}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), and.again(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 2n), Nat.is_eq(2n, c), Q.neq.sym(c, 2n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw417}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw418}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw419}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw420}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw421}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw422}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw423}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw424}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))), b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw426}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw427}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw428}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw429}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw430}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw431}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw432}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Pg.Program.name.wcon()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wcon()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw433}:
      K.some.inj(Bool, Ct.Bare(x, Pg.Program.name.wcon()), b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw434}:
      Equal.trans(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw435}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw436}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw437}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw438}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw439}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw440}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw441}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw442}:
      K.some.inj(Bool, Ct.Celled(x, Pg.Program.name.wcon(), 1n+p), b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw452}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw453}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw454}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw455}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw456}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw457}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw458}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw459}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.odd{+k}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), False{}, b, K.and.f(Sd.Name.is_eq(k, Nt.Name.u32())), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw460}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))), b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.u32()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw462}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw463}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw464}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw465}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw466}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw467}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw468}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, Sd.Name.is_eq(k, Nt.Name.u32()), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), Sd.Name.is_eq(k, Nt.Name.u32()), K.and.t(Sd.Name.is_eq(k, Nt.Name.u32()))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.nat{1n+c}, Nt.Name.u32()), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32()), b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Bare(x, Nt.Name.u32()) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw469}:
      K.some.inj(Bool, Ct.Bare(x, Nt.Name.u32()), b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw470}:
      Equal.trans(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw471}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw472}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw473}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw474}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw475}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw476}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw477}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.nat{1n+c}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw478}:
      K.some.inj(Bool, Ct.Celled(x, Nt.Name.u32(), 1n+p), b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ctor{+k}:
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n), {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, 0n)), b, e))
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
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
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.exp{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.adr{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.num{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.raw{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.some.inj(Bool, False{}, b, e)
