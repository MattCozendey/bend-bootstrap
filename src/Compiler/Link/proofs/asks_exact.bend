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
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw281}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw282}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw282}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw283}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw283}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw284}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw284}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw285}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw285}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw286}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw286}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw287}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw287}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw288}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw288}, j), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw289}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw289}, j), b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw290}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, j, 1n+p), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw291}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw291}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw292}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw292}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw293}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw293}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw294}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw294}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw295}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw295}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw296}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw296}, j, 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw297}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw297}, j, 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw298}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw298}, j, 1n+p), b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw299}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw300}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw301}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw302}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw303}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw304}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw305}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw306}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw307}:
      K.some.inj(Bool, False{}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw308}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.zero()))), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw309}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw309}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw309}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw309}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw309}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw310}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw310}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw310}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw310}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw310}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw311}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw311}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw311}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw311}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw311}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw312}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw312}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw312}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw312}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw312}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw313}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw313}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw313}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw313}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw313}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw314}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw314}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw314}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw314}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw314}, Nt.Name.zero()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw315}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw315}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw315}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw315}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw315}, Nt.Name.zero()))), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw316}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.arr{a, s, k, uw316}), Ct.Lab(Nt.Wd.arr{a, s, k, uw316}, Nt.Name.zero())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k, uw316}), Ct.Bare(Nt.Wd.arr{a, s, k, uw316}, Nt.Name.zero()))), b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.zero()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw317}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw318}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw318}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw319}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw319}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw320}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw320}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw321}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw321}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw322}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw322}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw323}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw323}, Nt.Name.zero()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw324}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw324}, Nt.Name.zero()), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw325}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw325}, Nt.Name.zero()), b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw326}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.zero(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw327}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw327}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw328}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw328}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw329}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw329}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw330}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw330}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw331}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw331}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw332}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw332}, Nt.Name.zero(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw333}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw333}, Nt.Name.zero(), 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw334}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw334}, Nt.Name.zero(), 1n+p), b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw335}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.zero()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw336}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw337}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw338}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw339}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw340}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw341}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw342}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw343}:
      K.some.inj(Bool, False{}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw344}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.succ(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw345}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw345}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw345}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw345}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw345}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw346}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw346}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw346}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw346}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw346}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw347}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw347}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw347}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw347}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw347}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw348}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw348}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw348}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw348}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw348}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw349}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw349}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw349}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw349}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw349}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw350}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw350}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw350}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw350}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw350}, Nt.Name.succ(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw351}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw351}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw351}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw351}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw351}, Nt.Name.succ(), 1n))), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw352}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.arr{a, s, k, uw352}), Ct.Lab(Nt.Wd.arr{a, s, k, uw352}, Nt.Name.succ())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k, uw352}), Ct.Celled(Nt.Wd.arr{a, s, k, uw352}, Nt.Name.succ(), 1n))), b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.succ()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw353}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw354}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw354}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw355}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw355}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw356}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw356}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw357}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw357}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw358}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw358}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw359}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw359}, Nt.Name.succ()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw360}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw360}, Nt.Name.succ()), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw361}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw361}, Nt.Name.succ()), b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw362}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.succ(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw363}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw363}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw364}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw364}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw365}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw365}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw366}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw366}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw367}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw367}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw368}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw368}, Nt.Name.succ(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw369}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw369}, Nt.Name.succ(), 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw370}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw370}, Nt.Name.succ(), 1n+p), b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw371}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw372}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw373}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw374}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw375}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw376}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw377}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw378}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw379}:
      K.some.inj(Bool, False{}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw380}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wnil()))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), False{}, Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw381}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw381}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw381}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw381}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw381}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw382}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw382}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw382}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw382}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw382}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw383}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw383}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw383}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw383}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw383}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw384}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw384}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw384}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw384}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw384}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw385}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw385}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw385}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw385}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw385}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw386}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw386}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw386}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw386}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw386}, Pg.Program.name.wnil()))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw387}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw387}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw387}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw387}), Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw387}, Pg.Program.name.wnil()))), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw388}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.arr{a, s, k, uw388}), Ct.Lab(Nt.Wd.arr{a, s, k, uw388}, Pg.Program.name.wnil())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k, uw388}), Ct.Bare(Nt.Wd.arr{a, s, k, uw388}, Pg.Program.name.wnil()))), b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw389}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw390}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw390}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw391}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw391}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw392}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw392}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw393}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw393}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw394}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw394}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw395}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw395}, Pg.Program.name.wnil()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw396}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw396}, Pg.Program.name.wnil()), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw397}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw397}, Pg.Program.name.wnil()), b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw398}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wnil(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw399}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw399}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw400}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw400}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw401}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw401}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw402}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw402}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw403}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw403}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw404}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw404}, Pg.Program.name.wnil(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw405}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw405}, Pg.Program.name.wnil(), 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw406}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw406}, Pg.Program.name.wnil(), 1n+p), b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw407}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw408}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw409}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw410}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw411}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw412}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw413}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw414}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw415}:
      K.some.inj(Bool, False{}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw416}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wcon(), 2n))), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), and.again(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(c, 2n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 2n), Nat.is_eq(2n, c), Q.neq.sym(c, 2n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(2n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw417}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw417}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw417}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw417}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw417}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw418}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw418}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw418}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw418}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw418}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw419}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw419}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw419}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw419}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw419}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw420}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw420}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw420}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw420}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw420}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw421}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw421}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw421}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw421}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw421}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw422}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw422}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw422}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw422}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw422}, Pg.Program.name.wcon(), 2n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw423}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw423}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw423}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw423}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw423}, Pg.Program.name.wcon(), 2n))), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw424}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.arr{a, s, k, uw424}), Ct.Lab(Nt.Wd.arr{a, s, k, uw424}, Pg.Program.name.wcon())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k, uw424}), Ct.Celled(Nt.Wd.arr{a, s, k, uw424}, Pg.Program.name.wcon(), 2n))), b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw425}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw426}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw426}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw427}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw427}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw428}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw428}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw429}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw429}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw430}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw430}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw431}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw431}, Pg.Program.name.wcon()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw432}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw432}, Pg.Program.name.wcon()), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw433}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw433}, Pg.Program.name.wcon()), b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw434}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Pg.Program.name.wcon(), 1n+p), Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw435}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw435}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw436}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw436}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw437}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw437}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw438}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw438}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw439}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw439}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw440}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw440}, Pg.Program.name.wcon(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw441}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw441}, Pg.Program.name.wcon(), 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw442}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw442}, Pg.Program.name.wcon(), 1n+p), b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw443}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw444}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw445}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw446}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw447}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw448}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw449}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw450}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw451}:
      K.some.inj(Bool, False{}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw452}:
      Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, Equal.trans(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.u32(), 1n))), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), and.again(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(c, 1n)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n), Nat.is_eq(1n, c), Q.neq.sym(c, 1n))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw453}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw453}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw453}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw453}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw453}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw454}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw454}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw454}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw454}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw454}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw455}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw455}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw455}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw455}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw455}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw456}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw456}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw456}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw456}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw456}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw457}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw457}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw457}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw457}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw457}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw458}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw458}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw458}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw458}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw458}, Nt.Name.u32(), 1n))), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw459}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw459}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw459}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw459}), Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw459}, Nt.Name.u32(), 1n))), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw460}:
      K.some.inj(Bool, Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.arr{a, s, k, uw460}), Ct.Lab(Nt.Wd.arr{a, s, k, uw460}, Nt.Name.u32())), Bool.or(Ct.Packed(Nt.Wd.arr{a, s, k, uw460}), Ct.Celled(Nt.Wd.arr{a, s, k, uw460}, Nt.Name.u32(), 1n))), b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.u32()) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw461}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c), Co.zero.ne(c, h0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(0n, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw462}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw462}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw463}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw463}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw464}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw464}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw465}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw465}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw466}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw466}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw467}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw467}, Nt.Name.u32()), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw468}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw468}, Nt.Name.u32()), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw469}:
      K.some.inj(Bool, Ct.Bare(Nt.Wd.arr{a, s, k, uw469}, Nt.Name.u32()), b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw470}:
      Equal.trans(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, False{}}, Nt.Name.u32(), 1n+p), Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw471}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw471}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw472}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw472}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw473}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw473}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw474}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw474}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw475}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw475}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw476}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw476}, Nt.Name.u32(), 1n+p), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw477}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw477}, Nt.Name.u32(), 1n+p), b, e)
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
    case Nt.Wd.arr{+a, +s, +k, +uw478}:
      K.some.inj(Bool, Ct.Celled(Nt.Wd.arr{a, s, k, uw478}, Nt.Name.u32(), 1n+p), b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw479}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c), Co.big.ne(1n+p, c, 16n, hp, h3)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), Nat.is_eq(1n+p, c)), b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw480}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw481}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw482}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw483}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw484}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw485}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw486}:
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
    case Nt.Wd.arr{+a, +s, +k, +uw487}:
      K.some.inj(Bool, False{}, b, e)
