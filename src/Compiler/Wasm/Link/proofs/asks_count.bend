# Link: what a test of the count of fields says
# =============================================
#
# The test Nt.Test.count{k, i} looks only at how many fields the word has: Native says
# something of it when the word has the label k.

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

# A label that is no name of a number
# -----------------------------------

def none.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Plain(x) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, j), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw22}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw23}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw24}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw25}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw26}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw27}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw28}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Plain(x), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      other({Ct.Plain(x) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 0n, 0n, b, Sp.not.zero(j, s), e)
    case Nt.Wd.nat{1n++c}:
      other({Ct.Plain(Nt.Wd.nat{1n+c}) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 0n, 1n, b, Sp.not.succ(j, s), e)
    case Nt.Wd.word{0n, WNil{}}:
      other({Ct.Plain(x) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, 0n, b, Sp.not.wnil(j, s), e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      other({Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}}) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 0n, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{+x0}:
      other({Ct.Plain(x) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 0n, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw29}:
      K.none.some(Bool, {Ct.Plain(x) == b : Bool}, b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Counts(x, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw31}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw32}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw33}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw34}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw35}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw36}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw37}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Counts(x, 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      other({Ct.Counts(x, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 1n+p, 0n, b, Sp.not.zero(j, s), e)
    case Nt.Wd.nat{1n++c}:
      other({Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 1n+p, 1n, b, Sp.not.succ(j, s), e)
    case Nt.Wd.word{0n, WNil{}}:
      other({Ct.Counts(x, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 1n+p, 0n, b, Sp.not.wnil(j, s), e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      other({Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{+x0}:
      other({Ct.Counts(x, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw38}:
      K.none.some(Bool, {Ct.Counts(x, 1n+p) == b : Bool}, b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)
    case Nt.Wd.odd{_}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 1n+p, 0n, b, Sp.not.zero(j, s), e)
    case Nt.Wd.nat{1n++c}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 1n+p, 1n, b, Sp.not.succ(j, s), e)
    case Nt.Wd.word{0n, WNil{}}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 1n+p, 0n, b, Sp.not.wnil(j, s), e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{_}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.exp{_}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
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
      K.none.some(Bool, {False{} == b : Bool}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw48}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw49}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw50}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw51}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw52}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw53}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw54}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Plain(x)), b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw55}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw57}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw58}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw59}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw60}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw61}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw62}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw63}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw64}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw66}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw67}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw68}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw69}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw70}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw71}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw72}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw73}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw75}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw76}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw77}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw78}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw79}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw80}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw81}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw82}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw84}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw85}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw86}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw87}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw88}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw89}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw90}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 1n)), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw91}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw93}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw94}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw95}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw96}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw97}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw98}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw99}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw100}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw102}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw103}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw104}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw105}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw106}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw107}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw108}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw109}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw111}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw112}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw113}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw114}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw115}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw116}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw117}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw118}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw120}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw121}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw122}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw123}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw124}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw125}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw126}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Plain(x)), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw127}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}, b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw129}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw130}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw131}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw132}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw133}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw134}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw135}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw136}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw138}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw139}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw140}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw141}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw142}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw143}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw144}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw145}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw147}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw148}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw149}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw150}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw151}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw152}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw153}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw154}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 2n), Nat.is_eq(2n, c), b, Q.neq.sym(c, 2n), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw156}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw157}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw158}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw159}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw160}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw161}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw162}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 2n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw163}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}, b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw165}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw166}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw167}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw168}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw169}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw170}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw171}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw172}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw174}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw175}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw176}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw177}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw178}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw179}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw180}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw181}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw183}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw184}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw185}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw186}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw187}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw188}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw189}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{_, _}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw190}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw192}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw193}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw194}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw195}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw196}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw197}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw198}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)), b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw199}:
      K.none.some(Bool, {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}, b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw201}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw202}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw203}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw204}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw205}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw206}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw207}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw208}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}, b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw210}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw211}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw212}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw213}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw214}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw215}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw216}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw217}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}, b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw219}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw220}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw221}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw222}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw223}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw224}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw225}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(x)), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{_}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw226}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}, b, e)
