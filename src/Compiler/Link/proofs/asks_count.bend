# Link: what a test of the count of fields says
# =============================================
#
# The test Nt.Test.count{k, i} looks only at how many fields the word has: Native says
# something of it when the word has the label k.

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
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, j), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Plain(Nt.Wd.odd{k}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.lab{k}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.rfl{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.opq{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.nil{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      other({Ct.Plain(Nt.Wd.nat{0n}) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 0n, 0n, b, Sp.not.zero(j, s), e)
    case Nt.Wd.nat{1n++c}:
      other({Ct.Plain(Nt.Wd.nat{1n+c}) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 0n, 1n, b, Sp.not.succ(j, s), e)
    case Nt.Wd.word{0n, WNil{}}:
      other({Ct.Plain(Nt.Wd.word{0n, WNil{}}) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, 0n, b, Sp.not.wnil(j, s), e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      other({Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}}) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 0n, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{+x0}:
      other({Ct.Plain(Nt.Wd.u32{x0}) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 0n, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.fun{f}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.exp{f}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.none{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.hdr{c, f}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.fwd{a}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.adr{a}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.num{c}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.slot{a, c}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.raw{bs}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.flat{ws, pg}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.arr{ax, sx, kx}) == b : Bool}, b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Counts(x, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Counts(Nt.Wd.odd{k}, 1n+p), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.lab{k}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.rfl{}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.opq{}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.nil{}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      other({Ct.Counts(Nt.Wd.nat{0n}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.zero(), j), 1n+p, 0n, b, Sp.not.zero(j, s), e)
    case Nt.Wd.nat{1n++c}:
      other({Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.succ(), j), 1n+p, 1n, b, Sp.not.succ(j, s), e)
    case Nt.Wd.word{0n, WNil{}}:
      other({Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), 1n+p, 0n, b, Sp.not.wnil(j, s), e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      other({Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p) == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{+x0}:
      other({Ct.Counts(Nt.Wd.u32{x0}, 1n+p) == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.fun{f}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.exp{f}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.none{}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.fwd{a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.adr{a}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.num{c}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.slot{a, c}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.raw{bs}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p) == b : Bool}, b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.lab{+k}:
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
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), 1n+p, 2n, b, Sp.not.wcon(j, s), e)
    case Nt.Wd.u32{+x0}:
      other({False{} == b : Bool}, Sd.Name.is_eq(Nt.Name.u32(), j), 1n+p, 1n, b, Sp.not.u32(j, s), e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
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
    case Nt.Wd.arr{_, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Plain(Nt.Wd.nat{0n})), b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Plain(Nt.Wd.word{0n, WNil{}})) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx}), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Plain(Nt.Wd.word{0n, WNil{}})) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Counts(Nt.Wd.odd{k}, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Counts(Nt.Wd.lab{k}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Counts(Nt.Wd.rfl{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Counts(Nt.Wd.opq{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Counts(Nt.Wd.nil{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Counts(Nt.Wd.u32{x0}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Counts(Nt.Wd.fun{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Counts(Nt.Wd.exp{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Counts(Nt.Wd.none{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Counts(Nt.Wd.fwd{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Counts(Nt.Wd.adr{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Counts(Nt.Wd.num{c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Counts(Nt.Wd.slot{a, c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Counts(Nt.Wd.raw{bs}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p)) == b : Bool}, b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), False{}) == b : Bool}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Counts(Nt.Wd.odd{k}, 1n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Counts(Nt.Wd.lab{k}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Counts(Nt.Wd.rfl{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Counts(Nt.Wd.opq{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Counts(Nt.Wd.nil{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Counts(Nt.Wd.nat{0n}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 1n)), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Counts(Nt.Wd.u32{x0}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Counts(Nt.Wd.fun{f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Counts(Nt.Wd.exp{f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Counts(Nt.Wd.none{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Counts(Nt.Wd.hdr{c, f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Counts(Nt.Wd.fwd{a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Counts(Nt.Wd.adr{a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Counts(Nt.Wd.num{c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Counts(Nt.Wd.slot{a, c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Counts(Nt.Wd.raw{bs}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx}), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n)) == b : Bool}, b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Plain(Nt.Wd.nat{0n})) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Plain(Nt.Wd.word{0n, WNil{}})) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Counts(Nt.Wd.odd{k}, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Counts(Nt.Wd.lab{k}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Counts(Nt.Wd.rfl{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Counts(Nt.Wd.opq{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Counts(Nt.Wd.nil{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Counts(Nt.Wd.nat{0n}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Counts(Nt.Wd.u32{x0}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Counts(Nt.Wd.fun{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Counts(Nt.Wd.exp{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Counts(Nt.Wd.none{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Counts(Nt.Wd.fwd{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Counts(Nt.Wd.adr{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Counts(Nt.Wd.num{c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Counts(Nt.Wd.slot{a, c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Counts(Nt.Wd.raw{bs}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p)) == b : Bool}, b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), False{}) == b : Bool}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Plain(Nt.Wd.nat{0n})) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Plain(Nt.Wd.word{0n, WNil{}})), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx}), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Plain(Nt.Wd.nat{0n})) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), b, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 0n), Nat.is_eq(0n, 0n), b, Q.neq.sym(0n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Counts(Nt.Wd.odd{k}, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Counts(Nt.Wd.lab{k}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Counts(Nt.Wd.rfl{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Counts(Nt.Wd.opq{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Counts(Nt.Wd.nil{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Counts(Nt.Wd.nat{0n}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Counts(Nt.Wd.u32{x0}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Counts(Nt.Wd.fun{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Counts(Nt.Wd.exp{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Counts(Nt.Wd.none{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Counts(Nt.Wd.fwd{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Counts(Nt.Wd.adr{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Counts(Nt.Wd.num{c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Counts(Nt.Wd.slot{a, c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Counts(Nt.Wd.raw{bs}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p)) == b : Bool}, b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Nat.is_eq(0n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(0n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(0n, 1n+p), Nat.is_eq(1n+p, 0n), b, Q.neq.sym(0n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 0n), b, e)))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), False{}) == b : Bool}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 2n), Nat.is_eq(2n, c), b, Q.neq.sym(c, 2n), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Counts(Nt.Wd.odd{k}, 2n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Counts(Nt.Wd.lab{k}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Counts(Nt.Wd.rfl{}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Counts(Nt.Wd.opq{}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Counts(Nt.Wd.nil{}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Counts(Nt.Wd.nat{0n}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 2n)), b, e)
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Counts(Nt.Wd.u32{x0}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Counts(Nt.Wd.fun{f}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Counts(Nt.Wd.exp{f}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Counts(Nt.Wd.none{}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Counts(Nt.Wd.hdr{c, f}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Counts(Nt.Wd.fwd{a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Counts(Nt.Wd.adr{a}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Counts(Nt.Wd.num{c}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Counts(Nt.Wd.slot{a, c}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Counts(Nt.Wd.raw{bs}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Counts(Nt.Wd.flat{ws, pg}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx}), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 2n)) == b : Bool}, b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Plain(Nt.Wd.nat{0n})) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Plain(Nt.Wd.word{0n, WNil{}})) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 0n), b, Equal.sym(Bool, Nat.is_eq(2n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 0n), Nat.is_eq(0n, 2n), b, Q.neq.sym(2n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Plain(Nt.Wd.u32{x0})) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Counts(Nt.Wd.odd{k}, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Counts(Nt.Wd.lab{k}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Counts(Nt.Wd.rfl{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Counts(Nt.Wd.opq{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Counts(Nt.Wd.nil{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Counts(Nt.Wd.nat{0n}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), Ct.Counts(Nt.Wd.u32{x0}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Counts(Nt.Wd.fun{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Counts(Nt.Wd.exp{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Counts(Nt.Wd.none{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Counts(Nt.Wd.fwd{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Counts(Nt.Wd.adr{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Counts(Nt.Wd.num{c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Counts(Nt.Wd.slot{a, c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Counts(Nt.Wd.raw{bs}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p)) == b : Bool}, b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Nat.is_eq(2n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(2n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(2n, 1n+p), Nat.is_eq(1n+p, 2n), b, Q.neq.sym(2n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 2n), b, e)))
    case Nt.Wd.u32{+x0}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.u32{x0})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), False{}) == b : Bool}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.odd{k}), Ct.Counts(Nt.Wd.odd{k}, 1n)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.lab{k}), Ct.Counts(Nt.Wd.lab{k}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.rfl{}), Ct.Counts(Nt.Wd.rfl{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.opq{}), Ct.Counts(Nt.Wd.opq{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nil{}), Ct.Counts(Nt.Wd.nil{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{0n}), Ct.Counts(Nt.Wd.nat{0n}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.nat{1n+c}), Ct.Counts(Nt.Wd.nat{1n+c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{0n, WNil{}}), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Packed(Nt.Wd.u32{x0}), Ct.Counts(Nt.Wd.u32{x0}, 1n)), b, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fun{f}), Ct.Counts(Nt.Wd.fun{f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.exp{f}), Ct.Counts(Nt.Wd.exp{f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.none{}), Ct.Counts(Nt.Wd.none{}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.hdr{c, f}), Ct.Counts(Nt.Wd.hdr{c, f}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.fwd{a}), Ct.Counts(Nt.Wd.fwd{a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.adr{a}), Ct.Counts(Nt.Wd.adr{a}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.num{c}), Ct.Counts(Nt.Wd.num{c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.slot{a, c}), Ct.Counts(Nt.Wd.slot{a, c}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.raw{bs}), Ct.Counts(Nt.Wd.raw{bs}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.flat{ws, pg}), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx}), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n)) == b : Bool}, b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Plain(Nt.Wd.odd{k})), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Plain(Nt.Wd.lab{k})) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Plain(Nt.Wd.rfl{})) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Plain(Nt.Wd.opq{})) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Plain(Nt.Wd.nil{})) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Plain(Nt.Wd.nat{0n})) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Plain(Nt.Wd.nat{1n+c})) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Plain(Nt.Wd.word{0n, WNil{}})) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Plain(Nt.Wd.word{1n+c, WCon{b0, x0}})) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 0n), b, Equal.sym(Bool, Nat.is_eq(1n, 0n), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 0n), Nat.is_eq(0n, 1n), b, Q.neq.sym(1n, 0n), K.some.inj(Bool, Nat.is_eq(0n, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Plain(Nt.Wd.fun{f})) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Plain(Nt.Wd.exp{f})) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Plain(Nt.Wd.none{})) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Plain(Nt.Wd.hdr{c, f})) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Plain(Nt.Wd.fwd{a})) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Plain(Nt.Wd.adr{a})) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Plain(Nt.Wd.num{c})) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Plain(Nt.Wd.slot{a, c})) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Plain(Nt.Wd.raw{bs})) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Plain(Nt.Wd.flat{ws, pg})) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Plain(Nt.Wd.arr{ax, sx, kx})) == b : Bool}, b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), Ct.Counts(Nt.Wd.odd{k}, 1n+p)), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), Ct.Counts(Nt.Wd.lab{k}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), Ct.Counts(Nt.Wd.rfl{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), Ct.Counts(Nt.Wd.opq{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), Ct.Counts(Nt.Wd.nil{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), Ct.Counts(Nt.Wd.nat{0n}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), Ct.Counts(Nt.Wd.nat{1n+c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), Ct.Counts(Nt.Wd.word{0n, WNil{}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), Ct.Counts(Nt.Wd.word{1n+c, WCon{b0, x0}}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), Ct.Counts(Nt.Wd.fun{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), Ct.Counts(Nt.Wd.exp{f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), Ct.Counts(Nt.Wd.none{}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), Ct.Counts(Nt.Wd.hdr{c, f}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), Ct.Counts(Nt.Wd.fwd{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), Ct.Counts(Nt.Wd.adr{a}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), Ct.Counts(Nt.Wd.num{c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), Ct.Counts(Nt.Wd.slot{a, c}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), Ct.Counts(Nt.Wd.raw{bs}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), Ct.Counts(Nt.Wd.flat{ws, pg}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), Ct.Counts(Nt.Wd.arr{ax, sx, kx}, 1n+p)) == b : Bool}, b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ctor{+k}:
      out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, 0n, b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.and(Bool.not(Ct.Packed(Nt.Wd.odd{k})), False{}), b, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.lab{k})), False{}) == b : Bool}, b, e)
    case Nt.Wd.rfl{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.rfl{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.opq{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.opq{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nil{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nil{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{0n})), False{}) == b : Bool}, b, e)
    case Nt.Wd.nat{1n++c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.nat{1n+c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{0n, WNil{}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.word{1n+c, WCon{b0, x0}})), False{}) == b : Bool}, b, e)
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Nat.is_eq(1n, 1n+p), b, Equal.sym(Bool, Nat.is_eq(1n, 1n+p), False{}, d), Equal.trans(Bool, Nat.is_eq(1n, 1n+p), Nat.is_eq(1n+p, 1n), b, Q.neq.sym(1n, 1n+p), K.some.inj(Bool, Nat.is_eq(1n+p, 1n), b, e)))
    case Nt.Wd.fun{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fun{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.exp{f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.none{})), False{}) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.hdr{c, f})), False{}) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.fwd{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.adr{a})), False{}) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.num{c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.slot{a, c})), False{}) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.raw{bs})), False{}) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.flat{ws, pg})), False{}) == b : Bool}, b, e)
    case Nt.Wd.arr{+ax, +sx, +kx}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx})), False{}) == b : Bool}, b, e)
