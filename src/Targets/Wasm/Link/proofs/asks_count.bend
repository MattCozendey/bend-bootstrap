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
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw21}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, j), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw22}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw22}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw23}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw23}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw24}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw24}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw25}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw25}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw26}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw26}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw27}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw27}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw28}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw28}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw29}:
      K.none.some(Bool, {Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw29}) == b : Bool}, b, e)

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Counts(x, 1n+p) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw30}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw31}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw31}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw32}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw32}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw33}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw33}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw34}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw34}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw35}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw35}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw36}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw36}, 1n+p) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw37}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw37}, 1n+p) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw38}:
      K.none.some(Bool, {Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw38}, 1n+p) == b : Bool}, b, e)

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw39}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw40}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw41}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw42}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw43}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw44}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw45}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw46}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Bool, {False{} == b : Bool}, b, e)

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw47}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw48}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw48}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw48})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw49}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw49}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw49})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw50}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw50}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw50})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw51}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw51}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw51})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw52}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw52}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw52})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw53}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw53}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw53})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw54}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw54}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw54})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw55}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw55}), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw55})) == b : Bool}, b, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw56}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.zero()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw57}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw57})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw57})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw58}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw58})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw58})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw59}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw59})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw59})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw60}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw60})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw60})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw61}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw61})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw61})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw62}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw62})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw62})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw63}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw63})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw63})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw64}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw64})), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw64})) == b : Bool}, b, e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw65}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw66}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw66})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw66}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw67}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw67})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw67}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw68}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw68})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw68}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw69}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw69})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw69}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw70}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw70})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw70}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw71}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw71})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw71}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw72}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw72})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw72}, 1n+p)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw73}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw73})), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw73}, 1n+p)) == b : Bool}, b, e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw74}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.zero()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw75}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw75})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw76}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw76})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw77}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw77})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw78}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw78})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw79}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw79})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw80}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw80})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw81}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw81})), False{}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw82}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw82})), False{}) == b : Bool}, b, e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw83}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw84}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw84}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw84}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw85}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw85}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw85}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw86}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw86}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw86}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw87}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw87}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw87}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw88}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw88}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw88}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw89}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw89}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw89}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw90}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw90}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw90}, 1n)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw91}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw91}), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw91}, 1n)) == b : Bool}, b, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw92}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.succ()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw93}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw93})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw93})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw94}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw94})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw94})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw95}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw95})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw95})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw96}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw96})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw96})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw97}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw97})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw97})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw98}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw98})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw98})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw99}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw99})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw99})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw100}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw100})), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw100})) == b : Bool}, b, e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw101}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw102}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw102})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw102}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw103}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw103})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw103}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw104}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw104})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw104}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw105}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw105})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw105}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw106}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw106})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw106}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw107}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw107})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw107}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw108}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw108})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw108}, 1n+p)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw109}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw109})), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw109}, 1n+p)) == b : Bool}, b, e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw110}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.succ()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw111}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw111})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw112}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw112})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw113}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw113})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw114}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw114})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw115}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw115})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw116}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw116})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw117}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw117})), False{}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw118}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw118})), False{}) == b : Bool}, b, e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw119}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw120}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw120}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw120})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw121}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw121}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw121})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw122}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw122}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw122})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw123}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw123}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw123})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw124}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw124}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw124})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw125}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw125}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw125})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw126}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw126}), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw126})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw127}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw127}), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw127})) == b : Bool}, b, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw128}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw129}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw129})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw129})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw130}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw130})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw130})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw131}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw131})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw131})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw132}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw132})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw132})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw133}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw133})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw133})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw134}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw134})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw134})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw135}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw135})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw135})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw136}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw136})), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw136})) == b : Bool}, b, e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw137}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw138}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw138})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw138}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw139}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw139})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw139}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw140}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw140})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw140}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw141}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw141})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw141}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw142}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw142})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw142}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw143}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw143})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw143}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw144}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw144})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw144}, 1n+p)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw145}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw145})), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw145}, 1n+p)) == b : Bool}, b, e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw146}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wnil()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw147}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw147})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw148}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw148})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw149}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw149})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw150}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw150})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw151}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw151})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw152}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw152})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw153}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw153})), False{}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw154}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw154})), False{}) == b : Bool}, b, e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw155}:
      Equal.trans(Bool, Nat.is_eq(c, 2n), Nat.is_eq(2n, c), b, Q.neq.sym(c, 2n), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 2n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw156}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw156}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw156}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw157}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw157}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw157}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw158}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw158}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw158}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw159}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw159}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw159}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw160}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw160}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw160}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw161}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw161}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw161}, 2n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw162}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw162}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw162}, 2n)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw163}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw163}), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw163}, 2n)) == b : Bool}, b, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw164}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw165}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw165})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw165})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw166}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw166})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw166})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw167}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw167})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw167})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw168}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw168})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw168})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw169}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw169})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw169})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw170}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw170})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw170})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw171}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw171})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw171})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw172}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw172})), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw172})) == b : Bool}, b, e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw173}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw174}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw174})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw174}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw175}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw175})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw175}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw176}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw176})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw176}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw177}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw177})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw177}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw178}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw178})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw178}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw179}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw179})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw179}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw180}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw180})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw180}, 1n+p)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw181}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw181})), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw181}, 1n+p)) == b : Bool}, b, e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw182}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Pg.Program.name.wcon()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw183}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw183})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw184}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw184})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw185}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw185})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw186}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw186})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw187}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw187})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw188}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw188})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw189}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw189})), False{}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw190}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw190})), False{}) == b : Bool}, b, e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw191}:
      Equal.trans(Bool, Nat.is_eq(c, 1n), Nat.is_eq(1n, c), b, Q.neq.sym(c, 1n), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw192}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw192}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw192}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw193}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw193}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw193}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw194}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw194}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw194}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw195}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw195}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw195}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw196}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw196}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw196}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw197}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw197}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw197}, 1n)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw198}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw198}), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw198}, 1n)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw199}:
      K.none.some(Bool, {Bool.or(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw199}), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw199}, 1n)) == b : Bool}, b, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw200}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(0n, c), b, zero.ne(c, h0), out(Sd.Name.is_eq(k, Nt.Name.u32()), 0n, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw201}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw201})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw201})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw202}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw202})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw202})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw203}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw203})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw203})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw204}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw204})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw204})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw205}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw205})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw205})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw206}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw206})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw206})) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw207}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw207})), Ct.Plain(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw207})) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw208}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw208})), Ct.Plain(Nt.Wd.arr{ax, sx, kx, uw208})) == b : Bool}, b, e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw209}:
      Equal.trans(Bool, Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw210}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw210})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw210}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw211}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw211})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw211}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw212}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw212})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw212}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw213}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw213})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw213}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw214}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw214})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw214}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw215}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw215})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw215}, 1n+p)) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw216}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw216})), Ct.Counts(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw216}, 1n+p)) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw217}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw217})), Ct.Counts(Nt.Wd.arr{ax, sx, kx, uw217}, 1n+p)) == b : Bool}, b, e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw218}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      Equal.trans(Bool, False{}, Nat.is_eq(1n+p, c), b, big.ne(1n+p, c, 16n, hp, h3), out(Sd.Name.is_eq(k, Nt.Name.u32()), 1n+p, c, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw219}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw219})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw220}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw220})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw221}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw221})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw222}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw222})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw223}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw223})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw224}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw224})), False{}) == b : Bool}, b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw225}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw225})), False{}) == b : Bool}, b, e)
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
    case Nt.Wd.arr{+ax, +sx, +kx, +uw226}:
      K.none.some(Bool, {Bool.and(Bool.not(Ct.Packed(Nt.Wd.arr{ax, sx, kx, uw226})), False{}) == b : Bool}, b, e)
