# Link: what a test of a constructor says
# =======================================
#
# The parts of the code (Ct), put together, are what Native says of the word: whether it
# is a constructor of the label k.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/kit.bend as K
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct

# Tests of the label
# ------------------

def ctor.spec(x: Nt.Wd, +s: Nt.Special, +j: Tb.Key(), -y: Nt.Wd, -b: Bool,
  h0: @+e: {Some{Sd.Name.is_eq(Nt.Name.zero(), j)} == Some{b} : Maybe<&2, Bool>} -> {Bool.or(Ct.Is.num(0n, s), False{}) == b : Bool},
  h1: @+e: {Some{Sd.Name.is_eq(Nt.Name.succ(), j)} == Some{b} : Maybe<&2, Bool>} -> {Bool.or(Ct.Is.num(1n, s), False{}) == b : Bool},
  h2: @+e: {Some{Sd.Name.is_eq(Pg.Program.name.wnil(), j)} == Some{b} : Maybe<&2, Bool>} -> {Bool.or(Ct.Is.num(2n, s), False{}) == b : Bool},
  h3: @+e: {Some{Sd.Name.is_eq(Pg.Program.name.wcon(), j)} == Some{b} : Maybe<&2, Bool>} -> {Bool.or(Ct.Is.num(3n, s), False{}) == b : Bool},
  h4: @+e: {Some{Sd.Name.is_eq(Nt.Name.u32(), j)} == Some{b} : Maybe<&2, Bool>} -> {Bool.or(Ct.Is.num(4n, s), False{}) == b : Bool},
  e: {Nt.Test.run(Nt.Test.ctor{j}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(s, x), Ct.Lab(x, j)) == b : Bool}:
  match x e:
    case Nt.Wd.nat{0n} e0: h0(e0)
    case Nt.Wd.nat{1n+_} e0: h1(e0)
    case Nt.Wd.word{0n, WNil{}} e0: h2(e0)
    case Nt.Wd.word{1n+_, WCon{_, _}} e0: h3(e0)
    case Nt.Wd.u32{_} e0: h4(e0)
    case Nt.Wd.hdr{_, _} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.fwd{_} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.adr{_} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.num{_} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.slot{_, _} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.raw{_} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.flat{_, _} e0: K.none.some(Bool, {False{} == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, _}, _, _, _} e0: K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e0)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.ctor{+k} e0: K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e0)
    case Nt.Wd.odd{+k} e0: K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e0)
    case Nt.Wd.lab{_} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.rfl{} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.opq{} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.nil{} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.fun{_} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.exp{_} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.none{} e0: K.some.inj(Bool, False{}, b, e0)
    case Nt.Wd.arr{_, _, _, _} e0: K.some.inj(Bool, False{}, b, e0)

def ctor.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.zero()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())) == b : Bool}:
  ctor.spec(x, Nt.Special.zero{}, Nt.Name.zero(), y, b, +e0 => K.some.inj(Bool, True{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), e)

def ctor.succ(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.succ()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())) == b : Bool}:
  ctor.spec(x, Nt.Special.succ{}, Nt.Name.succ(), y, b, +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, True{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), e)

def ctor.wnil(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wnil()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())) == b : Bool}:
  ctor.spec(x, Nt.Special.wnil{}, Pg.Program.name.wnil(), y, b, +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, True{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), e)

def ctor.wcon(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wcon()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())) == b : Bool}:
  ctor.spec(x, Nt.Special.wcon{}, Pg.Program.name.wcon(), y, b, +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, True{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), e)

def ctor.u32(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.u32()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())) == b : Bool}:
  ctor.spec(x, Nt.Special.u32{}, Nt.Name.u32(), y, b, +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, False{}, b, e0), +e0 => K.some.inj(Bool, True{}, b, e0), e)

def none.num(+nm: Tb.Key(), +j: Tb.Key(), -b: Bool, h: {Sd.Name.is_eq(nm, j) == False{} : Bool}, e: {Some{Sd.Name.is_eq(nm, j)} == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Equal.trans(Bool, False{}, Sd.Name.is_eq(nm, j), b, Equal.sym(Bool, Sd.Name.is_eq(nm, j), False{}, h), K.some.inj(Bool, Sd.Name.is_eq(nm, j), b, e))

def none.nat(n: Nat) -> {Ct.Is(Nt.Special.none{}, Nt.Wd.nat{n}) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def none.word(n: Nat, w: Word(n)) -> {Ct.Is(Nt.Special.none{}, Nt.Wd.word{n, w}) == False{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+_ WCon{_, _}: {==}

def none.is(x: Nt.Wd) -> {Ct.Is(Nt.Special.none{}, x) == False{} : Bool}:
  Nv.wd.at.f2(7n, 8n, Bool, x, u => Ct.Is(Nt.Special.none{}, u), _ => False{}, u => b => {b == False{} : Bool}, _ => {==}, {==}, +n => none.nat(n), +n => +w => none.word(n, w))

def none(+x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.ctor{j}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Lab(x, j) == b : Bool}:
  %none.is(x) : {Bool.or(_, Ct.Lab(x, j)) == b : Bool}
  ctor.spec(x, Nt.Special.none{}, j, y, b,
    +e0 => none.num(Nt.Name.zero(), j, b, Sp.not.zero(j, s), e0),
    +e0 => none.num(Nt.Name.succ(), j, b, Sp.not.succ(j, s), e0),
    +e0 => none.num(Pg.Program.name.wnil(), j, b, Sp.not.wnil(j, s), e0),
    +e0 => none.num(Pg.Program.name.wcon(), j, b, Sp.not.wcon(j, s), e0),
    +e0 => none.num(Nt.Name.u32(), j, b, Sp.not.u32(j, s), e0), e)
