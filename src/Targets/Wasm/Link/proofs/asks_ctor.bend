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
import ../../../../Shared/proofs/kit.bend as K
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct

# Tests of the label
# ------------------

def ctor.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.zero()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw227}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw227}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw227}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw228}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw228}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw228}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw229}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw229}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw229}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw230}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw230}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw230}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw231}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw231}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw231}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw232}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw232}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw232}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw233}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw233}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw233}, Nt.Name.zero())), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw234}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw234}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw234}, Nt.Name.zero())), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.zero())), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.zero())), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.zero())), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.zero())), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.zero())), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.zero())), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.zero())), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.zero())), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.zero())), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.zero())), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.zero())), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.zero())), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.zero())), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.zero())), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.zero())) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw235}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.zero{}, Nt.Wd.arr{a, s, k, uw235}), Ct.Lab(Nt.Wd.arr{a, s, k, uw235}, Nt.Name.zero())), b, e)

def ctor.succ(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.succ()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw236}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw236}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw236}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw237}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw237}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw237}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw238}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw238}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw238}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw239}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw239}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw239}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw240}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw240}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw240}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw241}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw241}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw241}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw242}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw242}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw242}, Nt.Name.succ())), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw243}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw243}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw243}, Nt.Name.succ())), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.succ())), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.succ())), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.succ())), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.succ())), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.succ())), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.succ())), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.succ())), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.succ())), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.succ())), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.succ())), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.succ())), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.succ())), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.succ())), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.succ())), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.succ())) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw244}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.succ{}, Nt.Wd.arr{a, s, k, uw244}), Ct.Lab(Nt.Wd.arr{a, s, k, uw244}, Nt.Name.succ())), b, e)

def ctor.wnil(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wnil()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw245}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw245}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw245}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw246}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw246}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw246}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw247}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw247}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw247}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw248}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw248}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw248}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw249}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw249}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw249}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw250}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw250}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw250}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw251}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw251}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw251}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw252}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw252}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw252}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Pg.Program.name.wnil())), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Pg.Program.name.wnil())) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw253}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wnil{}, Nt.Wd.arr{a, s, k, uw253}), Ct.Lab(Nt.Wd.arr{a, s, k, uw253}, Pg.Program.name.wnil())), b, e)

def ctor.wcon(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wcon()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw254}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw254}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw254}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw255}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw255}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw255}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw256}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw256}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw256}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw257}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw257}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw257}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw258}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw258}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw258}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw259}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw259}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw259}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw260}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw260}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw260}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw261}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw261}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw261}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Pg.Program.name.wcon())), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Pg.Program.name.wcon())) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw262}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.wcon{}, Nt.Wd.arr{a, s, k, uw262}), Ct.Lab(Nt.Wd.arr{a, s, k, uw262}, Pg.Program.name.wcon())), b, e)

def ctor.u32(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.u32()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw263}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw263}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw263}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw264}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw264}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw264}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw265}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw265}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw265}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw266}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw266}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw266}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw267}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw267}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw267}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw268}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw268}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw268}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw269}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw269}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw269}, Nt.Name.u32())), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw270}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw270}), Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw270}, Nt.Name.u32())), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.ctor{k}), Ct.Lab(Nt.Wd.ctor{k}, Nt.Name.u32())), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.odd{k}), Ct.Lab(Nt.Wd.odd{k}, Nt.Name.u32())), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.lab{k}), Ct.Lab(Nt.Wd.lab{k}, Nt.Name.u32())), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.rfl{}), Ct.Lab(Nt.Wd.rfl{}, Nt.Name.u32())), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.opq{}), Ct.Lab(Nt.Wd.opq{}, Nt.Name.u32())), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nil{}), Ct.Lab(Nt.Wd.nil{}, Nt.Name.u32())), b, e)
    case Nt.Wd.nat{0n}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nat{0n}), Ct.Lab(Nt.Wd.nat{0n}, Nt.Name.u32())), b, e)
    case Nt.Wd.nat{1n++c}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.nat{1n+c}), Ct.Lab(Nt.Wd.nat{1n+c}, Nt.Name.u32())), b, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.word{0n, WNil{}}), Ct.Lab(Nt.Wd.word{0n, WNil{}}, Nt.Name.u32())), b, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.word{1n+c, WCon{b0, x0}}), Ct.Lab(Nt.Wd.word{1n+c, WCon{b0, x0}}, Nt.Name.u32())), b, e)
    case Nt.Wd.u32{+x0}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.u32{x0}), Ct.Lab(Nt.Wd.u32{x0}, Nt.Name.u32())), b, e)
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.fun{f}), Ct.Lab(Nt.Wd.fun{f}, Nt.Name.u32())), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.exp{f}), Ct.Lab(Nt.Wd.exp{f}, Nt.Name.u32())), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.none{}), Ct.Lab(Nt.Wd.none{}, Nt.Name.u32())), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.hdr{c, f}), Ct.Lab(Nt.Wd.hdr{c, f}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.fwd{a}), Ct.Lab(Nt.Wd.fwd{a}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.adr{a}), Ct.Lab(Nt.Wd.adr{a}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.num{c}), Ct.Lab(Nt.Wd.num{c}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.slot{a, c}), Ct.Lab(Nt.Wd.slot{a, c}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.raw{bs}), Ct.Lab(Nt.Wd.raw{bs}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.flat{ws, pg}), Ct.Lab(Nt.Wd.flat{ws, pg}, Nt.Name.u32())) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw271}:
      K.some.inj(Bool, Bool.or(Ct.Is(Nt.Special.u32{}, Nt.Wd.arr{a, s, k, uw271}), Ct.Lab(Nt.Wd.arr{a, s, k, uw271}, Nt.Name.u32())), b, e)

def none(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.ctor{j}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Lab(x, j) == b : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw272}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw272}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw273}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw273}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw274}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw274}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw275}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw275}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw276}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw276}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw277}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw277}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw278}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw278}, j), b, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw279}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw279}, j), b, e)
    case Nt.Wd.ctor{+k}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.ctor{k}, j), b, e)
    case Nt.Wd.odd{+k}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.odd{k}, j), b, e)
    case Nt.Wd.lab{+k}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.lab{k}, j), b, e)
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.rfl{}, j), b, e)
    case Nt.Wd.opq{}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.opq{}, j), b, e)
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.nil{}, j), b, e)
    case Nt.Wd.nat{0n}:
      Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.zero(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), False{}, Sp.not.zero(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), b, e))
    case Nt.Wd.nat{1n++c}:
      Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.succ(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), False{}, Sp.not.succ(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), b, e))
    case Nt.Wd.word{0n, WNil{}}:
      Equal.trans(Bool, False{}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{}, Sp.not.wnil(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, e))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      Equal.trans(Bool, False{}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{}, Sp.not.wcon(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.u32(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), False{}, Sp.not.u32(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), b, e))
    case Nt.Wd.fun{+f}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.fun{f}, j), b, e)
    case Nt.Wd.exp{+f}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.exp{f}, j), b, e)
    case Nt.Wd.none{}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.none{}, j), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.hdr{c, f}, j) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.fwd{a}, j) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.adr{a}, j) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.num{c}, j) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.slot{a, c}, j) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.raw{bs}, j) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Ct.Lab(Nt.Wd.flat{ws, pg}, j) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw280}:
      K.some.inj(Bool, Ct.Lab(Nt.Wd.arr{a, s, k, uw280}, j), b, e)
