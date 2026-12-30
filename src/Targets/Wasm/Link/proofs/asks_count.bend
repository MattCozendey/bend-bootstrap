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
def celled.zero(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, o: Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u})) -> {False{} == Nat.is_eq(0n, c) : Bool}:
  (_, (_, (h0, _))) = o
  zero.ne(c, h0)

def celled.big(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +d: Bool, +a: Nat, +u: Bool, o: Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}) -> {False{} == Nat.is_eq(1n+p, c) : Bool}:
  (_, (_, (_, h3))) = o
  big.ne(1n+p, c, 16n, hp, h3)

# Shared dispatcher for Nt.Test.count{j, i}
# -----------------------------------------

def ok.one(c: Bool, +a: Nat, +i: Nat, g: Bool) -> Bool:
  match c:
    case True{}:
      match g:
        case True{}:
          Nat.is_eq(a, i)
        case False{}:
          Bool.not(Nat.is_eq(a, i))
    case False{}:
      True{}

def hit.one(c: Bool, +a: Nat, +i: Nat, -b: Bool, g: Bool,
  ok: {ok.one(c, a, i, g) == True{} : Bool},
  e: {Nt.Test.count.if(c, i, a) == Some{b} : Maybe<&2, Bool>}) -> {g == b : Bool}:
  match c:
    case False{}:
      K.none.some(Bool, {g == b : Bool}, b, e)
    case True{}:
      match g:
        case True{}:
          K.trans3(Bool, True{}, Nat.is_eq(a, i), Nat.is_eq(i, a), b, Equal.sym(Bool, Nat.is_eq(a, i), True{}, ok), Q.neq.sym(a, i), K.some.inj(Bool, Nat.is_eq(i, a), b, e))
        case False{}:
          K.trans3(Bool, False{}, Nat.is_eq(a, i), Nat.is_eq(i, a), b, Equal.sym(Bool, Nat.is_eq(a, i), False{}, K.not.t(Nat.is_eq(a, i), ok)), Q.neq.sym(a, i), K.some.inj(Bool, Nat.is_eq(i, a), b, e))

def num.ok(+j: Tb.Key(), +i: Nat, +g: Bool) -> Bool:
  ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g) &&
  (ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) &&
  (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) &&
  (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) &&
   ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))))

def num.other(+j: Tb.Key(), +i: Nat, +g: Bool, +s: Sp.Other(j)) -> {num.ok(j, i, g) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), False{}, Sp.not.zero(j, s)) : {ok.one(_, 0n, i, g) && (ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)))) == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), False{}, Sp.not.succ(j, s)) : {ok.one(_, 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))) == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{}, Sp.not.wnil(j, s)) : {ok.one(_, 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)) == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{}, Sp.not.wcon(j, s)) : {ok.one(_, 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g) == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), False{}, Sp.not.u32(j, s)) : {ok.one(_, 1n, i, g) == True{} : Bool}
  {==}

def not.eq(+a: Nat, +i: Nat, d: {Nat.is_eq(a, i) == False{} : Bool}) -> {Bool.not(Nat.is_eq(a, i)) == True{} : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_eq(a, i), False{}, d)

def not.eq.r(+a: Nat, +i: Nat, d: {Nat.is_eq(a, i) == False{} : Bool}) -> {Bool.and(Bool.not(Nat.is_eq(a, i)), True{}) == True{} : Bool}:
  K.and.i(Bool.not(Nat.is_eq(a, i)), True{}, not.eq(a, i, d), {==})

def count.by(x: Nt.Wd, +j: Tb.Key(), +i: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, +g: Bool, -G: Nt.Wd -> Bool, o: Re.Ok(n, x),
  +hn: {num.ok(j, i, g) == True{} : Bool},
  e: {Nt.Test.run(Nt.Test.count{j, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  h_ptr: @+k: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) -> {Nt.Test.count.if(Sd.Name.is_eq(k, j), i, c) == Some{b} : Maybe<&2, Bool>} -> {G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == b : Bool},
  h_ctor: @+k: Tb.Key() -> {Nt.Test.count.if(Sd.Name.is_eq(k, j), i, 0n) == Some{b} : Maybe<&2, Bool>} -> {G(Nt.Wd.ctor{k}) == b : Bool},
  h_odd: @+k: Tb.Key() -> {Some{False{}} == Some{b} : Maybe<&2, Bool>} -> {G(Nt.Wd.odd{k}) == b : Bool},
  hg0: {G(Nt.Wd.nat{0n}) == g : Bool},
  hg1: @+c: Nat -> {G(Nt.Wd.nat{1n+c}) == g : Bool},
  hg2: {G(Nt.Wd.word{0n, WNil{}}) == g : Bool},
  hg3: @+c: Nat -> @+b0: Bool -> @+w: Word(c) -> {G(Nt.Wd.word{1n+c, WCon{b0, w}}) == g : Bool},
  hg4: @+w: Word(32n) -> {G(Nt.Wd.u32{w}) == g : Bool}) -> {G(x) == b : Bool}:
  match x o e:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u} o0 e0:
      h_ptr(k, c, d, a, u, o0, e0)
    case Nt.Wd.ctor{+k} _ e0:
      h_ctor(k, e0)
    case Nt.Wd.odd{+k} _ e0:
      h_odd(k, e0)
    case Nt.Wd.nat{0n} _ e0:
      +ok0 = K.and.l(ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))), hn)
      Equal.trans(Bool, G(Nt.Wd.nat{0n}), g, b, hg0, hit.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, b, g, ok0, e0))
    case Nt.Wd.nat{1n++c} _ e0:
      +r1 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))), hn)
      +ok1 = K.and.l(ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)), r1)
      Equal.trans(Bool, G(Nt.Wd.nat{1n+c}), g, b, hg1(c), hit.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, b, g, ok1, e0))
    case Nt.Wd.word{0n, WNil{}} _ e0:
      +r1 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))), hn)
      +r2 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)), r1)
      +ok2 = K.and.l(ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g), r2)
      Equal.trans(Bool, G(Nt.Wd.word{0n, WNil{}}), g, b, hg2, hit.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, b, g, ok2, e0))
    case Nt.Wd.word{1n++c, WCon{+b0, +w}} _ e0:
      +r1 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))), hn)
      +r2 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)), r1)
      +r3 = K.and.r(ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g), r2)
      +ok3 = K.and.l(ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g), r3)
      Equal.trans(Bool, G(Nt.Wd.word{1n+c, WCon{b0, w}}), g, b, hg3(c, b0, w), hit.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, b, g, ok3, e0))
    case Nt.Wd.u32{+w} _ e0:
      +r1 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.zero(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g))), hn)
      +r2 = K.and.r(ok.one(Sd.Name.is_eq(Nt.Name.succ(), j), 1n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g) && (ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g)), r1)
      +r3 = K.and.r(ok.one(Sd.Name.is_eq(Pg.Program.name.wnil(), j), 0n, i, g), ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g) && ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g), r2)
      +ok4 = K.and.r(ok.one(Sd.Name.is_eq(Pg.Program.name.wcon(), j), 2n, i, g), ok.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, g), r3)
      Equal.trans(Bool, G(Nt.Wd.u32{w}), g, b, hg4(w), hit.one(Sd.Name.is_eq(Nt.Name.u32(), j), 1n, i, b, g, ok4, e0))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}) == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}) == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}) == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}) == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}) == b : Bool}, b, e0)
    case Nt.Wd.lab{+k} _ e0:
      K.none.some(Bool, {G(Nt.Wd.lab{k}) == b : Bool}, b, e0)
    case Nt.Wd.rfl{} _ e0:
      K.none.some(Bool, {G(Nt.Wd.rfl{}) == b : Bool}, b, e0)
    case Nt.Wd.opq{} _ e0:
      K.none.some(Bool, {G(Nt.Wd.opq{}) == b : Bool}, b, e0)
    case Nt.Wd.nil{} _ e0:
      K.none.some(Bool, {G(Nt.Wd.nil{}) == b : Bool}, b, e0)
    case Nt.Wd.fun{+f} _ e0:
      K.none.some(Bool, {G(Nt.Wd.fun{f}) == b : Bool}, b, e0)
    case Nt.Wd.exp{+f} _ e0:
      K.none.some(Bool, {G(Nt.Wd.exp{f}) == b : Bool}, b, e0)
    case Nt.Wd.none{} _ e0:
      K.none.some(Bool, {G(Nt.Wd.none{}) == b : Bool}, b, e0)
    case Nt.Wd.hdr{+c, +f} _ e0:
      K.none.some(Bool, {G(Nt.Wd.hdr{c, f}) == b : Bool}, b, e0)
    case Nt.Wd.fwd{+a} _ e0:
      K.none.some(Bool, {G(Nt.Wd.fwd{a}) == b : Bool}, b, e0)
    case Nt.Wd.adr{+a} _ e0:
      K.none.some(Bool, {G(Nt.Wd.adr{a}) == b : Bool}, b, e0)
    case Nt.Wd.num{+c} _ e0:
      K.none.some(Bool, {G(Nt.Wd.num{c}) == b : Bool}, b, e0)
    case Nt.Wd.slot{+a, +c} _ e0:
      K.none.some(Bool, {G(Nt.Wd.slot{a, c}) == b : Bool}, b, e0)
    case Nt.Wd.raw{+bs} _ e0:
      K.none.some(Bool, {G(Nt.Wd.raw{bs}) == b : Bool}, b, e0)
    case Nt.Wd.flat{+ws, +pg} _ e0:
      K.none.some(Bool, {G(Nt.Wd.flat{ws, pg}) == b : Bool}, b, e0)
    case Nt.Wd.arr{+a, +s, +k, +u} _ e0:
      K.none.some(Bool, {G(Nt.Wd.arr{a, s, k, u}) == b : Bool}, b, e0)

def by.zero(x: Nt.Wd, +j: Tb.Key(), -y: Nt.Wd, -b: Bool, +n: Nu.Nums, +g: Bool, -G: Nt.Wd -> Bool, o: Re.Ok(n, x),
  +hn: {num.ok(j, 0n, g) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>},
  hp: @+k: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> {G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == False{} : Bool},
  hc: @+k: Tb.Key() -> {G(Nt.Wd.ctor{k}) == True{} : Bool},
  ho: @+k: Tb.Key() -> {G(Nt.Wd.odd{k}) == False{} : Bool},
  hg0: {G(Nt.Wd.nat{0n}) == g : Bool}, hg1: @+c: Nat -> {G(Nt.Wd.nat{1n+c}) == g : Bool},
  hg2: {G(Nt.Wd.word{0n, WNil{}}) == g : Bool}, hg3: @+c: Nat -> @+b0: Bool -> @+w: Word(c) -> {G(Nt.Wd.word{1n+c, WCon{b0, w}}) == g : Bool},
  hg4: @+w: Word(32n) -> {G(Nt.Wd.u32{w}) == g : Bool}) -> {G(x) == b : Bool}:
  count.by(x, j, 0n, y, b, n, g, G, o, hn, e,
    +k => +c => +d0 => +a0 => +u0 => o0 => e0 => K.trans3(Bool, G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d0, a0, u0}), False{}, Nat.is_eq(0n, c), b, hp(k, c, d0, a0, u0), celled.zero(n, k, c, d0, a0, u0, o0), out(Sd.Name.is_eq(k, j), 0n, c, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.ctor{k}), True{}, b, hc(k), out(Sd.Name.is_eq(k, j), 0n, 0n, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.odd{k}), False{}, b, ho(k), K.some.inj(Bool, False{}, b, e0)),
    hg0, hg1, hg2, hg3, hg4)

def by.some(x: Nt.Wd, +j: Tb.Key(), +p: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, +g: Bool, -G: Nt.Wd -> Bool, o: Re.Ok(n, x),
  +hn: {num.ok(j, 1n+p, g) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>},
  hp: @+k: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> {G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == Nat.is_eq(c, 1n+p) : Bool},
  hc: @+k: Tb.Key() -> {G(Nt.Wd.ctor{k}) == False{} : Bool},
  ho: @+k: Tb.Key() -> {G(Nt.Wd.odd{k}) == False{} : Bool},
  hg0: {G(Nt.Wd.nat{0n}) == g : Bool}, hg1: @+c: Nat -> {G(Nt.Wd.nat{1n+c}) == g : Bool},
  hg2: {G(Nt.Wd.word{0n, WNil{}}) == g : Bool}, hg3: @+c: Nat -> @+b0: Bool -> @+w: Word(c) -> {G(Nt.Wd.word{1n+c, WCon{b0, w}}) == g : Bool},
  hg4: @+w: Word(32n) -> {G(Nt.Wd.u32{w}) == g : Bool}) -> {G(x) == b : Bool}:
  count.by(x, j, 1n+p, y, b, n, g, G, o, hn, e,
    +k => +c => +d0 => +a0 => +u0 => _ => e0 => K.trans3(Bool, G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d0, a0, u0}), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), b, hp(k, c, d0, a0, u0), Q.neq.sym(c, 1n+p), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.ctor{k}), False{}, b, hc(k), out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.odd{k}), False{}, b, ho(k), K.some.inj(Bool, False{}, b, e0)),
    hg0, hg1, hg2, hg3, hg4)

def by.many(x: Nt.Wd, +j: Tb.Key(), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, +g: Bool, -G: Nt.Wd -> Bool, o: Re.Ok(n, x),
  +hn: {num.ok(j, 1n+p, g) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>},
  hptr: @+k: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> {G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == False{} : Bool},
  hc: @+k: Tb.Key() -> {G(Nt.Wd.ctor{k}) == False{} : Bool},
  ho: @+k: Tb.Key() -> {G(Nt.Wd.odd{k}) == False{} : Bool},
  hg0: {G(Nt.Wd.nat{0n}) == g : Bool}, hg1: @+c: Nat -> {G(Nt.Wd.nat{1n+c}) == g : Bool},
  hg2: {G(Nt.Wd.word{0n, WNil{}}) == g : Bool}, hg3: @+c: Nat -> @+b0: Bool -> @+w: Word(c) -> {G(Nt.Wd.word{1n+c, WCon{b0, w}}) == g : Bool},
  hg4: @+w: Word(32n) -> {G(Nt.Wd.u32{w}) == g : Bool}) -> {G(x) == b : Bool}:
  count.by(x, j, 1n+p, y, b, n, g, G, o, hn, e,
    +k => +c => +d0 => +a0 => +u0 => o0 => e0 => K.trans3(Bool, G(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d0, a0, u0}), False{}, Nat.is_eq(1n+p, c), b, hptr(k, c, d0, a0, u0), celled.big(n, k, c, d0, a0, u0, o0, p, hp), out(Sd.Name.is_eq(k, j), 1n+p, c, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.ctor{k}), False{}, b, hc(k), out(Sd.Name.is_eq(k, j), 1n+p, 0n, b, e0)),
    +k => e0 => Equal.trans(Bool, G(Nt.Wd.odd{k}), False{}, b, ho(k), K.some.inj(Bool, False{}, b, e0)),
    hg0, hg1, hg2, hg3, hg4)

# Generic wrappers for packed-true (same) and packed-false (zero / some / many)
def same.zero(x: Nt.Wd, +j: Tb.Key(), -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +hn: {num.ok(j, 0n, True{}) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  by.zero(x, j, y, b, n, True{}, v => Bool.or(Ct.Packed(v), Ct.Plain(v)), o, hn, e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def same.some(x: Nt.Wd, +j: Tb.Key(), +p: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +hn: {num.ok(j, 1n+p, True{}) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n+p)) == b : Bool}:
  by.some(x, j, p, y, b, n, True{}, v => Bool.or(Ct.Packed(v), Ct.Counts(v, 1n+p)), o, hn, e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def diff.zero(x: Nt.Wd, +j: Tb.Key(), -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +hn: {num.ok(j, 0n, False{}) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  by.zero(x, j, y, b, n, False{}, v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Plain(v)), o, hn, e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def diff.some(x: Nt.Wd, +j: Tb.Key(), +p: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +hn: {num.ok(j, 1n+p, False{}) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  by.some(x, j, p, y, b, n, False{}, v => Bool.and(Bool.not(Ct.Packed(v)), Ct.Counts(v, 1n+p)), o, hn, e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def diff.many(x: Nt.Wd, +j: Tb.Key(), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +hn: {num.ok(j, 1n+p, False{}) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  by.many(x, j, p, hp, y, b, n, False{}, v => Bool.and(Bool.not(Ct.Packed(v)), False{}), o, hn, e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

# A label that is no name of a number
# -----------------------------------

def none.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.count{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Plain(x) == b : Bool}:
  by.zero(x, j, y, b, n, True{}, v => Ct.Plain(v), o, num.other(j, 0n, True{}, s), e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Counts(x, 1n+p) == b : Bool}:
  by.some(x, j, p, y, b, n, False{}, v => Ct.Counts(v, 1n+p), o, num.other(j, 1n+p, False{}, s), e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  by.many(x, j, p, hp, y, b, n, False{}, _ => False{}, o, num.other(j, 1n+p, False{}, s), e, _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, {==}, _ => {==}, {==}, _ => _ => _ => {==}, _ => {==})

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  same.zero(x, Nt.Name.zero(), y, b, n, o, {==}, e)

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  diff.zero(x, Nt.Name.zero(), y, b, n, o, not.eq.r(0n, 0n, d), e)

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  diff.some(x, Nt.Name.zero(), p, y, b, n, o, not.eq.r(0n, 1n+p, d), e)

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  diff.many(x, Nt.Name.zero(), p, hp, y, b, n, o, not.eq.r(0n, 1n+p, d), e)

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  same.some(x, Nt.Name.succ(), 0n, y, b, n, o, {==}, e)

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  diff.zero(x, Nt.Name.succ(), y, b, n, o, not.eq.r(1n, 0n, d), e)

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  diff.some(x, Nt.Name.succ(), p, y, b, n, o, not.eq.r(1n, 1n+p, d), e)

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  diff.many(x, Nt.Name.succ(), p, hp, y, b, n, o, not.eq.r(1n, 1n+p, d), e)

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Plain(x)) == b : Bool}:
  same.zero(x, Pg.Program.name.wnil(), y, b, n, o, {==}, e)

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  diff.zero(x, Pg.Program.name.wnil(), y, b, n, o, not.eq.r(0n, 0n, d), e)

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  diff.some(x, Pg.Program.name.wnil(), p, y, b, n, o, not.eq.r(0n, 1n+p, d), e)

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  diff.many(x, Pg.Program.name.wnil(), p, hp, y, b, n, o, not.eq.r(0n, 1n+p, d), e)

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 2n)) == b : Bool}:
  same.some(x, Pg.Program.name.wcon(), 1n, y, b, n, o, {==}, e)

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  diff.zero(x, Pg.Program.name.wcon(), y, b, n, o, not.eq.r(2n, 0n, d), e)

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  diff.some(x, Pg.Program.name.wcon(), p, y, b, n, o, not.eq.r(2n, 1n+p, d), e)

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  diff.many(x, Pg.Program.name.wcon(), p, hp, y, b, n, o, not.eq.r(2n, 1n+p, d), e)

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Packed(x), Ct.Counts(x, 1n)) == b : Bool}:
  same.some(x, Nt.Name.u32(), 0n, y, b, n, o, {==}, e)

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Plain(x)) == b : Bool}:
  diff.zero(x, Nt.Name.u32(), y, b, n, o, not.eq(1n, 0n, d), e)

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), Ct.Counts(x, 1n+p)) == b : Bool}:
  diff.some(x, Nt.Name.u32(), p, y, b, n, o, not.eq(1n, 1n+p, d), e)

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.count{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.not(Ct.Packed(x)), False{}) == b : Bool}:
  diff.many(x, Nt.Name.u32(), p, hp, y, b, n, o, not.eq(1n, 1n+p, d), e)
