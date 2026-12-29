# Link: tests that compare a whole word
# =====================================
#
# The word is rfl{}, nil{}, none{} or a label when both of its halves are those of it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/fixed.bend as Fx
import ./table.bend as Tb
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk
import ./kinds.bend as Kd

# Words of another kind
# ---------------------

def hi.ne(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j), hg: Tg.Seven(g), k: {U32.is_eq(Lk.Wd.kind(n, x), j) == False{} : Bool}) ->
  {U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)) == False{} : Bool}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, t)) : {U32.is_eq(_, Em.Hi(j, g)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Em.Hi(j, g)), Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), U32.is_eq(Lk.Wd.flags(x), g)), Tg.eq(Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, g, Lk.few(x, n, m, o), Lk.seven(x, n, o), hj, hg)) : {_ == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.kind(n, x), j), False{}, k) : {Bool.and(_, U32.is_eq(Lk.Wd.flags(x), g)) == False{} : Bool}
  {==}

def no(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j), hg: Tg.Seven(g), -c: Bool, k: {U32.is_eq(Lk.Wd.kind(n, x), j) == False{} : Bool}) ->
  {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), c) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), False{}, hi.ne(x, n, j, g, m, o, t, hj, hg, k)) : {Bool.and(_, c) == False{} : Bool}
  {==}

# the same when the flags are not g
def no.flags(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: {Lk.Wd.is_tagged(x) == True{} : Bool}, hj: Tg.Few(j), hg: Tg.Seven(g), -c: Bool, k: {U32.is_eq(Lk.Wd.flags(x), g) == False{} : Bool}) ->
  {Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), c) == False{} : Bool}:
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, t)) : {Bool.and(U32.is_eq(_, Em.Hi(j, g)), c) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Em.Hi(j, g)), Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), U32.is_eq(Lk.Wd.flags(x), g)), Tg.eq(Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, g, Lk.few(x, n, m, o), Lk.seven(x, n, o), hj, hg)) : {Bool.and(_, c) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.flags(x), g), False{}, k) : {Bool.and(Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), _), c) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), False{}), False{}, K.and.f(U32.is_eq(Lk.Wd.kind(n, x), j))) : {Bool.and(_, c) == False{} : Bool}
  {==}

# the high half of an address, and the low half of a slot, have a bit 0
def high.top(x: U32) -> {U32.is_eq(U32.shrn(x, 29n), 4294967295) == False{} : Bool}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def bit0(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def low.bit(x: U32) -> {bit0(U32.shln(x, 3n)) == False{} : Bool}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def low.top.of(b: Bool, +x: U32, e: {U32.is_eq(U32.shln(x, 3n), 4294967295) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %low.bit(x) : {True{} == _ : Bool}
      Equal.sym(Bool, bit0(U32.shln(x, 3n)), True{}, Equal.cong(U32, Bool, y => bit0(y), U32.shln(x, 3n), 4294967295, Q.eq.of(U32.shln(x, 3n), 4294967295, e)))

def low.top(+x: U32) -> {U32.is_eq(U32.shln(x, 3n), 4294967295) == False{} : Bool}:
  low.top.of(U32.is_eq(U32.shln(x, 3n), 4294967295), x, {==})

# Tests
# -----

def rfl(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 272), U32.is_eq(Re.Lw(n, w), 0)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw610}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw610}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw610}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw610}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw610}), 0), Re.lab.ne(n, k, 2, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw611}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw611}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw611}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw611}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw611}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw612}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw612}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw612}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw612}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw612}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw613}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw613}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw613}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw613}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw613}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw614}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw614}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw614}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw614}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw614}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw615}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw615}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw615}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw615}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw615}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw616}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw616}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw616}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw616}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw616}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw617}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw617}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw617}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw617}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw617}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ctor{k}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0)), False{}, b, no(Nt.Wd.ctor{k}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0), Re.lab.ne(n, k, 2, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.odd{k}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0)), False{}, b, no(Nt.Wd.odd{k}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0), Re.lab.ne(n, k, 2, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0)), False{}, b, no(Nt.Wd.lab{k}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.rfl{}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0)), b, e)
    case Nt.Wd.opq{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.opq{}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0)), False{}, b, no(Nt.Wd.opq{}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nil{}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0)), False{}, b, no(Nt.Wd.nil{}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 0)), False{}, b, no(Nt.Wd.nat{c}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 0)), False{}, b, no(Nt.Wd.word{c, x0}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 0), Kd.word.ne(c, 2, Kd.size(n, c, x0, o), {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0)), False{}, b, no(Nt.Wd.u32{x0}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fun{f}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0)), False{}, b, no(Nt.Wd.fun{f}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.exp{f}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0)), False{}, b, no(Nt.Wd.exp{f}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), 0)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 0)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 0)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 0)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 0)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 0)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 0)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 0)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw618}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, uw618}), 272), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw618}), 0)), False{}, b, no(Nt.Wd.arr{a, s, k, uw618}, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw618}), 0), Re.arr.ne(n, a, s, k, uw618, 2, o, {==})), K.some.inj(Bool, False{}, b, e))

def nil(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 512), U32.is_eq(Re.Lw(n, w), 0)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw619}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw619}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw619}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw619}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw619}), 0), Re.lab.ne(n, k, 4, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw620}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw620}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw620}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw620}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw620}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw621}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw621}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw621}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw621}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw621}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw622}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw622}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw622}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw622}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw622}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw623}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw623}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw623}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw623}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw623}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw624}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw624}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw624}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw624}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw624}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw625}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw625}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw625}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw625}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw625}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw626}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw626}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw626}), 0)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw626}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw626}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ctor{k}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0)), False{}, b, no(Nt.Wd.ctor{k}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 0), Re.lab.ne(n, k, 4, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.odd{k}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0)), False{}, b, no(Nt.Wd.odd{k}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 0), Re.lab.ne(n, k, 4, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0)), False{}, b, no(Nt.Wd.lab{k}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.rfl{}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0)), False{}, b, no(Nt.Wd.rfl{}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.opq{}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0)), False{}, b, no(Nt.Wd.opq{}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      K.some.inj(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nil{}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 0)), b, e)
    case Nt.Wd.nat{+c}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 0)), False{}, b, no(Nt.Wd.nat{c}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 0)), False{}, b, no(Nt.Wd.word{c, x0}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 0), Kd.word.ne(c, 4, Kd.size(n, c, x0, o), {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0)), False{}, b, no(Nt.Wd.u32{x0}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fun{f}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0)), False{}, b, no(Nt.Wd.fun{f}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.exp{f}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0)), False{}, b, no(Nt.Wd.exp{f}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 0), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), 0)) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 0)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 0)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 0)) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 0)) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 0)) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 0)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 0)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw627}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, uw627}), 512), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw627}), 0)), False{}, b, no(Nt.Wd.arr{a, s, k, uw627}, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw627}), 0), Re.arr.ne(n, a, s, k, uw627, 4, o, {==})), K.some.inj(Bool, False{}, b, e))

def lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +j: Tb.Key(), +uj: Nu.Used(n, j), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 656), U32.is_eq(Re.Lw(n, w), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw628}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw628}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw628}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw628}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw628}), Fx.Cut(Nu.Lab(n, j))), Re.lab.ne(n, k, 5, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw629}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw629}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw629}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw629}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw629}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw630}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw630}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw630}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw630}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw630}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw631}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw631}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw631}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw631}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw631}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw632}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw632}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw632}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw632}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw632}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw633}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw633}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw633}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw633}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw633}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw634}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw634}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw634}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw634}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw634}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw635}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw635}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw635}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw635}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw635}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ctor{k}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.ctor{k}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), Fx.Cut(Nu.Lab(n, j))), Re.lab.ne(n, k, 5, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.odd{k}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.odd{k}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), Fx.Cut(Nu.Lab(n, j))), Re.lab.ne(n, k, 5, m, u, {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), Fx.Cut(Nu.Lab(n, j)))), Sd.Name.is_eq(k, j), b, (%Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, j))) == Sd.Name.is_eq(k, j) : Bool};
        %Equal.sym(U32, Fx.Cut(Nu.Lab(n, j)), Nu.Lab(n, j), Tg.few.cut(Nu.Lab(n, j), Re.few(n, j, m))) : {U32.is_eq(Nu.Lab(n, k), _) == Sd.Name.is_eq(k, j) : Bool};
        Re.lab.eq(n, k, j, m, u, uj) : {U32.is_eq(Fx.Cut(Nu.Lab(n, k)), Fx.Cut(Nu.Lab(n, j))) == Sd.Name.is_eq(k, j) : Bool}), K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.rfl{}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.rfl{}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.opq{}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.opq{}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nil{}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.nil{}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.nat{c}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.word{c, x0}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), Fx.Cut(Nu.Lab(n, j))), Kd.word.ne(c, 5, Kd.size(n, c, x0, o), {==})), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.u32{x0}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fun{f}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.fun{f}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.exp{f}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.exp{f}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), Fx.Cut(Nu.Lab(n, j))), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw636}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, uw636}), 656), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw636}), Fx.Cut(Nu.Lab(n, j)))), False{}, b, no(Nt.Wd.arr{a, s, k, uw636}, n, 5, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, uw636}), Fx.Cut(Nu.Lab(n, j))), Re.arr.ne(n, a, s, k, uw636, 5, o, {==})), K.some.inj(Bool, False{}, b, e))

def none(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.none{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(Re.Lw(n, w), 4294967295)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw637}:
      (_, h) = o
      (u, _) = h
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw637}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw637}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw637}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, uw637}), 4294967295), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw638}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw638}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw638}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw638}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, d, a, uw638}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw639}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw639}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw639}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw639}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, uw639}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw640}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw640}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw640}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw640}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, d, a, uw640}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw641}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw641}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw641}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw641}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, uw641}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw642}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw642}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw642}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw642}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, uw642}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw643}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw643}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw643}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw643}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, uw643}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw644}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw644}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw644}), 4294967295)), False{}, b, no(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw644}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, uw644}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.ctor{k}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 4294967295)), False{}, b, no(Nt.Wd.ctor{k}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.ctor{k}), 4294967295), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.odd{k}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 4294967295)), False{}, b, no(Nt.Wd.odd{k}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.odd{k}), 4294967295), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.lab{+k}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.lab{k}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 4294967295)), False{}, b, no(Nt.Wd.lab{k}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.lab{k}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.rfl{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.rfl{}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 4294967295)), False{}, b, no(Nt.Wd.rfl{}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.rfl{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.opq{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.opq{}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 4294967295)), False{}, b, no(Nt.Wd.opq{}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.opq{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nil{}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nil{}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 4294967295)), False{}, b, no(Nt.Wd.nil{}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nil{}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.nat{+c}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 4294967295)), False{}, b, no(Nt.Wd.nat{c}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.word{+c, +x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.word{c, x0}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 4294967295)), False{}, b, no(Nt.Wd.word{c, x0}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.word{c, x0}), 4294967295), Q.lt.ne(Em.Kind.word(c), 33554431, Q.lt.trans(Em.Kind.word(c), 64, 33554431, Kd.word.most(c, Kd.size(n, c, x0, o)), {==}))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.u32{+x0}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.u32{x0}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 4294967295)), False{}, b, no(Nt.Wd.u32{x0}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.u32{x0}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.fun{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fun{f}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 4294967295)), False{}, b, no(Nt.Wd.fun{f}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.fun{f}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.exp{+f}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.exp{f}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 4294967295)), False{}, b, no(Nt.Wd.exp{f}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.exp{f}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.none{}:
      K.some.inj(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), 4294967295)), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 4294967295)), False{}, b, (%Equal.sym(Bool, U32.is_eq(U32.shrn(U32.from_nat(a), 29n), 4294967295), False{}, high.top(U32.from_nat(a))) : {Bool.and(_, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295)) == False{} : Bool}; {==} : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 4294967295)) == False{} : Bool}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.num{+c}:
      K.some.inj(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), 4294967295)), b, e)
    case Nt.Wd.slot{+a, +c}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 4294967295)), False{}, b, (%Equal.sym(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295), False{}, low.top(U32.from_nat(a))) : {Bool.and(U32.is_eq(U32.from_nat(c), 4294967295), _) == False{} : Bool}; K.and.f(U32.is_eq(U32.from_nat(c), 4294967295)) : {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 4294967295)) == False{} : Bool}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295)), False{}, b, no.flags(Nt.Wd.arr{a, s, k, False{}}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295)), False{}, b, no.flags(Nt.Wd.arr{a, s, k, True{}}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
