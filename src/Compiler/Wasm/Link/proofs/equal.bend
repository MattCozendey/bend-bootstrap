# Link: tests that compare a whole word
# =====================================
#
# The word is rfl{}, nil{}, none{} or a label when both of its halves are those of it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/u32.bend as U3
import ../../../Spirv/Link/proofs/terms.bend as Te

# Words of another kind
# ---------------------

def is_eq.of2(n: Nu.Nums, w: Nt.Wd) -> Bool:
  U32.is_eq(Re.Lw(n, w), 4294967295)

def is_eq.Cut(+n: Nu.Nums, w: Nt.Wd, j: Tb.Key()) -> Bool:
  U32.is_eq(Re.Lw(n, w), Fx.Cut(Nu.Lab(n, j)))

def and.Lw3(+n: Nu.Nums, +w: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, w), 512), U32.is_eq(Re.Lw(n, w), 0))

def and.Lw2(+n: Nu.Nums, +w: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, w), 272), U32.is_eq(Re.Lw(n, w), 0))

def and.Cut(+n: Nu.Nums, +w: Nt.Wd, j: Tb.Key()) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, w), 656), U32.is_eq(Re.Lw(n, w), Fx.Cut(Nu.Lab(n, j))))

def and.Lw(+n: Nu.Nums, +w: Nt.Wd) -> Bool:
  Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(Re.Lw(n, w), 4294967295))

def hi.ne(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: K.Yes(Lk.Wd.is_tagged(x)), hj: Tg.Few(j), hg: Tg.Seven(g), k: K.No(U32.is_eq(Lk.Wd.kind(n, x), j))) ->
  K.No(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g))):
  %Equal.sym(U32, Re.Hi(n, x), Lk.hi.kind(n, x), Lk.hi(x, n, t)) : K.No(U32.is_eq(_, Em.Hi(j, g)))
  %Equal.sym(Bool, U32.is_eq(Lk.hi.kind(n, x), Em.Hi(j, g)), Bool.and(U32.is_eq(Lk.Wd.kind(n, x), j), U32.is_eq(Lk.Wd.flags(x), g)), Tg.eq(Lk.Wd.kind(n, x), Lk.Wd.flags(x), j, g, Lk.few(x, n, m, o), Lk.seven(x, n, o), hj, hg)) : K.No(_)
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.kind(n, x), j), False{}, k) : K.No(Bool.and(_, U32.is_eq(Lk.Wd.flags(x), g)))
  {==}

def no(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: K.Yes(Lk.Wd.is_tagged(x)), hj: Tg.Few(j), hg: Tg.Seven(g), -c: Bool, k: K.No(U32.is_eq(Lk.Wd.kind(n, x), j))) ->
  K.No(Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), c)):
  %Equal.sym(Bool, U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), False{}, hi.ne(x, n, j, g, m, o, t, hj, hg, k)) : K.No(Bool.and(_, c))
  {==}

# the same when the flags are not g
def no.flags(+x: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +m: Nu.Made(n), +o: Re.Ok(n, x), t: K.Yes(Lk.Wd.is_tagged(x)), hj: Tg.Few(j), hg: Tg.Seven(g), -c: Bool, k: K.No(U32.is_eq(Lk.Wd.flags(x), g))) ->
  K.No(Bool.and(U32.is_eq(Re.Hi(n, x), Em.Hi(j, g)), c)):
  +t1 = Lk.Wd.kind(n, x)
  %Equal.sym(U32, Re.Hi(n, x), Lk.hi.kind(n, x), Lk.hi(x, n, t)) : K.No(Bool.and(U32.is_eq(_, Em.Hi(j, g)), c))
  %Equal.sym(Bool, U32.is_eq(Lk.hi.kind(n, x), Em.Hi(j, g)), Bool.and(U32.is_eq(t1, j), U32.is_eq(Lk.Wd.flags(x), g)), Tg.eq(t1, Lk.Wd.flags(x), j, g, Lk.few(x, n, m, o), Lk.seven(x, n, o), hj, hg)) : K.No(Bool.and(_, c))
  %Equal.sym(Bool, U32.is_eq(Lk.Wd.flags(x), g), False{}, k) : K.No(Bool.and(Bool.and(U32.is_eq(t1, j), _), c))
  %Equal.sym(Bool, Bool.and(U32.is_eq(t1, j), False{}), False{}, K.and.f(U32.is_eq(t1, j))) : K.No(Bool.and(_, c))
  {==}

# the high half of an address, and the low half of a slot, have a bit 0
def high.top(x: U32) -> K.No(U32.is_eq(U32.shrn(x, 29n), 4294967295)):
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def low.bit(x: U32) -> K.No(U3.Bit(U32.shln(x, 3n))):
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Tests
# -----

def rfl(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {and.Lw2(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw610}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 2, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw611}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw612}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw613}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw614}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw615}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw616}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw617}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 2, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 2, m, u, {==}))
    case Nt.Wd.lab{+k}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.rfl{}:
      K.some.inj(Bool, and.Lw2(n, w), b, e)
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.nil{}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.nat{+c}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Kd.word.ne(c, 2, Kd.size(n, c, x0, o), {==}))
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.none{}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {and.Lw2(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw618}:
      %K.inj.of2(b, e) : {and.Lw2(n, w) == _ : Bool}
      no(w, n, 2, 16, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.arr.ne(n, a, s, k, uw618, 2, o, {==}))

def nil(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {and.Lw3(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw619}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 4, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw620}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw621}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw622}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw623}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw624}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw625}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw626}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 4, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.lab.ne(n, k, 4, m, u, {==}))
    case Nt.Wd.lab{+k}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.rfl{}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.nil{}:
      K.some.inj(Bool, and.Lw3(n, w), b, e)
    case Nt.Wd.nat{+c}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Kd.word.ne(c, 4, Kd.size(n, c, x0, o), {==}))
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), {==})
    case Nt.Wd.none{}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {and.Lw3(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw627}:
      %K.inj.of2(b, e) : {and.Lw3(n, w) == _ : Bool}
      no(w, n, 4, 0, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, w), 0), Re.arr.ne(n, a, s, k, uw627, 4, o, {==}))

def lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +j: Tb.Key(), +uj: Nu.Used(n, j), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {and.Cut(n, w, j) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw628}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), Re.lab.ne(n, k, 5, m, u, {==}))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw629}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw630}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw631}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw632}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw633}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw634}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw635}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), Re.lab.ne(n, k, 5, m, u, {==}))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), Re.lab.ne(n, k, 5, m, u, {==}))
    case Nt.Wd.lab{+k}:
      (_, u) = o
      -t1 = Sd.Name.is_eq(k, j)
      %K.some.inj(Bool, t1, b, e) : {and.Cut(n, w, j) == _ : Bool}
      (%Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, j))) == t1 : Bool};
        %Equal.sym(U32, Fx.Cut(Nu.Lab(n, j)), Nu.Lab(n, j), Tg.few.cut(Nu.Lab(n, j), Re.few(n, j, m))) : {U32.is_eq(Nu.Lab(n, k), _) == t1 : Bool};
        Re.lab.eq(n, k, j, m, u, uj) : {U32.is_eq(Fx.Cut(Nu.Lab(n, k)), Fx.Cut(Nu.Lab(n, j))) == t1 : Bool})
    case Nt.Wd.rfl{}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.nil{}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.nat{+c}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), Kd.word.ne(c, 5, Kd.size(n, c, x0, o), {==}))
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), {==})
    case Nt.Wd.none{}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.num{+c}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.slot{+a, +c}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {and.Cut(n, w, j) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, +uw636}:
      %K.inj.of2(b, e) : {and.Cut(n, w, j) == _ : Bool}
      no(w, n, 5, 16, m, o, {==}, {==}, {==}, is_eq.Cut(n, w, j), Re.arr.ne(n, a, s, k, uw636, 5, o, {==}))

def none(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.none{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {and.Lw(n, w) == b : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +uw637}:
      (_, h) = o
      (u, _) = h
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, +d, +a, +uw638}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, +d, +a, +uw639}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, +d, +a, +uw640}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +uw641}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +uw642}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +uw643}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +uw644}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.ctor{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)))
    case Nt.Wd.odd{+k}:
      (_, u) = o
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)))
    case Nt.Wd.lab{+k}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.rfl{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.opq{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.nil{}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.nat{+c}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.word{+c, +x0}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), Q.lt.ne(Em.Kind.word(c), 33554431, Q.lt.trans(Em.Kind.word(c), 64, 33554431, Kd.word.most(c, Kd.size(n, c, x0, o)), {==})))
    case Nt.Wd.u32{+x0}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.fun{+f}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.exp{+f}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.none{}:
      K.some.inj(Bool, and.Lw(n, w), b, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      (%Equal.sym(Bool, U32.is_eq(Te.shrn.of2(a), 4294967295), False{}, high.top(U32.from_nat(a))) : K.No(Bool.and(_, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295))); {==} : K.No(and.Lw(n, w)))
    case Nt.Wd.num{+c}:
      K.some.inj(Bool, and.Lw(n, w), b, e)
    case Nt.Wd.slot{+a, +c}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      (%Equal.sym(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295), False{}, By.bool.of(U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295), b2 => K.No(b2), e2 => (%low.bit(U32.from_nat(a)) : {True{} == _ : Bool}; Equal.sym(Bool, U3.Bit(U32.shln(U32.from_nat(a), 3n)), True{}, (%Q.eq.of(U32.shln(U32.from_nat(a), 3n), 4294967295, e2) : {U3.Bit(U32.shln(U32.from_nat(a), 3n)) == U3.Bit(_) : Bool}; {==}))), e2 => {==})) : K.No(Bool.and(U32.is_eq(U32.from_nat(c), 4294967295), _)); K.and.f(U32.is_eq(U32.from_nat(c), 4294967295)) : K.No(and.Lw(n, w)))
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}:
      K.none.some(Bool, {and.Lw(n, w) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no.flags(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
    case Nt.Wd.arr{+a, +s, +k, True{}}:
      %K.inj.of2(b, e) : {and.Lw(n, w) == _ : Bool}
      no.flags(w, n, 33554431, 127, m, o, {==}, {==}, {==}, is_eq.of2(n, w), {==})
