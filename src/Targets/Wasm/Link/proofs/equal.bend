# Link: tests that compare a whole word
# =====================================
#
# The word is rfl{}, nil{}, none{} or a label when both of its halves are those of it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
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
import ../../../../Shared/proofs/nums.bend as Nms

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
def high.top(x: U32) -> {U32.is_eq(U32.shrn(x, Nms.n29()), 4294967295) == False{} : Bool}:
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
    case False{}: {==}
    case True{}:
      %low.bit(x) : {True{} == _ : Bool}
      Equal.sym(Bool, bit0(U32.shln(x, 3n)), True{}, Equal.cong(U32, Bool, y => bit0(y), U32.shln(x, 3n), 4294967295, Q.eq.of(U32.shln(x, 3n), 4294967295, e)))

def low.top(+x: U32) -> {U32.is_eq(U32.shln(x, 3n), 4294967295) == False{} : Bool}:
  low.top.of(U32.is_eq(U32.shln(x, 3n), 4294967295), x, {==})

# Tests
# -----

def Miss.if(hit: Bool) -> Maybe<&2, Bool>:
  match hit:
    case True{}: None{}
    case False{}: Some{False{}}

def Miss.val(j: U32, w: Nt.Wd) -> Maybe<&2, Bool>:
  match w:
    case Nt.Wd.none{}: None{}
    case Nt.Wd.hdr{_, _}: None{}
    case Nt.Wd.fwd{_}: None{}
    case Nt.Wd.adr{_}: None{}
    case Nt.Wd.num{_}: None{}
    case Nt.Wd.slot{_, _}: None{}
    case Nt.Wd.raw{_}: None{}
    case Nt.Wd.flat{_, _}: None{}
    case Nt.Wd.rfl{}: Miss.if(U32.is_eq(j, 2))
    case Nt.Wd.nil{}: Miss.if(U32.is_eq(j, 4))
    case Nt.Wd.lab{_}: Miss.if(U32.is_eq(j, 5))
    case _: Some{False{}}

def miss.end(+w: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +lo: U32, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool}, +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}, +hg: Tg.Seven(g),
  ht: {Lk.Wd.is_tagged(w) == True{} : Bool}, hlow: {U32.is_eq(Kd.Wd.low(w), j) == False{} : Bool}, e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {Bool.and(U32.is_eq(Re.Hi(n, w), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, w), lo)) == b : Bool}:
  Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, w), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, w), lo)), False{}, b,
    no(w, n, j, g, m, o, ht, Q.lt.trans(j, 18, 33554432, hj, {==}), hg, U32.is_eq(Re.Lw(n, w), lo),
      Equal.trans(Bool, U32.is_eq(Lk.Wd.kind(n, w), j), U32.is_eq(Kd.Wd.low(w), j), False{}, Kd.kind.eq.low.k(w, n, j, m, o, hj, h0, h15), hlow)),
    K.some.inj(Bool, False{}, b, e))

def miss.check(hit: Bool, +w: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +lo: U32, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w),
  +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool}, +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}, +hg: Tg.Seven(g),
  ht: {Lk.Wd.is_tagged(w) == True{} : Bool},
  e: {Miss.if(hit) == Some{b} : Maybe<&2, Bool>},
  hlow: {hit == False{} : Bool} -> {U32.is_eq(Kd.Wd.low(w), j) == False{} : Bool}) ->
  {Bool.and(U32.is_eq(Re.Hi(n, w), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, w), lo)) == b : Bool}:
  match hit e hlow:
    case True{} e0 _: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, w), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, w), lo)) == b : Bool}, b, e0)
    case False{} e0 hl: miss.end(w, n, j, g, lo, b, m, o, hj, h0, h15, hg, ht, hl({==}), e0)

def miss.ptr(c: Nt.Cell, -d: Bool, -a: Nat, -u: Bool, +j: U32, h6: {U32.is_lt(j, 6) == True{} : Bool}, h0: {U32.is_eq(0, j) == False{} : Bool}) ->
  {U32.is_eq(Kd.Wd.low(Nt.Wd.ptr{c, d, a, u}), j) == False{} : Bool}:
  match c:
    case Nt.Cell.ctor{_, _}: h0
    case Nt.Cell.pair{Bk.Quan.Q0{}}: Q.eq.sym(j, 6, False{}, Q.lt.ne(j, 6, h6))
    case Nt.Cell.pair{Bk.Quan.Q1{}}: Q.eq.sym(j, 7, False{}, Q.lt.ne(j, 7, Q.lt.trans(j, 6, 7, h6, {==})))
    case Nt.Cell.pair{Bk.Quan.Q2{}}: Q.eq.sym(j, 8, False{}, Q.lt.ne(j, 8, Q.lt.trans(j, 6, 8, h6, {==})))
    case Nt.Cell.con{}: Q.eq.sym(j, 9, False{}, Q.lt.ne(j, 9, Q.lt.trans(j, 6, 9, h6, {==})))
    case Nt.Cell.fun{}: Q.eq.sym(j, 10, False{}, Q.lt.ne(j, 10, Q.lt.trans(j, 6, 10, h6, {==})))
    case Nt.Cell.exp{}: Q.eq.sym(j, 11, False{}, Q.lt.ne(j, 11, Q.lt.trans(j, 6, 11, h6, {==})))
    case Nt.Cell.frame{}: Q.eq.sym(j, 12, False{}, Q.lt.ne(j, 12, Q.lt.trans(j, 6, 12, h6, {==})))

def miss.ok(w: Nt.Wd, +n: Nu.Nums, +j: U32, +g: U32, +lo: U32, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w),
  +h6: {U32.is_lt(j, 6) == True{} : Bool}, +hj: {U32.is_lt(j, 18) == True{} : Bool}, +h0: {U32.is_eq(0, j) == False{} : Bool},
  +h3: {U32.is_eq(3, j) == False{} : Bool}, +h15: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}, +hg: Tg.Seven(g),
  e: {Miss.val(j, w) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, w), lo)) == b : Bool}:
  match w o e:
    case Nt.Wd.ptr{+c, +d, +a, +u} +o0 e0: miss.end(Nt.Wd.ptr{c, d, a, u}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, miss.ptr(c, d, a, u, j, h6, h0), e0)
    case Nt.Wd.ctor{+k} +o0 e0: miss.end(Nt.Wd.ctor{k}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, h0, e0)
    case Nt.Wd.odd{+k} +o0 e0: miss.end(Nt.Wd.odd{k}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, h0, e0)
    case Nt.Wd.lab{+k} +o0 e0: miss.check(U32.is_eq(j, 5), Nt.Wd.lab{k}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, e0, hf => Q.eq.sym(j, 5, False{}, hf))
    case Nt.Wd.rfl{} +o0 e0: miss.check(U32.is_eq(j, 2), Nt.Wd.rfl{}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, e0, hf => Q.eq.sym(j, 2, False{}, hf))
    case Nt.Wd.opq{} +o0 e0: miss.end(Nt.Wd.opq{}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, h3, e0)
    case Nt.Wd.nil{} +o0 e0: miss.check(U32.is_eq(j, 4), Nt.Wd.nil{}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, e0, hf => Q.eq.sym(j, 4, False{}, hf))
    case Nt.Wd.nat{+c} +o0 e0: miss.end(Nt.Wd.nat{c}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, Q.eq.sym(j, 16, False{}, Q.lt.ne(j, 16, Q.lt.trans(j, 6, 16, h6, {==}))), e0)
    case Nt.Wd.word{+c, +x0} +o0 e0: miss.end(Nt.Wd.word{c, x0}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, h0, e0)
    case Nt.Wd.u32{+x0} +o0 e0: miss.end(Nt.Wd.u32{x0}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, Q.eq.sym(j, 17, False{}, Q.lt.ne(j, 17, Q.lt.trans(j, 6, 17, h6, {==}))), e0)
    case Nt.Wd.fun{+f} +o0 e0: miss.end(Nt.Wd.fun{f}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, Q.eq.sym(j, 10, False{}, Q.lt.ne(j, 10, Q.lt.trans(j, 6, 10, h6, {==}))), e0)
    case Nt.Wd.exp{+f} +o0 e0: miss.end(Nt.Wd.exp{f}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, Q.eq.sym(j, 11, False{}, Q.lt.ne(j, 11, Q.lt.trans(j, 6, 11, h6, {==}))), e0)
    case Nt.Wd.arr{+a, +s, +k, +u} +o0 e0: miss.end(Nt.Wd.arr{a, s, k, u}, n, j, g, lo, b, m, o0, hj, h0, h15, hg, {==}, h0, e0)
    case Nt.Wd.none{} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.none{}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.none{}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.hdr{+c, +f} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.fwd{+a} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.adr{+a} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.num{+c} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.num{c}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.num{c}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.slot{+a, +c} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.raw{+bs} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), lo)) == b : Bool}, b, e0)
    case Nt.Wd.flat{+ws, +pg} _ e0: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), Em.Hi(j, g)), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), lo)) == b : Bool}, b, e0)

def rfl(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 272), U32.is_eq(Re.Lw(n, w), 0)) == b : Bool}:
  Nv.wd.at.f(4n, Maybe<&2, Bool>, w, u => Nt.Test.run(Nt.Test.rfl{}, u, y), u => Miss.val(2, u),
    u => r => Re.Ok(n, u) -> {r == Some{b} : Maybe<&2, Bool>} -> {Bool.and(U32.is_eq(Re.Hi(n, u), 272), U32.is_eq(Re.Lw(n, u), 0)) == b : Bool},
    +u => +ou => eu => miss.ok(u, n, 2, 16, 0, b, m, ou, {==}, {==}, {==}, {==}, {==}, {==}, eu), {==},
    _ => eu => K.some.inj(Bool, True{}, b, eu))(o, e)

def nil(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 512), U32.is_eq(Re.Lw(n, w), 0)) == b : Bool}:
  Nv.wd.at.f(6n, Maybe<&2, Bool>, w, u => Nt.Test.run(Nt.Test.nil{}, u, y), u => Miss.val(4, u),
    u => r => Re.Ok(n, u) -> {r == Some{b} : Maybe<&2, Bool>} -> {Bool.and(U32.is_eq(Re.Hi(n, u), 512), U32.is_eq(Re.Lw(n, u), 0)) == b : Bool},
    +u => +ou => eu => miss.ok(u, n, 4, 0, 0, b, m, ou, {==}, {==}, {==}, {==}, {==}, {==}, eu), {==},
    _ => eu => K.some.inj(Bool, True{}, b, eu))(o, e)

def lab.used(-n: Nu.Nums, -k: Tb.Key(), ok: Re.Ok(n, Nt.Wd.lab{k})) -> Nu.Used(n, k):
  (_, u) = ok
  u

def lab(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +j: Tb.Key(), +uj: Nu.Used(n, j), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 656), U32.is_eq(Re.Lw(n, w), Fx.Cut(Nu.Lab(n, j)))) == b : Bool}:
  Nv.wd.at.f(3n, Maybe<&2, Bool>, w, u => Nt.Test.run(Nt.Test.lab{j}, u, y), u => Miss.val(5, u),
    u => r => Re.Ok(n, u) -> {r == Some{b} : Maybe<&2, Bool>} -> {Bool.and(U32.is_eq(Re.Hi(n, u), 656), U32.is_eq(Re.Lw(n, u), Fx.Cut(Nu.Lab(n, j)))) == b : Bool},
    +u => +ou => eu => miss.ok(u, n, 5, 16, Fx.Cut(Nu.Lab(n, j)), b, m, ou, {==}, {==}, {==}, {==}, {==}, {==}, eu), {==},
    +k => ou => eu => Equal.trans(Bool, U32.is_eq(Fx.Cut(Nu.Lab(n, k)), Fx.Cut(Nu.Lab(n, j))), Sd.Name.is_eq(k, j), b,
      (%Equal.sym(U32, Fx.Cut(Nu.Lab(n, k)), Nu.Lab(n, k), Tg.few.cut(Nu.Lab(n, k), Re.few(n, k, m))) : {U32.is_eq(_, Fx.Cut(Nu.Lab(n, j))) == Sd.Name.is_eq(k, j) : Bool};
       %Equal.sym(U32, Fx.Cut(Nu.Lab(n, j)), Nu.Lab(n, j), Tg.few.cut(Nu.Lab(n, j), Re.few(n, j, m))) : {U32.is_eq(Nu.Lab(n, k), _) == Sd.Name.is_eq(k, j) : Bool};
       Re.lab.eq(n, k, j, m, lab.used(n, k, ou), uj)),
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, eu)))(o, e)

def none.no(+w: Nt.Wd, +n: Nu.Nums, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), ht: {Lk.Wd.is_tagged(w) == True{} : Bool}, hk: {U32.is_eq(Lk.Wd.kind(n, w), 33554431) == False{} : Bool}, e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(Re.Lw(n, w), 4294967295)) == b : Bool}:
  Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(Re.Lw(n, w), 4294967295)), False{}, b,
    no(w, n, 33554431, 127, m, o, ht, {==}, {==}, U32.is_eq(Re.Lw(n, w), 4294967295), hk), K.some.inj(Bool, False{}, b, e))

def none.ptr(c: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Nu.Nums, +m: Nu.Made(n)) -> {U32.is_eq(Lk.Wd.kind(n, Nt.Wd.ptr{c, d, a, u}), 33554431) == False{} : Bool}:
  match c:
    case Nt.Cell.ctor{+k, _}: Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m))
    case Nt.Cell.pair{Bk.Quan.Q0{}}: {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def none(w: Nt.Wd, +n: Nu.Nums, -y: Nt.Wd, -b: Bool, +m: Nu.Made(n), +o: Re.Ok(n, w), e: {Nt.Test.run(Nt.Test.none{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(Re.Lw(n, w), 4294967295)) == b : Bool}:
  match w:
    case Nt.Wd.ptr{+c, +d, +a, +u}: none.no(Nt.Wd.ptr{c, d, a, u}, n, b, m, o, {==}, none.ptr(c, d, a, u, n, m), e)
    case Nt.Wd.ctor{+k}: none.no(Nt.Wd.ctor{k}, n, b, m, o, {==}, Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)), e)
    case Nt.Wd.odd{+k}: none.no(Nt.Wd.odd{k}, n, b, m, o, {==}, Q.lt.ne(Nu.Lab(n, k), 33554431, Nu.label(n, k, m)), e)
    case Nt.Wd.lab{+k}: none.no(Nt.Wd.lab{k}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.rfl{}: none.no(Nt.Wd.rfl{}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.opq{}: none.no(Nt.Wd.opq{}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.nil{}: none.no(Nt.Wd.nil{}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.nat{+c}: none.no(Nt.Wd.nat{c}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.word{+c, +x0}: none.no(Nt.Wd.word{c, x0}, n, b, m, o, {==}, Q.lt.ne(Em.Kind.word(c), 33554431, Q.lt.trans(Em.Kind.word(c), 64, 33554431, Kd.word.most(c, Kd.size(n, c, x0, o)), {==})), e)
    case Nt.Wd.u32{+x0}: none.no(Nt.Wd.u32{x0}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.fun{+f}: none.no(Nt.Wd.fun{f}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.exp{+f}: none.no(Nt.Wd.exp{f}, n, b, m, o, {==}, {==}, e)
    case Nt.Wd.none{}: K.some.inj(Bool, True{}, b, e)
    case Nt.Wd.hdr{+c, +f}: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.hdr{c, f}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.hdr{c, f}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.fwd{+a}: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.fwd{a}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.fwd{a}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.adr{+a}: Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.adr{a}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.adr{a}), 4294967295)), False{}, b, (%Equal.sym(Bool, U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), 4294967295), False{}, high.top(U32.from_nat(a))) : {Bool.and(_, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295)) == False{} : Bool}; {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.num{+c}: K.some.inj(Bool, False{}, b, e)
    case Nt.Wd.slot{+a, +c}: Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.slot{a, c}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.slot{a, c}), 4294967295)), False{}, b, (%Equal.sym(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), 4294967295), False{}, low.top(U32.from_nat(a))) : {Bool.and(U32.is_eq(U32.from_nat(c), 4294967295), _) == False{} : Bool}; K.and.f(U32.is_eq(U32.from_nat(c), 4294967295))), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.raw{+bs}: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.raw{bs}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.raw{bs}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.flat{+ws, +pg}: K.none.some(Bool, {Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.flat{ws, pg}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.flat{ws, pg}), 4294967295)) == b : Bool}, b, e)
    case Nt.Wd.arr{+a, +s, +k, False{}}: Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295)), False{}, b, no.flags(Nt.Wd.arr{a, s, k, False{}}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, False{}}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
    case Nt.Wd.arr{+a, +s, +k, True{}}: Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295), U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295)), False{}, b, no.flags(Nt.Wd.arr{a, s, k, True{}}, n, 33554431, 127, m, o, {==}, {==}, {==}, U32.is_eq(Re.Lw(n, Nt.Wd.arr{a, s, k, True{}}), 4294967295), {==}), K.some.inj(Bool, False{}, b, e))
