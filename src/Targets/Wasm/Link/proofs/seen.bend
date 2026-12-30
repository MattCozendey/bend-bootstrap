# Link: a test sees a word that has a kind
# ========================================
#
# Native gives no result for a test of a word that it may not see. So when it gives one,
# the word is whole (Re.Whole), and for most tests it has a kind.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./tag.bend as Tg
import ./rel.bend as Re
import ./look.bend as Lk

# the tests of values, or of the first word of a cell, or of none{}
def Test.is_kind(o: Nt.Test) -> Bool:
  Bool.not(Nt.Test.is_ok(o, Nt.Sort.other{}))

def raw.no(o: Nt.Test) -> {Nt.Test.is_ok(o, Nt.Sort.raw{}) == False{} : Bool}:
  Nv.test.eq(Bool, o, t => Nt.Test.is_ok(t, Nt.Sort.raw{}), _ => False{}, {==})

def other.no(o: Nt.Test, h: {Test.is_kind(o) == True{} : Bool}) -> {Nt.Test.is_ok(o, Nt.Sort.other{}) == False{} : Bool}:
  K.not.t(Nt.Test.is_ok(o, Nt.Sort.other{}), h)

def not_ok(-G: Type, b: Bool, -r: Maybe<&2, Bool>, -c: Bool, h: {b == False{} : Bool}, e: {Nt.Test.run.if(b, r) == Some{c} : Maybe<&2, Bool>}) -> G:
  match b:
    case True{}:
      K.ft(G, h)
    case False{}:
      K.none.some(Bool, G, c, e)

# a word that is tested is no bytes of the host
def whole(x: Nt.Wd, +o: Nt.Test, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +b: Bool, r: Re.Is(n, x, hx, lx), e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> Re.Whole(n, x, hx, lx):
  Nv.wd.at.f2(18n, 20n, Type, x, u => Re.Is(n, u, hx, lx), u => Re.Whole(n, u, hx, lx),
    u => T => T -> {Nt.Test.run(o, u, y) == Some{b} : Maybe<&2, Bool>} -> Re.Whole(n, u, hx, lx),
    _ => r0 => _ => r0, {==},
    +ws => +pg => _ => e0 => not_ok(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.flat{ws, pg}, y), b, raw.no(o), e0),
    +bs => _ => e0 => not_ok(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), Nt.Test.is_ok(o, Nt.Sort.raw{}), Nt.Test.calc(o, Nt.Wd.raw{bs}, y), b, raw.no(o), e0))(r, e)

def sort.tagged(s: Nt.Sort, +o: Nt.Test, -v: Maybe<&2, Bool>, -b: Bool, h: {Test.is_kind(o) == True{} : Bool}, e: {Nt.Test.run.if(Nt.Test.is_ok(o, s), v) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Sort.is_tagged(s) == True{} : Bool}:
  match s:
    case Nt.Sort.other{}: not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.other{}), v, b, other.no(o, h), e)
    case Nt.Sort.raw{}: not_ok({False{} == True{} : Bool}, Nt.Test.is_ok(o, Nt.Sort.raw{}), v, b, raw.no(o), e)
    case Nt.Sort.none{}: {==}
    case Nt.Sort.head{}: {==}
    case Nt.Sort.value{}: {==}

def tagged(x: Nt.Wd, +o: Nt.Test, +y: Nt.Wd, +b: Bool, +h: {Test.is_kind(o) == True{} : Bool}, e: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Lk.Wd.is_tagged(x) == True{} : Bool}:
  sort.tagged(Nt.Wd.sort(x), o, Nt.Test.calc(o, x, y), b, h, e)

# Its halves
# ----------

def Whole.ok(-n: Nu.Nums, -x: Nt.Wd, -hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx)) -> Re.Ok(n, x):
  (a, _) = w
  a

def kind(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, -lx: U32, +m: Nu.Made(n), w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}) -> {U32.shrn(hx, 7n) == Lk.Wd.kind(n, x) : U32}:
  (+k, r) = w
  (eh, _) = r
  %Equal.sym(U32, hx, Re.Hi(n, x), eh) : {U32.shrn(_, 7n) == Lk.Wd.kind(n, x) : U32}
  %Equal.sym(U32, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), Lk.hi(x, n, t)) : {U32.shrn(_, 7n) == Lk.Wd.kind(n, x) : U32}
  Tg.kind(Lk.Wd.kind(n, x), Lk.Wd.flags(x), Lk.few(x, n, m, k), Lk.seven(x, n, k))

def high(+n: Nu.Nums, +x: Nt.Wd, +hx: U32, -lx: U32, w: Re.Whole(n, x, hx, lx), +t: {Lk.Wd.is_tagged(x) == True{} : Bool}) -> {hx == Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)) : U32}:
  (_, r) = w
  (eh, _) = r
  Equal.trans(U32, hx, Re.Hi(n, x), Em.Hi(Lk.Wd.kind(n, x), Lk.Wd.flags(x)), eh, Lk.hi(x, n, t))
