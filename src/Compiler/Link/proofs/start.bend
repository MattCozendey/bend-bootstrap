# Link: the start of a module
# ===========================
#
# limit: the most pages that the memory gets are those of the law (Ls.Source.run). allows: the
# engine lets the memory start when Native's program may start. glob: at the start the globals
# are the registers of the program, and its memory is empty.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/eight.bend as Ei
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/grow.bend as Gw
import ../../shared/wasm/inst.bend as In
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./does.bend as Do
import ./turn_seen.bend as Ts

# The most pages
# --------------

def min.l(x: Nat, y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {x == Nat.min(x, y) : Nat}:
  match x y:
    case 0n _:
      {==}
    case 1n++a 0n:
      K.ff({1n+a == Nat.min(1n+a, 0n) : Nat}, h)
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, z => 1n+z, a, Nat.min(a, b), min.l(a, b, h))

def min.r(x: Nat, y: Nat, h: {Nat.is_le(x, y) == False{} : Bool}) -> {y == Nat.min(x, y) : Nat}:
  match x y:
    case 0n +b:
      K.ft({b == Nat.min(0n, b) : Nat}, Equal.trans(Bool, True{}, Nat.is_le(0n, b), False{}, Equal.sym(Bool, Nat.is_le(0n, b), True{}, K.le.of_zero(b)), h))
    case 1n+_ 0n:
      {==}
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, z => 1n+z, b, Nat.min(a, b), min.r(a, b, h))

def cmp.number(+lim: Word(64n), u: U32) -> {Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))) == Nat.is_le(N.to(64n, lim), U32.to_nat(u)) : Bool}:
  match u:
    case U32{+w}:
      %N.to.pad(32n, 32n, w) : {Cmp.is_le(Word.cmp(64n, lim, Sd.Word.pad(32n, 32n, w))) == Nat.is_le(N.to(64n, lim), _) : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(64n, lim, Sd.Word.pad(32n, 32n, w)), Nat.cmp(N.to(64n, lim), N.to(64n, Sd.Word.pad(32n, 32n, w))), Q.cmp.to(64n, lim, Sd.Word.pad(32n, 32n, w)))

def limit.if(c: Bool, +lim: Word(64n), +u: U32, +e: {Nat.is_le(N.to(64n, lim), U32.to_nat(u)) == c : Bool}) -> {U32.to_nat(Bool.pick(U32, c, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}:
  match c:
    case True{}:
      Equal.trans(Nat, U32.to_nat(Ex.Wasm.u32(lim)), N.to(64n, lim), Nat.min(N.to(64n, lim), U32.to_nat(u)), Gw.small(lim, u, e), min.l(N.to(64n, lim), U32.to_nat(u), e))
    case False{}:
      min.r(N.to(64n, lim), U32.to_nat(u), e)

def limit.of(+lim: Word(64n), +u: U32) -> {U32.to_nat(Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))), Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}:
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))), Nat.is_le(N.to(64n, lim), U32.to_nat(u)), cmp.number(lim, u)) : {U32.to_nat(Bool.pick(U32, _, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}
  limit.if(Nat.is_le(N.to(64n, lim), U32.to_nat(u)), lim, u, {==})

def most() -> {U32.to_nat(65536) == 65536n : Nat}:
  {==}

def limit(+lim: Word(64n)) -> {Nat.min(Word.to_nat(64n, lim), 65536n) == Gw.Limit(lim) : Nat}:
  %most() : {Nat.min(Word.to_nat(64n, lim), _) == Gw.Limit(lim) : Nat}
  Equal.sym(Nat, Gw.Limit(lim), Nat.min(N.to(64n, lim), U32.to_nat(65536)), limit.of(lim, 65536))

# The memory at the start
# -----------------------

def le.min(p: Nat, x: Nat, y: Nat, h: {Nat.is_le(p, y) == True{} : Bool}) -> {Nat.is_le(p, x) == Nat.is_le(p, Nat.min(x, y)) : Bool}:
  match p x y:
    case 0n 0n _:
      {==}
    case 0n 1n+_ 0n:
      {==}
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n++a 1n++b 0n:
      K.ff({Nat.is_le(1n+a, 1n+b) == Nat.is_le(1n+a, 0n) : Bool}, h)
    case 1n+a 1n+b 1n+c:
      le.min(a, b, c, h)

def page.number(+u: U32) -> {N.to(64n, H.W64(0, u)) == U32.to_nat(u) : Nat}:
  +n = U32.to_nat(u)
  +f = A.fits.u32(u)
  %V.back(u) : {N.to(64n, H.W64(0, _)) == n : Nat}
  %Equal.sym(Word(64n), H.W64(0, U.U(n)), N.from(64n, n), Q.wide(n, f)) : {N.to(64n, _) == n : Nat}
  N.fits.eq(64n, n, N.fits.more(32n, 32n, n, f))

def allows.of(+u: U32, +p: Nat, +lim: Word(64n), +e: {U32.to_nat(u) == p : Nat}, +h: {Nat.is_le(p, 65536n) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(64n, H.W64(0, u), lim)) == Nat.is_le(p, Nat.min(Word.to_nat(64n, lim), 65536n)) : Bool}:
  Equal.trans(Bool, Cmp.is_le(Word.cmp(64n, H.W64(0, u), lim)), Nat.is_le(p, N.to(64n, lim)), Nat.is_le(p, Nat.min(Word.to_nat(64n, lim), 65536n)),
    (%e : {Cmp.is_le(Word.cmp(64n, H.W64(0, u), lim)) == Nat.is_le(_, N.to(64n, lim)) : Bool};
     %page.number(u) : {Cmp.is_le(Word.cmp(64n, H.W64(0, u), lim)) == Nat.is_le(_, N.to(64n, lim)) : Bool};
     Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(64n, H.W64(0, u), lim), Nat.cmp(N.to(64n, H.W64(0, u)), N.to(64n, lim)), Q.cmp.to(64n, H.W64(0, u), lim))
     : {Cmp.is_le(Word.cmp(64n, H.W64(0, u), lim)) == Nat.is_le(p, N.to(64n, lim)) : Bool}),
    le.min(p, N.to(64n, lim), 65536n, h))

# the engine gives the pages that the memory starts with when the most pages are as many
def allows(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, +lim: Word(64n)) -> {In.Allows(lim, Mp.Mod(w, gs, a, r, ns)) == Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, lim), 65536n)) : Bool}:
  allows.of(U32.from_nat(Rt.Start.pages()), Rt.Start.pages(), lim, {==}, {==})

# The registers
# -------------

# a register that starts at the word x
def reg(+n: Nu.Nums, +x: Nat, +a: U32, e: {U.U(x) == a : U32}, +f: {N.fits(29n, x) == True{} : Bool}) -> Sa.Val(n, Nt.Wd.adr{x}, S.V(H.W64(0, U32.shln(a, 3n)))):
  +g = {A.fits.times2(3n, 29n, x, f) : {N.fits(32n, Q.times2(3n, x)) == True{} : Bool}}
  %e : Sa.Val(n, Nt.Wd.adr{x}, S.V(H.W64(0, U32.shln(_, 3n))))
  (0, (U32.shln(U.U(x), 3n), ({==}, (%Equal.sym(U32, U32.shln(U.U(x), 3n), U.U(Q.times2(3n, x)), K.p2.snd({U32.shrn(U.U(x), 29n) == 0 : U32}, {U32.shln(U.U(x), 3n) == U.U(Q.times2(3n, x)) : U32}, Ei.small(x, g))) : Re.Is(n, Nt.Wd.adr{x}, 0, _);
    Ts.is.adr(n, x, g) : Re.Is(n, Nt.Wd.adr{x}, 0, U32.shln(U.U(x), 3n))))))

# 20 bits hold x
def Few(x: U32) -> Bool:
  match x:
    case U32{w}:
      W.is_zero(12n, Sd.Word.high(20n, 12n, w))

def few(x: U32, h: {Few(x) == True{} : Bool}) -> {N.fits(20n, U32.to_nat(x)) == True{} : Bool}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(20n, 12n, w)
      +e = {(%W.cat.eta(20n, 12n, w) : {Sd.Word.pad(20n, 12n, l) == _ : Word(32n)};
        %Equal.sym(Word(12n), Sd.Word.high(20n, 12n, w), Word.zero(12n), W.zero.eq(12n, Sd.Word.high(20n, 12n, w), h)) : {Sd.Word.pad(20n, 12n, l) == W.cat(20n, 12n, l, _) : Word(32n)};
        W.pad.cat(20n, 12n, l)
        : {Sd.Word.pad(20n, 12n, l) == w : Word(32n)}) : {Sd.Word.pad(20n, 12n, l) == w : Word(32n)}}
      %e : {N.fits(20n, N.to(32n, _)) == True{} : Bool}
      %Equal.sym(Nat, N.to(32n, Sd.Word.pad(20n, 12n, l)), N.to(20n, l), N.to.pad(20n, 12n, l)) : {N.fits(20n, _) == True{} : Bool}
      A.fits.to(20n, l)

# the numbers of a layout are few enough for addresses of 32 bits
def Fits(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{start, +nursery, spare, slack, pages, _, _}:
      K.P2(K.P2({Few(start) == True{} : Bool}, {Few(nursery) == True{} : Bool}), K.P2({Few(slack) == True{} : Bool},
        K.P2({Nat.is_le(U32.to_nat(spare), U32.to_nat(nursery)) == True{} : Bool}, {N.fits(16n, U32.to_nat(pages)) == True{} : Bool})))
