# Link: the start of a module
# ===========================
#
# limit: the most pages that the memory gets are those of the law (Ls.Source.run). allows: the
# engine lets the memory start when Native's program may start. glob: at the start the globals
# are the registers of the program, and its memory is empty.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/inst.bend as In
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./does.bend as Do
import ./turn_seen.bend as Ts
import ./turn.bend as Tu
import ../../shared/proofs/mem.bend as Me
import ../../shared/proofs/memw.bend as Mw
import ../../../../Compiler/Select/proofs/start.bend as Ss
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Shared/proofs/nums.bend as Nms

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

def cmp.number(+lim: Word(Nms.n64()), u: U32) -> {Cmp.is_le(Word.cmp(Nms.n64(), lim, Ex.Wasm.w64(u))) == Nat.is_le(N.to(Nms.n64(), lim), U32.to_nat(u)) : Bool}:
  match u:
    case U32{+w}:
      %N.to.pad(Nms.n32(), Nms.n32(), w) : {Cmp.is_le(Word.cmp(Nms.n64(), lim, Sd.Word.pad(Nms.n32(), Nms.n32(), w))) == Nat.is_le(N.to(Nms.n64(), lim), _) : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(Nms.n64(), lim, Sd.Word.pad(Nms.n32(), Nms.n32(), w)), Nat.cmp(N.to(Nms.n64(), lim), N.to(Nms.n64(), Sd.Word.pad(Nms.n32(), Nms.n32(), w))), Q.cmp.to(Nms.n64(), lim, Sd.Word.pad(Nms.n32(), Nms.n32(), w)))

def limit.if(c: Bool, +lim: Word(Nms.n64()), +u: U32, +e: {Nat.is_le(N.to(Nms.n64(), lim), U32.to_nat(u)) == c : Bool}) -> {U32.to_nat(Bool.pick(U32, c, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(Nms.n64(), lim), U32.to_nat(u)) : Nat}:
  match c:
    case True{}:
      Equal.trans(Nat, U32.to_nat(Ex.Wasm.u32(lim)), N.to(Nms.n64(), lim), Nat.min(N.to(Nms.n64(), lim), U32.to_nat(u)), Gw.small(lim, u, e), min.l(N.to(Nms.n64(), lim), U32.to_nat(u), e))
    case False{}:
      min.r(N.to(Nms.n64(), lim), U32.to_nat(u), e)

def limit.of(+lim: Word(Nms.n64()), +u: U32) -> {U32.to_nat(Bool.pick(U32, Cmp.is_le(Word.cmp(Nms.n64(), lim, Ex.Wasm.w64(u))), Ex.Wasm.u32(lim), u)) == Nat.min(N.to(Nms.n64(), lim), U32.to_nat(u)) : Nat}:
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(Nms.n64(), lim, Ex.Wasm.w64(u))), Nat.is_le(N.to(Nms.n64(), lim), U32.to_nat(u)), cmp.number(lim, u)) : {U32.to_nat(Bool.pick(U32, _, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(Nms.n64(), lim), U32.to_nat(u)) : Nat}
  limit.if(Nat.is_le(N.to(Nms.n64(), lim), U32.to_nat(u)), lim, u, {==})

def limit(+lim: Word(Nms.n64())) -> {Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536()) == Gw.Limit(lim) : Nat}:
  +l = Bool.pick(U32, Cmp.is_le(Word.cmp(Nms.n64(), lim, Ex.Wasm.w64(65536))), Ex.Wasm.u32(lim), 65536)
  +n = N.to(Nms.n64(), lim)
  %K.most.number() : {Nat.min(Word.to_nat(Nms.n64(), lim), _) == Gw.Limit(lim) : Nat}
  %{{==} : {n == Word.to_nat(Nms.n64(), lim) : Nat}} : {Nat.min(_, U32.to_nat(65536)) == Gw.Limit(lim) : Nat}
  %{{==} : {U32.to_nat(l) == Gw.Limit(lim) : Nat}} : {Nat.min(n, U32.to_nat(65536)) == _ : Nat}
  Equal.sym(Nat, U32.to_nat(l), Nat.min(n, U32.to_nat(65536)), limit.of(lim, 65536))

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

def page.number(+u: U32) -> {N.to(Nms.n64(), H.W64(0, u)) == U32.to_nat(u) : Nat}:
  +n = U32.to_nat(u)
  +f = Dou.fits.u32(u)
  %U321.back(u) : {N.to(Nms.n64(), H.W64(0, _)) == n : Nat}
  %Equal.sym(Word(Nms.n64()), H.W64(0, U.U(n)), N.from(Nms.n64(), n), Q.wide(n, f)) : {N.to(Nms.n64(), _) == n : Nat}
  N.fits.eq(Nms.n64(), n, N.fits.more(Nms.n32(), Nms.n32(), n, f))

def allows.of(+u: U32, +p: Nat, +lim: Word(Nms.n64()), +e: {U32.to_nat(u) == p : Nat}, +h: {Nat.is_le(p, Nms.n65536()) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, u), lim)) == Nat.is_le(p, Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536())) : Bool}:
  Equal.trans(Bool, Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, u), lim)), Nat.is_le(p, N.to(Nms.n64(), lim)), Nat.is_le(p, Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536())),
    (%e : {Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, u), lim)) == Nat.is_le(_, N.to(Nms.n64(), lim)) : Bool};
     %page.number(u) : {Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, u), lim)) == Nat.is_le(_, N.to(Nms.n64(), lim)) : Bool};
     Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(Nms.n64(), H.W64(0, u), lim), Nat.cmp(N.to(Nms.n64(), H.W64(0, u)), N.to(Nms.n64(), lim)), Q.cmp.to(Nms.n64(), H.W64(0, u), lim))
     : {Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, u), lim)) == Nat.is_le(p, N.to(Nms.n64(), lim)) : Bool}),
    le.min(p, N.to(Nms.n64(), lim), Nms.n65536(), h))

# the engine gives the pages that the memory starts with when the most pages are as many
def and.is(a: Bool, b: Bool, f: @h: {a == True{} : Bool} -> {b == True{} : Bool}) -> {Bool.and(a, b) == a : Bool}:
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def allows(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, +lim: Word(Nms.n64())) -> {In.Allows(lim, Mp.Mod(w, gs, a, r, ns)) == Nat.is_le(Rt.Start.pages(~Tune.layout()), Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536())) : Bool}:
  +q = Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536())
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, U32.from_nat(Rt.Start.pages(~Tune.layout()))), lim)), Nat.is_le(Rt.Start.pages(~Tune.layout()), q), allows.of(U32.from_nat(Rt.Start.pages(~Tune.layout())), Rt.Start.pages(~Tune.layout()), lim, {==}, {==})) :
    {Bool.and(_, Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, 1), lim))) == Nat.is_le(Rt.Start.pages(~Tune.layout()), q) : Bool}
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(Nms.n64(), H.W64(0, 1), lim)), Nat.is_le(1n, q), allows.of(1, 1n, lim, {==}, {==})) :
    {Bool.and(Nat.is_le(Rt.Start.pages(~Tune.layout()), q), _) == Nat.is_le(Rt.Start.pages(~Tune.layout()), q) : Bool}
  and.is(Nat.is_le(Rt.Start.pages(~Tune.layout()), q), Nat.is_le(1n, q), h => K.le.trans(1n, Rt.Start.pages(~Tune.layout()), q, {==}, h))

# The registers
# -------------

# a register that starts at the word x
def reg(+n: Nu.Nums, +x: Nat, +a: U32, e: {U.U(x) == a : U32}, +f: {N.fits(Nms.n29(), x) == True{} : Bool}) -> Sa.Val(n, Nt.Wd.adr{x}, S.V(H.W64(0, U32.shln(a, 3n)))):
  +g = {Dou.fits.times2(3n, Nms.n29(), x, f) : {N.fits(Nms.n32(), Q.times2(3n, x)) == True{} : Bool}}
  %e : Sa.Val(n, Nt.Wd.adr{x}, S.V(H.W64(0, U32.shln(_, 3n))))
  (0, (U32.shln(U.U(x), 3n), ({==}, (%Equal.sym(U32, U32.shln(U.U(x), 3n), U.U(Q.times2(3n, x)), K.p2.snd({U32.shrn(U.U(x), Nms.n29()) == 0 : U32}, {U32.shln(U.U(x), 3n) == U.U(Q.times2(3n, x)) : U32}, Ei.small(x, g))) : Re.Is(n, Nt.Wd.adr{x}, 0, _);
    Ts.is.adr(n, x, g) : Re.Is(n, Nt.Wd.adr{x}, 0, U32.shln(U.U(x), 3n))))))

# 20 bits hold x
def Few(x: U32) -> Bool:
  match x:
    case U32{w}:
      W.is_zero(12n, Sd.Word.high(Nms.n20(), 12n, w))

def few(x: U32, h: {Few(x) == True{} : Bool}) -> {N.fits(Nms.n20(), U32.to_nat(x)) == True{} : Bool}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(Nms.n20(), 12n, w)
      +e = {(%W.cat.eta(Nms.n20(), 12n, w) : {Sd.Word.pad(Nms.n20(), 12n, l) == _ : Word(Nms.n32())};
        %Equal.sym(Word(12n), Sd.Word.high(Nms.n20(), 12n, w), Word.zero(12n), W.zero.eq(12n, Sd.Word.high(Nms.n20(), 12n, w), h)) : {Sd.Word.pad(Nms.n20(), 12n, l) == W.cat(Nms.n20(), 12n, l, _) : Word(Nms.n32())};
        W.pad.cat(Nms.n20(), 12n, l)
        : {Sd.Word.pad(Nms.n20(), 12n, l) == w : Word(Nms.n32())}) : {Sd.Word.pad(Nms.n20(), 12n, l) == w : Word(Nms.n32())}}
      %e : {N.fits(Nms.n20(), N.to(Nms.n32(), _)) == True{} : Bool}
      %Equal.sym(Nat, N.to(Nms.n32(), Sd.Word.pad(Nms.n20(), 12n, l)), N.to(Nms.n20(), l), N.to.pad(Nms.n20(), 12n, l)) : {N.fits(Nms.n20(), _) == True{} : Bool}
      Dou.fits.to(Nms.n20(), l)

# the numbers of a layout are few enough for addresses of 32 bits
def Fits(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{start, +nursery, spare, slack, pages, _, _, _}:
      K.P2(K.P2({Few(start) == True{} : Bool}, {Few(nursery) == True{} : Bool}), K.P2({Few(slack) == True{} : Bool},
        K.P2({Nat.is_le(U32.to_nat(spare), U32.to_nat(nursery)) == True{} : Bool}, {N.fits(Nms.n16(), U32.to_nat(pages)) == True{} : Bool})))

def mul(+a: Nat, +b: Nat, +h: {N.fits(Nms.n32(), a) == True{} : Bool}) -> {U32.mul(U.U(a), U.U(b)) == U.U(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U.U(a), U32{N.from(Nms.n32(), a)}, N.u32.from(a)) : {U32.mul(_, U.U(b)) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(b), U32{N.from(Nms.n32(), b)}, N.u32.from(b)) : {U32.mul(U32{N.from(Nms.n32(), a)}, _) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(Nat.mul(a, b)), U32{N.from(Nms.n32(), Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(Nms.n32(), a)}, U32{N.from(Nms.n32(), b)}) == _ : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.mul(Nms.n32(), N.from(Nms.n32(), a), N.from(Nms.n32(), b)), N.from(Nms.n32(), Nat.mul(a, b)), U.mul(Nms.n32(), a, b, h))

# a: the number x of 32 bits
def Is(+x: Nat, +a: U32) -> Data:
  {U.U(x) == a : U32}

def sum.is(+x: Nat, +y: Nat, +a: U32, +b: U32, ea: Is(x, a), eb: Is(y, b)) -> Is(Nat.add(x, y), U32.add(a, b)):
  %ea : {U.U(Nat.add(x, y)) == U32.add(_, b) : U32}
  %eb : {U.U(Nat.add(x, y)) == U32.add(U.U(x), _) : U32}
  Equal.sym(U32, U32.add(U.U(x), U.U(y)), U.U(Nat.add(x, y)), U.add(x, y))

def sub.is(+x: Nat, +y: Nat, +a: U32, +b: U32, ea: Is(x, a), eb: Is(y, b), h: {Nat.is_le(y, x) == True{} : Bool}) -> Is(Nat.sub(x, y), U32.sub(a, b)):
  %ea : {U.U(Nat.sub(x, y)) == U32.sub(_, b) : U32}
  %eb : {U.U(Nat.sub(x, y)) == U32.sub(U.U(x), _) : U32}
  Equal.sym(U32, U32.sub(U.U(x), U.U(y)), U.U(Nat.sub(x, y)), U.sub(x, y, h))

def nil.is(+n: Nu.Nums) -> Sa.Val(n, Nt.Wd.nil{}, S.V(H.W64(Em.Hi(Em.Kind.nil(), 0), 0))):
  (Em.Hi(Em.Kind.nil(), 0), (0, ({==}, Re.own(n, Nt.Wd.nil{}, ({==}, Unit{})))))

# they start at the numbers that the module has. One entry for each register, in their order
def regs.of(+start: U32, +nursery: U32, +spare: U32, +slack: U32, +pages: U32, +gr: U32, +inp: U32, +extra: Nat, +n: Nu.Nums, +a1: {Few(start) == True{} : Bool}, +a2: {Few(nursery) == True{} : Bool}, +a3: {Few(slack) == True{} : Bool}, +a4: {Nat.is_le(U32.to_nat(spare), U32.to_nat(nursery)) == True{} : Bool}, +a5: {N.fits(Nms.n16(), U32.to_nat(pages)) == True{} : Bool}) ->
  Sa.Regs(Em.Hp.global{}, Gc.Regs.words(Gc.Start.regs(Rt.Layout{start, nursery, spare, slack, pages, gr, inp, extra})), In.Gls.values(Mp.Regs(Md.Regs.start(Rt.Layout{start, nursery, spare, slack, pages, gr, inp, extra}))), Nil{}, n):
  +x0 = U32.to_nat(start)
  +x1 = U32.to_nat(nursery)
  +x2 = U32.to_nat(spare)
  +x3 = U32.to_nat(slack)
  +x4 = U32.to_nat(pages)
  +old = Nat.add(x0, x1)
  +full = Nat.add(x3, old)
  +end = Nat.mul(x4, Nt.Page.words())
  +ls = {K.le.trans(x2, x1, old, a4, K.le.right(x0, x1)) : {Nat.is_le(x2, old) == True{} : Bool}}
  +fo = {U.fits.sum(x0, x1, Nms.n20(), few(start, a1), few(nursery, a2)) : {N.fits(Nms.n21(), old) == True{} : Bool}}
  +fo9 = {N.fits.more(Nms.n21(), 8n, old, fo) : {N.fits(Nms.n29(), old) == True{} : Bool}}
  +eo = {sum.is(x0, x1, start, nursery, U321.back(start), U321.back(nursery)) : Is(old, U32.add(start, nursery))}
  +back = {U321.back(pages) : {U.U(x4) == pages : U32}}
  +ee = {(%back : {U.U(end) == U32.mul(_, U.U(Nt.Page.words())) : U32};
    Equal.sym(U32, U32.mul(U.U(x4), U.U(Nt.Page.words())), U.U(end), mul(x4, Nt.Page.words(), Dou.fits.u32(pages)))) : {U.U(end) == U32.mul(pages, U.U(Nt.Page.words())) : U32}}
  +vfirst = {reg(n, x0, start, U321.back(start), N.fits.more(Nms.n20(), 9n, x0, few(start, a1))) : Sa.Val(n, Nt.Wd.adr{x0}, S.V(H.W64(0, U32.shln(start, 3n))))}
  +vlim = {reg(n, Nat.sub(old, x2), U32.sub(U32.add(start, nursery), spare), sub.is(old, x2, U32.add(start, nursery), spare, eo, U321.back(spare), ls), N.fits.le(Nms.n29(), Nat.sub(old, x2), old, Tu.sub.le(old, x2, ls), fo9)) :
    Sa.Val(n, Nt.Wd.adr{Nat.sub(old, x2)}, S.V(H.W64(0, U32.shln(U32.sub(U32.add(start, nursery), spare), 3n))))}
  +vold = {reg(n, old, U32.add(start, nursery), eo, fo9) : Sa.Val(n, Nt.Wd.adr{old}, S.V(H.W64(0, U32.shln(U32.add(start, nursery), 3n))))}
  +vfull = {reg(n, full, U32.add(slack, U32.add(start, nursery)), sum.is(x3, old, slack, U32.add(start, nursery), U321.back(slack), eo), N.fits.more(Nms.n22(), 7n, full, U.fits.sum(x3, old, Nms.n21(), N.fits.more(Nms.n20(), 1n, x3, few(slack, a3)), fo))) :
    Sa.Val(n, Nt.Wd.adr{full}, S.V(H.W64(0, U32.shln(U32.add(slack, U32.add(start, nursery)), 3n))))}
  +vend = {reg(n, end, U32.mul(pages, U.U(Nt.Page.words())), ee, (%Equal.sym(Nat, end, Q.times2(13n, x4), A.pages.words(x4)) : {N.fits(Nms.n29(), _) == True{} : Bool}; Dou.fits.times2(13n, Nms.n16(), x4, a5) : {N.fits(Nms.n29(), end) == True{} : Bool})) :
    Sa.Val(n, Nt.Wd.adr{end}, S.V(H.W64(0, U32.shln(U32.mul(pages, U.U(Nt.Page.words())), 3n))))}
  (vfirst, (vlim, (vold, (vfull, (vold, (vfull, (vend, (nil.is(n), Unit{}))))))))

def regs(y: Rt.Layout, +n: Nu.Nums, h: Fits(y)) -> Sa.Regs(Em.Hp.global{}, Gc.Regs.words(Gc.Start.regs(y)), In.Gls.values(Mp.Regs(Md.Regs.start(y))), Nil{}, n):
  match y:
    case Rt.Layout{+start, +nursery, +spare, +slack, +pages, +gr, +inp, +extra}:
      (h1, h2) = h
      (a1, a2) = h1
      (a3, h3) = h2
      (a4, a5) = h3
      regs.of(start, nursery, spare, slack, pages, gr, inp, extra, n, a1, a2, a3, a4, a5)

def regs.main(+n: Nu.Nums) -> Sa.Regs(Em.Hp.global{}, Rup.Start.regs(~Tune.layout()), In.Gls.values(Mp.Regs(Md.Regs.start(Tune.layout()))), Nil{}, n):
  %Equal.sym(List<&2, Nt.Wd>, Rup.Start.regs(~Tune.layout()), Gc.Regs.words(Gc.Start.regs(Tune.layout())), Ss.regs.main(~Tune.layout())) : Sa.Regs(Em.Hp.global{}, _, In.Gls.values(Mp.Regs(Md.Regs.start(Tune.layout()))), Nil{}, n)
  regs(Tune.layout(), n, (({==}, {==}), ({==}, ({==}, {==}))))

# Bend compares the two lists here, and not the numbers of the program with them
def globals(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>) -> {In.Mod.gs(Mp.Mod(w, gs, a, r, ns)) == Mp.Regs(Md.Regs.start(Tune.layout())) : List<&2, List<&2, C.As>>}:
  {==}

def regs.mod(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, +n: Nu.Nums) -> Sa.Regs(Em.Hp.global{}, Rup.Start.regs(~Tune.layout()), In.Gls.values(In.Mod.gs(Mp.Mod(w, gs, a, r, ns))), Nil{}, n):
  %Equal.sym(List<&2, List<&2, C.As>>, In.Mod.gs(Mp.Mod(w, gs, a, r, ns)), Mp.Regs(Md.Regs.start(Tune.layout())), globals(w, gs, a, r, ns)) : Sa.Regs(Em.Hp.global{}, Rup.Start.regs(~Tune.layout()), In.Gls.values(_), Nil{}, n)
  regs.main(n)

# The start
# ---------

# the state of the program before the first turn
def State(max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Nt.State{Nil{}, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), max, oks}

# a memory where nothing was written
def Blank(k: Nat) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Word.zero(8n), Blank(p))

def blank(k: Nat, +w: Word(Nms.n32())) -> {Me.Tree.read(k, w, Mm.Wasm.Bytes.zero()) == Blank(k) : Word(Mm.Wasm.Bytes.bits(k))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(8n), Me.Tree.get(Nms.n32(), w, Mm.Wasm.Bytes.zero()), Word.zero(8n), Me.get.zero(Nms.n32(), w)) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), _, Me.Tree.read(p, Word.inc(Nms.n32(), w), Mm.Wasm.Bytes.zero())) == Blank(1n+p) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      %Equal.sym(Word(Mm.Wasm.Bytes.bits(p)), Me.Tree.read(p, Word.inc(Nms.n32(), w), Mm.Wasm.Bytes.zero()), Blank(p), blank(p, Word.inc(Nms.n32(), w))) :
        {Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Word.zero(8n), _) == Blank(1n+p) : Word(Mm.Wasm.Bytes.bits(1n+p))}
      {==}

def zeros(k: Nat, +j: Nat, +n: Nu.Nums) -> Sa.Cells(k, j, Nil{}, Mm.Wasm.Bytes.zero(), n):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      ((%Equal.sym(Word(Nms.n64()), A.Mem.word(j, Mm.Wasm.Bytes.zero()), Blank(8n), blank(8n, Mw.addr(False{}, False{}, False{}, N.from(Nms.n29(), j)))) : Re.Is(n, Nt.Flat.word(), H.hi(_), H.lo(_));
        (({==}, Unit{}), ({==}, {==})) : Re.Is(n, Nt.Flat.word(), H.hi(A.Mem.word(j, Mm.Wasm.Bytes.zero())), H.lo(A.Mem.word(j, Mm.Wasm.Bytes.zero())))), zeros(p, 1n+j, n))

def glob(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>, -lim: Word(Nms.n64()), -bits: List<&2, Bool>, +n: Nu.Nums, +max: Nat, -oks: List<&2, Bool>, em: {max == Gw.Limit(lim) : Nat}, +l: {Nat.is_le(Rt.Start.pages(~Tune.layout()), max) == True{} : Bool}) ->
  Do.Glob(In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), n, In.Gls.values(In.Mod.gs(Mp.Mod(w, gs, a, r, ns))), In.Zero(), State(max, oks)):
  (regs.mod(w, gs, a, r, ns, n), (Unit{}, ((K.le.of_zero(A.Pages.words(Rt.Start.pages(~Tune.layout()))), ({==}, ({==}, (K.le.trans(1n, Rt.Start.pages(~Tune.layout()), max, {==}, l), zeros(A.Pages.words(max), 0n, n))))), (l, (em, {==})))))
