# compiler: the four laws of SPIR-V sessions, for each optimization fuel
# ======================================================================
#
# Sb.Bytes.build(n) is the SPIR-V compiler with optimization fuel n.
# Here are the four laws of src/Targets/Spirv/spec.bend for every n.

import Base
import ../../shared/outcome.bend as Oc
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../Model/impl.bend as Sv
import ../../../Shared/proofs/kit.bend as Wk
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/half.bend as H
import ../../../Compiler/Naive/proofs/kit.bend as K
import ../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../Compiler/Naive/proofs/size.bend as Si
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../../../Compiler/Drive/proofs/prog_whole.bend as Ho
import ../../../Compiler/proofs/reader_spec.bend as Rd
import ../../../Compiler/proofs/reader.bend as Re
import ../../../Compiler/proofs/reader_few.bend as Rf
import ../../../Compiler/proofs/arith.bend as Ar
import ../../../Compiler/proofs/big.bend as Bg
import ../../../Compiler/proofs/huge.bend as Hu
import ../Machine/impl.bend as Ma
import ../Machine/proofs/host/proof.bend as HostFill
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Build/impl.bend as Sb
import ../Build/program.bend as Spb
import ../Build/proofs/status.bend as Bt
import ../Build/proofs/walk_prog.bend as Bw
import ../Build/proofs/plain_code.bend as Bc
import ../Build/proofs/plain_frames.bend as Bf
import ../spec.bend as Sp
import ../../shared/target.bend as T
import ./modules.bend as Mo
import ./build.bend as Bu

# Books of a compile
# ------------------

def lt.to(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+p 0n:
      K.ff(Li.Le(2n+p, 0n), h)
    case 0n 1n+q:
      Li.le.zero(q)
    case 1n+p 1n+q:
      lt.to(p, q, h)

def lt.of(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      K.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

def lt.not(+a: Nat, +b: Nat, +l: Nat, h: Li.Le(Nat.mul(2n, a), l), g: Li.Le(1n+l, Nat.add(b, b)), t: Li.Le(1n+a, b) | Li.Le(1n+b, 1n+a)) -> Li.Le(1n+a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.add(b, b), Li.Le(1n+a, b),
        Li.lin([a, b, l], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, {==}, (e, (h, (g, {==})))))

def half.lt(+a: Nat, +l: Nat, +b: Nat, +c: Nat, +h: Li.Le(Nat.mul(2n, a), l), g: {Nat.is_lt(l, c) == True{} : Bool}, +e: {Nat.add(b, b) == c : Nat}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  lt.of(a, b, lt.not(a, b, l, h, (%Equal.sym(Nat, Nat.add(b, b), c, e) : Li.Le(1n+l, _); lt.to(l, c, g) : Li.Le(1n+l, Nat.add(b, b))), Ar.total(1n+a, b)))

def twice() -> {Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)) == U32.to_nat(67108864) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)), U32.to_nat(U32.add(33554432, 33554432)), U32.to_nat(67108864), Nm.lit.add(33554432, 33554432, {==}),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(33554432, 33554432), 67108864, {==}))

def small(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}:
  half.lt(Pr.Book.nodes(ds), List.length(&2, Word(8n), p), U32.to_nat(33554432), U32.to_nat(67108864), Rd.book.nodes(p, ds, read), Rd.few.yes(p, few), twice())

def ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +small: {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}) ->
  {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}:
  Pr.prog.is_ok(n, ds, small, hs, hs.ok)

# Frames bound when most == Locals.few() (65536)
# ----------------------------------------------

# Form.size.defs(ds) is always at least 3n
def defs.size.pos(ds: List<&2, Bk.Def>) -> {Nat.is_le(3n, Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, _}:
      {==}

# 16777216n >= 32 * 524287 via Bg.first/second/third + one more Drop (no big Peano in Li.lin)
def fourth() -> {Bg.Drop(U32.to_nat(130431), 4173824n) == 32n : Nat}:
  {==}

def counted.four(+k: Nat, +l: Nat, +m: Nat, +r: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +n: Nat,
  hk: {Bg.Drop(k, c) == d : Nat}, hl: {Bg.Drop(l, d) == e : Nat}, hm: {Bg.Drop(m, e) == f : Nat}, hr: {Bg.Drop(r, f) == g : Nat},
  pd: {Bg.is_more(d) == True{} : Bool}, pe: {Bg.is_more(e) == True{} : Bool}, pf: {Bg.is_more(f) == True{} : Bool}, pg: {Bg.is_more(g) == True{} : Bool},
  s: {Nat.add(k, Nat.add(l, Nat.add(m, r))) == n : Nat}) -> Li.Le(Nat.mul(32n, n), c):
  %s : Li.Le(Nat.mul(32n, _), c)
  Li.lin([k, l, m, r, c, d, e, f, g],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{4n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{1n}}, Li.Ex.v{6n}}, Li.Ex.v{5n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{2n}}, Li.Ex.v{7n}}, Li.Ex.v{6n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{3n}}, Li.Ex.v{8n}}, Li.Ex.v{7n}}],
    Li.Ex.mul{32n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}, {==},
    (Bg.drop.at(k, c, d, hk, pd), (Bg.drop.at(l, d, e, hl, pe), (Bg.drop.at(m, e, f, hm, pf), (Bg.drop.at(r, f, g, hr, pg), {==})))))

def counted.half_meg() -> Li.Le(Nat.mul(32n, U32.to_nat(524287)), 16777216n):
  counted.four(U32.to_nat(131328), U32.to_nat(131328), U32.to_nat(131200), U32.to_nat(130431),
    16777216n, 12574720n, 8372224n, 4173824n, 32n, U32.to_nat(524287),
    Bg.first(), Bg.second(), Bg.third(), fourth(), {==}, {==}, {==}, {==},
    Bg.sum.one(131328, 392959, 524287, Nat.add(U32.to_nat(131328), Nat.add(U32.to_nat(131200), U32.to_nat(130431))),
      Bg.sum.one(131328, 261631, 392959, Nat.add(U32.to_nat(131200), U32.to_nat(130431)),
        Bg.sum.one(131200, 130431, 261631, U32.to_nat(130431), {==}, {==}, {==}), {==}, {==}), {==}, {==}))

def mul.le.r(a: Nat, b: Nat, +c: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b h:
    case 0n +b0 _:
      Li.le.zero(Nat.mul(b0, c))
    case 1n+p 0n h0:
      K.ff(Li.Le(Nat.add(c, Nat.mul(p, c)), 0n), h0)
    case 1n+(+p) 1n+(+q) h0:
      Li.lin([c, Nat.mul(p, c), Nat.mul(q, c)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==},
        (mul.le.r(p, q, c, h0), {==}))

def mul.p256.of(+a: U32, +b: U32, +c: U32,
  f1: {Nm.Times.fits(16n, a) == True{} : Bool}, e1: {Nm.Times(16n, a) == b : U32},
  f2: {Nm.Times.fits(16n, b) == True{} : Bool}, e2: {Nm.Times(16n, b) == c : U32}) ->
  {Nat.mul(256n, U32.to_nat(a)) == U32.to_nat(c) : Nat}:
  %{Li.mul.mul(16n, 16n, U32.to_nat(a)) : {Nat.mul(16n, Nat.mul(16n, U32.to_nat(a))) == Nat.mul(256n, U32.to_nat(a)) : Nat}} : {_ == U32.to_nat(c) : Nat}
  %Equal.sym(Nat, Nat.mul(16n, U32.to_nat(a)), U32.to_nat(b), Hu.times.one(16n, a, b, f1, e1)) : {Nat.mul(16n, _) == U32.to_nat(c) : Nat}
  Hu.times.one(16n, b, c, f2, e2)

def mul.p256.p2048() -> {Nat.mul(256n, U32.to_nat(2048)) == U32.to_nat(524288) : Nat}:
  mul.p256.of(2048, 32768, 524288, {==}, {==}, {==}, {==})

def mul.pages.le(+pages: Nat, e: Li.Le(pages, 256n)) -> Li.Le(Nat.mul(2048n, pages), U32.to_nat(524288)):
  %Equal.sym(Nat, Nat.mul(2048n, pages), Nat.mul(pages, 2048n), Li.mul.flip(2048n, pages)) : Li.Le(_, U32.to_nat(524288))
  %Equal.sym(Nat, U32.to_nat(2048), 2048n, {==}) : Li.Le(Nat.mul(pages, _), U32.to_nat(524288))
  %mul.p256.p2048() : Li.Le(Nat.mul(pages, U32.to_nat(2048)), _)
  mul.le.r(pages, 256n, U32.to_nat(2048), e)

def fewer.spirv.early(+s: Nat, +l: Nat, +b: Nat, +t: Nat, +v: Nat,
  +h: Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(32n, v)),
  +g: Li.Le(Nat.mul(32n, t), b)) -> Li.Le(Nat.add(Nat.mul(32n, s), Nat.add(Nat.mul(2n, l), t)), v):
  +x = Nat.add(Nat.mul(32n, s), Nat.add(Nat.mul(2n, l), t))
  Hu.cancel.of(x, v, Li.lin([s, l, b, t, v],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.mul{960n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.mul{32n, Li.Ex.v{3n}}, Li.Ex.v{2n}}],
    Li.Ex.mul{32n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{3n}}}},
    Li.Ex.mul{32n, Li.Ex.v{4n}}, {==}, (h, (g, {==}))), Ar.total(x, v))

def pages.ge_few.core(+pages: Nat, +s: Nat, +l: Nat, +b: Nat, +q: Nat, +t0: Nat, +u0: Nat,
  +eq: {Nat.mul(32n, 2048n) == q : Nat},
  +hs: {Nat.is_le(3n, s) == True{} : Bool},
  +h: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(q, pages)) == True{} : Bool},
  +hb: Li.Le(Nat.mul(32n, t0), b),
  +hp: Li.Le(Nat.mul(2048n, pages), u0),
  +hnext: Li.Le(u0, 1n+t0)) -> Empty:
  +v = Nat.mul(2048n, pages)
  +hf : Li.Le(Nat.add(Nat.mul(32n, s), Nat.add(Nat.mul(2n, l), t0)), v) =
    fewer.spirv.early(s, l, b, t0, v,
      (%Equal.sym(Nat, Nat.mul(32n, Nat.mul(2048n, pages)), Nat.mul(Nat.mul(32n, 2048n), pages), Li.mul.mul(32n, 2048n, pages)) :
        Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), _);
       %Equal.sym(Nat, Nat.mul(32n, 2048n), q, eq) :
        Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(_, pages));
       h), hb)
  Ar.no.less(t0, Empty,
    Li.lin([s, l, t0, u0, v],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{4n}},
       Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{3n}},
       Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}},
       Li.Hy{32n, Li.Ex.k{3n}, Li.Ex.v{0n}}],
      Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{2n}, {==}, (hf, (hp, (hnext, (hs, {==}))))))

# If (64*(size + L) + 16777216) + 960*size <= 65536 * pages and size >= 3, then 257 <= pages
def pages.ge_few.go(+pages: Nat, +s: Nat, +l: Nat, +hs: {Nat.is_le(3n, s) == True{} : Bool},
  h: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), 16777216n), Nat.mul(960n, s)), Nat.mul(65536n, pages)) == True{} : Bool},
  t: Li.Le(257n, pages) | Li.Le(1n+pages, 257n)) -> {Nat.is_le(257n, pages) == True{} : Bool}:
  match t:
    case Inl{e}:
      e
    case Inr{e}:
      Empty.absurd({Nat.is_le(257n, pages) == True{} : Bool},
        pages.ge_few.core(pages, s, l, 16777216n, 65536n, U32.to_nat(524287), U32.to_nat(524288),
          Hu.page(), hs, h, counted.half_meg(), mul.pages.le(pages, e),
          Si.le.eq(U32.to_nat(524288), 1n+U32.to_nat(524287),
            Equal.sym(Nat, 1n+U32.to_nat(524287), U32.to_nat(524288), Hu.next(524287, 524288, {==}, {==})))))

def pages.ge_few(+ds: List<&2, Bk.Def>, +l: Nat, +m: Word(64n),
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(257n, Ls.Pages(m)) == True{} : Bool}:
  pages.ge_few.go(Ls.Pages(m), Pg.Form.size.defs(ds), l, defs.size.pos(ds), big, Ar.total(257n, Ls.Pages(m)))

# Extract top <= U32.to_nat(most) from Bodies.bytes(bs, most) == Some{w}
def bytes.top.le.go(b: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, +lim: U32, +bx: Lk.Box, +w: Mo.Bytes(),
  h: {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(bx, ws), Lk.Program.code.go(b, regs, bs, n, lim)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} e:
      Wk.none.some(List<&2, Word(8n)>, {False{} == True{} : Bool}, w, e)

def bytes.top.le(+bs: List<&2, Cd.Body>, +most: U32, +w: Mo.Bytes(),
  h: {Ls.Bodies.bytes(bs, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool}:
  bytes.top.le.go(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))), Rp.Start.regs(), bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), Lk.Code.limit(), Lk.Box{}, w, h)

# Monotonicity of Word.shr / U32.shrn on 32-bit words (no big Nat expansion)
def fin.le.drop(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _:
      {==}
    case EQ{} _:
      {==}
    case GT{} e:
      e

def shr.pad.cmp(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c),
        Word.cmp(1n+p, Word.shr.pad(p, t), Word.shr.pad(p, u)),
        Word.cmp(p, t, u), shr.pad.cmp(p, t, u))

def shr.le(a: U32, b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_le(U32.shr(a), U32.shr(b)) == True{} : Bool}:
  match a b h:
    case U32{WCon{+x, +t}} U32{WCon{+y, +u}} h0:
      %Equal.sym(Cmp, Word.cmp(32n, Word.shr.pad(31n, t), Word.shr.pad(31n, u)), Word.cmp(31n, t, u), shr.pad.cmp(31n, t, u)) : {Cmp.is_le(_) == True{} : Bool}
      fin.le.drop(x, y, Word.cmp(31n, t, u), h0)

def shrn.le(m: Nat, +a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_le(U32.shrn(a, m), U32.shrn(b, m)) == True{} : Bool}:
  match m:
    case 0n:
      h
    case 1n+(+p):
      shr.le(U32.shrn(a, p), U32.shrn(b, p), shrn.le(p, a, b, h))

# 32 * U32.to_nat(65536) == U32.to_nat(2097152) via Bg.times32 (no big Peano evaluation)
def mul32.p65536() -> Li.Le(Nat.mul(32n, U32.to_nat(65536)), U32.to_nat(2097152)):
  Si.le.eq(Nat.mul(32n, U32.to_nat(65536)), U32.to_nat(2097152),
    Equal.trans(Nat, Nat.mul(32n, U32.to_nat(65536)), U32.to_nat(Bg.Times32(65536)), U32.to_nat(2097152),
      Bg.times32(65536, {==}, {==}),
      Equal.cong(U32, Nat, u => U32.to_nat(u), Bg.Times32(65536), 2097152, {==})))

def add63.of(+x: Nat) -> {Nat.add(U32.to_nat(63), x) == Nat.add(63n, x) : Nat}:
  {==}

def add63.p2097152() -> Li.Le(Nat.add(63n, U32.to_nat(2097152)), U32.to_nat(2097215)):
  Si.le.eq(Nat.add(63n, U32.to_nat(2097152)), U32.to_nat(2097215),
    (%add63.of(U32.to_nat(2097152)) : {_ == U32.to_nat(2097215) : Nat};
     Equal.trans(Nat, Nat.add(U32.to_nat(63), U32.to_nat(2097152)), U32.to_nat(U32.add(63, 2097152)), U32.to_nat(2097215),
       Nm.lit.add(63, 2097152, {==}),
       Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(63, 2097152), 2097215, {==}))))

# U32.mul(32, U32.from_nat(k)) == U32.from_nat(Nat.mul(32n, k))
def u32.mul32(+k: Nat) -> {U32.mul(32, U32.from_nat(k)) == U32.from_nat(Nat.mul(32n, k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.mul(32, _) == U32.from_nat(Nat.mul(32n, k)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.mul(32n, k)), U32{N.from(32n, Nat.mul(32n, k))}, N.u32.from(Nat.mul(32n, k))) : {U32.mul(32, U32{N.from(32n, k)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, 32n), N.from(32n, k)), N.from(32n, Nat.mul(32n, k)), U.mul(32n, 32n, k, {==}))

def u32.le.from_nat(+sn: Nat, +s: U32, +lim: U32, es: {s == U32.from_nat(sn) : U32}, +hle: {Nat.is_le(sn, U32.to_nat(lim)) == True{} : Bool}) ->
  {U32.is_le(s, lim) == True{} : Bool}:
  +fs = N.fits.le(32n, sn, U32.to_nat(lim), hle, Na.to.fits(lim))
  %Equal.sym(U32, s, U32.from_nat(sn), es) : {U32.is_le(_, lim) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(U32.from_nat(sn), lim), Nat.is_le(U32.to_nat(U32.from_nat(sn)), U32.to_nat(lim)), Na.le.to(U32.from_nat(sn), lim)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(sn)), sn, U321.to.from(sn, fs)) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
  hle

def u32.add63.eq(+k: Nat) -> {U32.add(63, U32.mul(32, U32.from_nat(k))) == U32.from_nat(Nat.add(63n, Nat.mul(32n, k))) : U32}:
  Equal.trans(U32, U32.add(63, U32.mul(32, U32.from_nat(k))), U32.add(U32.from_nat(63n), U32.from_nat(Nat.mul(32n, k))), U32.from_nat(Nat.add(63n, Nat.mul(32n, k))),
    Equal.cong(U32, U32, u => U32.add(63, u), U32.mul(32, U32.from_nat(k)), U32.from_nat(Nat.mul(32n, k)), u32.mul32(k)),
    U.add(63n, Nat.mul(32n, k)))

def mul.le.l(+c: Nat, +a: Nat, +b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(c, a), Nat.mul(c, b)):
  %Equal.sym(Nat, Nat.mul(c, a), Nat.mul(a, c), Li.mul.flip(c, a)) : Li.Le(_, Nat.mul(c, b))
  %Equal.sym(Nat, Nat.mul(c, b), Nat.mul(b, c), Li.mul.flip(c, b)) : Li.Le(Nat.mul(a, c), _)
  mul.le.r(a, b, c, h)

def add.le.r(c: Nat, +a: Nat, +b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.add(c, a), Nat.add(c, b)):
  match c:
    case 0n:
      h
    case 1n+p:
      add.le.r(p, a, b, h)

def frames.pages.sn.of(+k: Nat, +a: Nat, +b: Nat, +c: Nat,
  h: {Nat.is_le(k, a) == True{} : Bool},
  hm: Li.Le(Nat.mul(32n, a), b),
  ha: Li.Le(Nat.add(63n, b), c)) ->
  {Nat.is_le(Nat.add(63n, Nat.mul(32n, k)), c) == True{} : Bool}:
  Si.le.trans(Nat.add(63n, Nat.mul(32n, k)), Nat.add(63n, b), c,
    add.le.r(63n, Nat.mul(32n, k), b,
      Si.le.trans(Nat.mul(32n, k), Nat.mul(32n, a), b,
        mul.le.l(32n, k, a, h), hm)),
    ha)

def frames.pages.sn(+k: Nat, h: {Nat.is_le(k, U32.to_nat(65536)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(63n, Nat.mul(32n, k)), U32.to_nat(2097215)) == True{} : Bool}:
  frames.pages.sn.of(k, U32.to_nat(65536), U32.to_nat(2097152), U32.to_nat(2097215), h, mul32.p65536(), add63.p2097152())

# For any k <= 65536, Frames.pages(U32.from_nat(k)) <= 257
def frames.pages.few(+k: Nat, h: {Nat.is_le(k, U32.to_nat(65536)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(k))), 257n) == True{} : Bool}:
  +s = U32.add(63, U32.mul(32, U32.from_nat(k)))
  +hle_s = u32.le.from_nat(Nat.add(63n, Nat.mul(32n, k)), s, 2097215, u32.add63.eq(k), frames.pages.sn(k, h))
  +q = U32.shrn(s, 13n)
  +hsh = shrn.le(13n, s, 2097215, hle_s)
  +hlt = Q.le.lt.trans(q, 256, 257, hsh, {==})
  +hinc = Na.inc.le(q, 257, hlt)
  Q.le.nat(U32.inc(q), 257, hinc)

# Spirv.need > 65536 * 65535 whenever size >= 4,186,112 (= 511 * 8192 = 511 * 131072 / 16)
# -----------------------------------------------------------------------------------------

def min.le.r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +b0:
      Wk.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le.r(p, q)

def over.spirv(+s: Nat, +l: Nat, +b: Nat, +u: Nat, +w: Nat, +t: Nat, +y: Nat, +q: Nat,
  +e: {Nat.mul(32n, 2048n) == q : Nat},
  +ew: {Nat.mul(16n, u) == w : Nat},
  +h: Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(q, y)),
  +pages: Li.Le(Nat.mul(2n, y), w),
  +size: Li.Le(Hu.Most(u), s),
  +g: Li.Le(Nat.mul(32n, t), b),
  +few: Li.Le(1n+Nat.mul(2n, w), t)) -> Empty:
  +v = Nat.mul(2048n, y)
  +f = {fewer.spirv.early(s, l, b, t, v,
    (%Equal.sym(Nat, Nat.mul(32n, Nat.mul(2048n, y)), Nat.mul(Nat.mul(32n, 2048n), y), Li.mul.mul(32n, 2048n, y)) : Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), _);
     %Equal.sym(Nat, Nat.mul(32n, 2048n), q, e) : Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(_, y));
     h : Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(32n, Nat.mul(2048n, y)))), g) : Li.Le(Nat.add(Nat.mul(32n, s), Nat.add(Nat.mul(2n, l), t)), Nat.mul(2048n, y))}
  +w_le : Li.Le(w, Nat.mul(16n, u)) = Si.le.eq(w, Nat.mul(16n, u), Equal.sym(Nat, Nat.mul(16n, u), w, ew))
  +u_le : Li.Le(Nat.mul(16n, u), w) = Si.le.eq(Nat.mul(16n, u), w, ew)
  Ar.no.less(Nat.mul(1024n, w), Empty, Li.lin([s, l, u, w, t, y],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{4n}}}, Li.Ex.mul{2048n, Li.Ex.v{5n}}},
     Li.Hy{1024n, Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.v{3n}},
     Li.Hy{32n, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{8n, Li.Ex.mul{9n, Li.Ex.v{2n}}}}}, Li.Ex.v{0n}},
     Li.Hy{1022n, Li.Ex.v{3n}, Li.Ex.mul{16n, Li.Ex.v{2n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{1024n, Li.Ex.v{3n}}}, Li.Ex.mul{1024n, Li.Ex.v{3n}}, {==},
    (f, (pages, (size, (w_le, (few, {==})))))))

def many.spirv() -> {Hu.Most(U32.to_nat(8192)) == U32.to_nat(4186112) : Nat}:
  Hu.times(8192, 73728, 589824, 598016, 4186112, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def mul16.p8192() -> {Nat.mul(16n, U32.to_nat(8192)) == U32.to_nat(131072) : Nat}:
  Hu.times.one(16n, 8192, 131072, {==}, {==})

def le.step(n: Nat) -> Li.Le(n, 1n+n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      le.step(p)

def pages.twice(+m: Word(64n)) -> Li.Le(Nat.mul(2n, Ls.Pages(m)), U32.to_nat(131072)):
  +h1 : Li.Le(Ls.Pages(m), 65536n) =
    Si.le.trans(Ls.Pages(m), 65535n, 65536n, min.le.r(Word.to_nat(64n, m), 65535n), le.step(65535n))
  Si.le.trans(Nat.mul(2n, Ls.Pages(m)), Nat.mul(2n, 65536n), U32.to_nat(131072),
    mul.le.l(2n, Ls.Pages(m), 65536n, h1), Hu.two())

def none.fits.spirv(+ds: List<&2, Bk.Def>, +l: Nat, +m: Word(64n),
  +size: Li.Le(1n+U32.to_nat(4186111), Pg.Form.size.defs(ds)),
  +big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) -> Empty:
  +s4 : Li.Le(Hu.Most(U32.to_nat(8192)), Pg.Form.size.defs(ds)) =
    (%Equal.sym(Nat, Hu.Most(U32.to_nat(8192)), U32.to_nat(4186112), many.spirv()) : Li.Le(_, Pg.Form.size.defs(ds));
     %Hu.next(4186111, 4186112, {==}, {==}) : Li.Le(_, Pg.Form.size.defs(ds));
     size)
  over.spirv(Pg.Form.size.defs(ds), l, 16777216n, U32.to_nat(8192), U32.to_nat(131072), U32.to_nat(262656), Ls.Pages(m), 65536n,
    Hu.page(), mul16.p8192(), big, pages.twice(m), s4, Hu.counted(), Hu.few())

# No wrong trace
# --------------

def right.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) ->
  Mo.Right(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +f => +i => +rs => +d => +tr => h =>
        Bu.case.big(w => Mo.Right(w, r0), n, r0,
          Mo.status.right(False{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{}), r0),
          f, i, rs, d, tr, h)
    case True{} None{}:
      +f => +i => +rs => +d => +tr => h =>
        Bu.case.none(w => Mo.Right(w, None{}), n,
          Mo.status.right(True{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(True{})), Spb.program.status(True{}), None{}),
          f, i, rs, d, tr, h)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +f => +i => +rs => +d => +tr => h =>
        Bu.case.book(w => Mo.Right(w, Some{ds}), n, ds,
          m => hs => hok => most => w => made => lim => Mo.right.prog(m, ds, hs, hok, ok(m, ds, hs, hok, s), most, w, made),
          no => Mo.status.right(False{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{}), Some{ds}),
          f, i, rs, d, tr, h)

# A book of 2^26 bytes, or without a program
# ------------------------------------------

def gives.none(-X: Type, ns: List<&2, Nat>, +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(None{}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match ns:
    case Nil{}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)
    case Con{_, _}:
      Wk.none.some(Sn.Session.Trace, X, tr, h)

def size.over(+a: U32, +c: U32, +l: Nat, +s: Nat, lt: {U32.is_lt(a, c) == True{} : Bool},
  many: {Nat.is_le(U32.to_nat(c), l) == True{} : Bool}, size: {Nat.is_le(l, s) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(a), s):
  Si.le.trans(1n+U32.to_nat(a), U32.to_nat(c), s, lt.to(U32.to_nat(a), U32.to_nat(c), Nm.lit.lt(a, c, lt)), Si.le.trans(U32.to_nat(c), l, s, many, size))

def big.size(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}) ->
  Li.Le(1n+U32.to_nat(4186111), Pg.Form.size.defs(ds)):
  size.over(4186111, 67108864, List.length(&2, Word(8n), p), Pg.Form.size.defs(ds), {==}, Rd.few.no(p, many), Rd.book.size(p, ds, read))

def some.none(-w: Mo.Bytes(), +m: Maybe<&2, List<&2, Word(8n)>>, a: {m == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, b: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, -X: Type) -> X:
  Wk.none.some(List<&2, Word(8n)>, X, w, (%b : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; a : {None{} == Some{w} : Maybe<&2, List<&2, Word(8n)>>}))

def holds.none(-w: Mo.Bytes()) -> Mo.Holds(w, None{}):
  +i => +rs => +ns => +tr => +m => +k => h => +big =>
    gives.none(Mo.Kept(w, i, rs, tr, m, k), ns, i, rs, tr, h)

def holds.large(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, +size: Li.Le(1n+U32.to_nat(4186111), Pg.Form.size.defs(ds))) -> Mo.Holds(w, Some{ds}):
  +i => +rs => +ns => +tr => +m => +k => h => +big =>
    Empty.absurd(Mo.Kept(w, i, rs, tr, m, k), none.fits.spirv(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, size, big))

def holds.many(-w: Mo.Bytes(), +p: Mo.Bytes(), r: Maybe<List<&2, Bk.Def>>, many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Holds(w, r):
  match r:
    case None{}:
      holds.none(w)
    case Some{+ds}:
      holds.large(w, ds, big.size(p, ds, g, many))

def none.there(+m: Maybe<&2, List<&2, Word(8n)>>, no: {m == None{} : Maybe<&2, List<&2, Word(8n)>>}, h: &u: List<&2, Word(8n)> -> {m == Some{u} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  (u, e) = h
  some.none(u, m, e, no, Empty)

def quick.size(+ds: List<&2, Bk.Def>, no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>},
  few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool}) -> Empty:
  none.there(Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()), no, Spb.program.plain(ds, few))

def quick.of(-X: Type, +s: Nat, +a: Nat, t: Li.Le(s, a) | Li.Le(1n+a, s), few: @h: {Nat.is_le(s, a) == True{} : Bool} -> Empty, large: @+h: Li.Le(1n+a, s) -> X) -> X:
  match t:
    case Inl{h}:
      Empty.absurd(X, few(h))
    case Inr{+h}:
      large(h)

def holds.quick(-w: Mo.Bytes(), +ds: List<&2, Bk.Def>, no: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), Sb.Locals.most()) == None{} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Holds(w, Some{ds}):
  quick.of(Mo.Holds(w, Some{ds}), Pg.Form.size.defs(ds), U32.to_nat(4186111), Ar.total(Pg.Form.size.defs(ds), U32.to_nat(4186111)), quick.size(ds, no), h => holds.large(w, ds, h))

def source.bytes.bodies(+c: Rp.Source, +most: U32, +w: Mo.Bytes(),
  h: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Ls.Bodies.bytes(Ls.Source.bodies(c), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  h

def cap.few() -> {Bool.pick(U32, U32.is_lt(Sb.Locals.few(), 16777216), Sb.Locals.few(), 16777215) == 65536 : U32}:
  {==}

def bytes.top.le.few(+bs: List<&2, Cd.Body>, +w: Mo.Bytes(),
  h: {Ls.Bodies.bytes(bs, Sb.Locals.few()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(65536)) == True{} : Bool}:
  %cap.few() : {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(_)) == True{} : Bool}
  bytes.top.le(bs, Sb.Locals.few(), w, h)

def frames.fit.few(+c: Rp.Source, +ds: List<&2, Bk.Def>, +most: U32, +w: Mo.Bytes(),
  +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  efew: {most == Sb.Locals.few() : U32}, +m: Word(64n), +l: Nat,
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  +made2 : {Ls.Source.bytes(c, Sb.Locals.few()) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} =
    (%efew : {Ls.Source.bytes(c, _) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; made)
  +htop = bytes.top.le.few(Ls.Source.bodies(c), w, source.bytes.bodies(c, Sb.Locals.few(), w, made2))
  Si.le.trans(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))),
    257n, Ls.Pages(m), frames.pages.few(Lk.Bodies.top(Ls.Source.bodies(c), 8n), htop),
    pages.ge_few(ds, l, m, big))

def frames.fit.plain.go(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  ez: {n == 0n : Nat}, +m: Word(64n), +l: Nat,
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  @+hok: Pr.Homes.are_ok(n, ds, hs) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  %Equal.sym(Nat, n, 0n, ez) :
    @+hok: Pr.Homes.are_ok(_, ds, hs) ->
    {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(_, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}
  +hok => Spb.program.plain.frames(ds, hs, hok, l, m, big)

def frames.fit.plain(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  ez: {n == 0n : Nat}, +m: Word(64n), +l: Nat,
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  frames.fit.plain.go(n, ds, hs, ez, m, l, big, hs.ok)

# Frames fit for both cases of Book.build (Locals.few or plain n == 0)
def frames.fit.case(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +most: U32, +w: Mo.Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  lim: {most == Sb.Locals.few() : U32} | {n == 0n : Nat},
  +m: Word(64n), +l: Nat,
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), l)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  match lim:
    case Inl{efew}:
      frames.fit.few(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), ds, most, w, made, efew, m, l, big)
    case Inr{ez}:
      frames.fit.plain(n, ds, hs, hs.ok, ez, m, l, big)

# No other failure, enough memory, in the subset
# ----------------------------------------------

def fine.none(-w: Mo.Bytes()) -> Mo.Fine(w, None{}):
  +i => +rs => +ns => +tr => +m => +k => h =>
    gives.none(Mo.Kinds(w, i, rs, tr, m, k), ns, i, rs, tr, h)

def fine.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) ->
  Mo.Fine(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => +k => h =>
        Bu.case.big(w => Mo.Fine(w, r0), n, r0,
          Mo.status.fine(Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{}), r0),
          i, rs, ns, tr, m, k, h)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => +k => h =>
        Bu.case.none(w => Mo.Fine(w, None{}), n, fine.none(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(True{}))), i, rs, ns, tr, m, k, h)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => +k => h =>
        Bu.case.book(w => Mo.Fine(w, Some{ds}), n, ds,
          m0 => hs => hok => most => w => made => lim => Mo.fine.prog(m0, ds, hs, hok, ok(m0, ds, hs, hok, s), most, w, made),
          no => Mo.status.fine(Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{}), Some{ds}),
          i, rs, ns, tr, m, k, h)

def holds.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) ->
  Mo.Holds(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      +i => +rs => +ns => +tr => +m => +k => h => +big => holds.many(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, False{}, n, r0), p, r0, e, g, i, rs, ns, tr, m, k, h, big)
    case True{} None{}:
      +i => +rs => +ns => +tr => +m => +k => h => +big => holds.none(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, True{}, n, None{}), i, rs, ns, tr, m, k, h, big)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +i => +rs => +ns => +tr => +m => +k => h => +big =>
        Bu.case.book(w => Mo.Holds(w, Some{ds}), n, ds,
          m0 => hs => hok => most => w => made => lim =>
            Mo.holds.prog(m0, ds, hs, hok, ok(m0, ds, hs, hok, s), most, w, made,
              m1 => l1 => b1 => frames.fit.case(m0, ds, hs, hok, most, w, made, lim, m1, l1, b1)),
          no => holds.quick(Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), ds, no),
          i, rs, ns, tr, m, k, h, big)

def inside.prog.of(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +most: U32, +w: Mo.Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(p), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  safe: @+i: Mo.Bytes() -> @+rs: List<&2, Mo.Bytes()> -> Fs.Safe(p, i, rs)) -> Mo.Inside(w):
  Mo.inside.of(Ss.Prog.source(p), most, w, made, Mo.valid(p, ok),
    i => rs => m => f0 => oks => Ss.a_run_is_never_wrong(p, ok, i, rs, safe(i, rs), f0, Ls.Pages(m), Mo.pages.fit(m), oks))

def inside.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Mo.Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Mo.Inside(w):
  inside.prog.of(Pr.Book.prog(n, ds, hs), ok, most, w, made, i => rs => Pr.prog.safe(n, ds, hs, hs.ok, i, rs))

def inside.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) ->
  Mo.Inside(Sb.Bytes.build.of(Lk.Box{}, Bd.Own{}, few, n, r)):
  match few r:
    case False{} r0:
      +f => +i => +rs => +d =>
        Bu.case.big(w => Mo.Inside(w), n, r0,
          Mo.status.inside(False{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{})),
          f, i, rs, d)
    case True{} None{}:
      +f => +i => +rs => +d =>
        Bu.case.none(w => Mo.Inside(w), n,
          Mo.status.inside(True{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(True{})), Spb.program.status(True{})),
          f, i, rs, d)
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      +f => +i => +rs => +d =>
        Bu.case.book(w => Mo.Inside(w), n, ds,
          m0 => hs => hok => most => w => made => lim => inside.prog(m0, ds, hs, hok, ok(m0, ds, hs, hok, s), most, w, made),
          no => Mo.status.inside(False{}, Sb.Locals.few(), Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(False{})), Spb.program.status(False{})),
          f, i, rs, d)

# The law
# -------

def big.as(-a: Nat, -b: Nat, -y1: Nat, -y2: Nat, ea: {a == b : Nat}, ey: {y1 == y2 : Nat},
  h: {Nat.is_le(a, y1) == True{} : Bool}) -> {Nat.is_le(b, y2) == True{} : Bool}:
  %ea : {Nat.is_le(_, y2) == True{} : Bool}
  %ey : {Nat.is_le(a, _) == True{} : Bool}
  h

def mem.eq(+m: Word(64n)) -> {Sv.Spirv.memory(m) == Nat.mul(65536n, Ls.Pages(m)) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.mul(65536n, x), Nat.min(Word.to_nat(64n, m), 65535n), Ls.Pages(m), {==})

def need.eq(+p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>) ->
  {Sp.Spirv.need(p, i, rs, ns) ==
   Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), 16777216n), Nat.mul(960n, Pg.Program.size.of(Bk.Book.read(p)))) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(960n, Pg.Program.size.of(Bk.Book.read(p)))),
    Sn.Session.need(p, i, rs, ns),
    Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), 16777216n),
    Equal.cong(Nat, Nat, y => Nat.add(y, 16777216n),
      Nat.mul(64n, Nat.add(Pg.Program.size(p), Sn.Session.largest(p, i, rs, ns))),
      Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), {==}))

def right(+n: Nat, +p: Mo.Bytes()) -> Mo.Right(Sb.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Right(_, Bk.Book.read(p))
  right.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def fine(+n: Nat, +p: Mo.Bytes()) -> Mo.Fine(Sb.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Fine(_, Bk.Book.read(p))
  fine.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def holds(+n: Nat, +p: Mo.Bytes()) -> Mo.Holds(Sb.Bytes.build(n, p), Bk.Book.read(p)):
  %Bu.form.build(n, p) : Mo.Holds(_, Bk.Book.read(p))
  holds.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def inside(+n: Nat, +p: Mo.Bytes()) -> Mo.Inside(Sb.Bytes.build(n, p)):
  %Bu.form.build(n, p) : Mo.Inside(_)
  inside.of(n, p, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==})

def gives.is(+p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>, -t: Maybe<&2, Sn.Session.Trace>,
  h: {Sn.Session.gives(p, i, rs, ns) == t : Maybe<&2, Sn.Session.Trace>}) ->
  {Sn.Session.gives.of(Bk.Book.read(p), ns, i, rs) == t : Maybe<&2, Sn.Session.Trace>}:
  h

def Size.pages(s: Sp.Size) -> Word(64n):
  match s:
    case Sp.Size{m, _}:
      m

def Size.groups(s: Sp.Size) -> Word(16n):
  match s:
    case Sp.Size{_, k}:
      k

# the size of a driver says its pages and its groups
def size.pages(+d: Sv.Spirv.Driver, -m: Word(64n), -k: Word(16n), e: {Sp.Size.of(d) == Sp.Size{m, k} : Sp.Size}) -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)}:
  match d:
    case Sv.Spirv.Driver{+a, +gs, +ok, +ts, +g, +o}:
      Equal.cong(Sp.Size, Word(64n), s => Size.pages(s), Sp.Size{a, g}, Sp.Size{m, k}, e)

def size.groups(+d: Sv.Spirv.Driver, -m: Word(64n), -k: Word(16n), e: {Sp.Size.of(d) == Sp.Size{m, k} : Sp.Size}) -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)}:
  match d:
    case Sv.Spirv.Driver{+a, +gs, +ok, +ts, +g, +o}:
      Equal.cong(Sp.Size, Word(16n), s => Size.groups(s), Sp.Size{a, g}, Sp.Size{m, k}, e)

def limit(-o: Oc.Outcome, +tr: Sn.Session.Trace, h: Mo.Outcomes(o, tr)) -> Either<{o == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(o) == True{} : Bool}>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Equal.cong(Oc.Outcome, Bool, u => Sp.Outcome.is_limit(u), o, Oc.Outcome.out_of_memory{}, e)}
    case Inr{Inr{e}}:
      Inr{Equal.cong(Oc.Outcome, Bool, u => Sp.Outcome.is_limit(u), o, Oc.Outcome.refused{}, e)}

# w: the module; m and k: the pages and the groups of the driver
def fine.to(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Mo.Outcomes(Sv.Spirv.run(f, w, i, rs, d), tr)>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{m, k} : Sp.Size} ->
    Either<{Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(Sv.Spirv.run(f, w, i, rs, d)) == True{} : Bool}>>:
  (+f, g) = h
  (f, +d => of => (+o = of; limit(Sv.Spirv.run(f, w, i, rs, d), tr, g(d, size.pages(d, m, k, o), size.groups(d, m, k, o)))))

def fine.size(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, m: Sp.Size,
  e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} ->
    Either<{Sv.Spirv.run(f, Sb.Bytes.build(n, p), i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Sp.Outcome.is_limit(Sv.Spirv.run(f, Sb.Bytes.build(n, p), i, rs, d)) == True{} : Bool}>>:
  match m:
    case Sp.Size{+m0, +k}:
      fine.to(Sb.Bytes.build(n, p), i, rs, tr, m0, k, fine(n, p, i, rs, ns, tr, m0, k, gives.is(p, i, rs, ns, Some{tr}, e)))

def holds.to(+w: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> @open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == Sp.Size{m, k} : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +d => of => open => (+o = of; g(d, size.pages(d, m, k, o), size.groups(d, m, k, o), open)))

def holds.size(+n: Nat, +p: Mo.Bytes(), +i: Mo.Bytes(), +rs: List<&2, Mo.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, m: Sp.Size,
  e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  big: {Sp.Size.is_enough(p, i, rs, ns, m) == True{} : Bool}) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sp.Size.of(d) == m : Sp.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
    {Sv.Spirv.run(f, Sb.Bytes.build(n, p), i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  match m:
    case Sp.Size{+m0, +k}:
      holds.to(Sb.Bytes.build(n, p), i, rs, tr, m0, k, holds(n, p, i, rs, ns, tr, m0, k, gives.is(p, i, rs, ns, Some{tr}, e),
        big.as(Sp.Spirv.need(p, i, rs, ns),
          Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Bk.Book.read(p)), Sn.Session.largest.of(Bk.Book.read(p), ns, i, rs))), 16777216n), Nat.mul(960n, Pg.Program.size.of(Bk.Book.read(p)))),
          Sv.Spirv.memory(m0), Nat.mul(65536n, Ls.Pages(m0)), need.eq(p, i, rs, ns), mem.eq(m0), big)))

def Sp.right(n, p):
  (+f => +i => +rs => +d => +tr => e => right(n, p, f, i, rs, d, tr, e),
    (+i => +rs => +ns => +tr => +m => e => fine.size(n, p, i, rs, ns, tr, m, e),
      (+i => +rs => +ns => +tr => +m => e => big => holds.size(n, p, i, rs, ns, tr, m, e, big),
        +f => +i => +rs => +d => inside(n, p, f, i, rs, d))))
