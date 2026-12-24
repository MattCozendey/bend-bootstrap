# Facts about X86: instruction fetching and decoding for Object/impl.bend
# =======================================================================
#
# Provides:
#   1. Mem.fetch prefix extraction (ExecAt + BytesAt -> Mem.fetch == bs ++ tail)
#   2. Symbolic 32-bit and 64-bit immediate / displacement decoding (Ob.Four)
#   3. Bit-level 4-bit register, REX, ModRM, and SIB decoding (symbolic registers)
#   4. Decode theorems for every x86-64 instruction emitted by Object/impl.bend

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../shared/bytes.bend as By
import ../../Object/impl.bend as Ob
import ../wasm/kit.bend as K
import ../wasm/word.bend as W
import ../wasm/half.bend as H
import ./word.bend as X
import ./mem.bend as M
import ./elf_num.bend as EN

def Bs() -> Data:
  List<&2, Word(8n)>

# Fetch prefix extraction
# -----------------------

def ExecAt(n: Nat, +vs: List<&2, XM.Vma>, +rip: Word(64n)) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      ({XM.Vmas.can(vs, rip, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) &
        ExecAt(p, vs, Word.add(64n, rip, XW.U64.one()))

def BytesAt(bs: Bs(), +m: XM.Bytes, +rip: Word(64n)) -> Type:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      ({XM.Bytes.get(m, rip) == b : Word(8n)}) &
        BytesAt(rest, m, Word.add(64n, rip, XW.U64.one()))

def fetch.go.prefix(bs: Bs(), +r: Nat, +vs: List<&2, XM.Vma>, +m: XM.Bytes, +rip: Word(64n),
  hex: ExecAt(List.length(&2, Word(8n), bs), vs, rip),
  hbs: BytesAt(bs, m, rip)) ->
  {XM.Mem.fetch.go(Nat.add(List.length(&2, Word(8n), bs), r), vs, m, rip) ==
   List.append(&2, Word(8n), bs, XM.Mem.fetch.go(r, vs, m, M.add.nat(List.length(&2, Word(8n), bs), rip))) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (hcan, hex_rest) = hex
      (hget, hbs_rest) = hbs
      +r1 = Word.add(64n, rip, XW.U64.one())
      +n = List.length(&2, Word(8n), rest)
      %Equal.sym(Bool, XM.Vmas.can(vs, rip, XW.U64.one(), False{}, False{}, True{}), True{}, hcan) :
        {XM.Mem.fetch.if(_, XM.Bytes.get(m, rip), u => XM.Mem.fetch.go(Nat.add(n, r), vs, m, r1)) ==
         Con{b, List.append(&2, Word(8n), rest, XM.Mem.fetch.go(r, vs, m, M.add.nat(n, r1)))} : Bs()}
      %Equal.sym(Word(8n), XM.Bytes.get(m, rip), b, hget) :
        {Con{_, XM.Mem.fetch.go(Nat.add(n, r), vs, m, r1)} ==
         Con{b, List.append(&2, Word(8n), rest, XM.Mem.fetch.go(r, vs, m, M.add.nat(n, r1)))} : Bs()}
      Equal.cong(Bs(), Bs(), xs => Con{b, xs},
        XM.Mem.fetch.go(Nat.add(n, r), vs, m, r1),
        List.append(&2, Word(8n), rest, XM.Mem.fetch.go(r, vs, m, M.add.nat(n, r1))),
        fetch.go.prefix(rest, r, vs, m, r1, hex_rest, hbs_rest))

def fetch.prefix(+bs: Bs(), +r: Nat, +vs: List<&2, XM.Vma>, +m: XM.Bytes, +next: Word(64n), +rip: Word(64n),
  e15: {Nat.add(List.length(&2, Word(8n), bs), r) == 15n : Nat},
  hex: ExecAt(List.length(&2, Word(8n), bs), vs, rip),
  hbs: BytesAt(bs, m, rip)) ->
  {XM.Mem.fetch(XM.Mem{vs, m, next}, rip) ==
   List.append(&2, Word(8n), bs, XM.Mem.fetch.go(r, vs, m, M.add.nat(List.length(&2, Word(8n), bs), rip))) : Bs()}:
  %e15 : {XM.Mem.fetch.go(_, vs, m, rip) == List.append(&2, Word(8n), bs, XM.Mem.fetch.go(r, vs, m, M.add.nat(List.length(&2, Word(8n), bs), rip))) : Bs()}
  fetch.go.prefix(bs, r, vs, m, rip, hex, hbs)

def bytes_at.l(xs: Bs(), +ys: Bs(), +m: XM.Bytes, +rip: Word(64n), h: BytesAt(List.append(&2, Word(8n), xs, ys), m, rip)) ->
  BytesAt(xs, m, rip):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (hb, hr) = h
      (hb, bytes_at.l(rest, ys, m, Word.add(64n, rip, XW.U64.one()), hr))

def bytes_at.r(xs: Bs(), +ys: Bs(), +m: XM.Bytes, +rip: Word(64n), h: BytesAt(List.append(&2, Word(8n), xs, ys), m, rip)) ->
  BytesAt(ys, m, M.add.nat(List.length(&2, Word(8n), xs), rip)):
  match xs:
    case Nil{}:
      h
    case Con{_, +rest}:
      (_, hr) = h
      bytes_at.r(rest, ys, m, Word.add(64n, rip, XW.U64.one()), hr)

def exec_at.l(a: Nat, +b: Nat, +vs: List<&2, XM.Vma>, +rip: Word(64n), h: ExecAt(Nat.add(a, b), vs, rip)) ->
  ExecAt(a, vs, rip):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      (hc, hr) = h
      (hc, exec_at.l(p, b, vs, Word.add(64n, rip, XW.U64.one()), hr))

def exec_at.r(a: Nat, +b: Nat, +vs: List<&2, XM.Vma>, +rip: Word(64n), h: ExecAt(Nat.add(a, b), vs, rip)) ->
  ExecAt(b, vs, M.add.nat(a, rip)):
  match a:
    case 0n:
      h
    case 1n+p:
      (_, hr) = h
      exec_at.r(p, b, vs, Word.add(64n, rip, XW.U64.one()), hr)

# Immediate / displacement readers on Ob.Four
# -------------------------------------------

def of_bytes4.four(u: U32) ->
  {XW.U64.of_bytes4(Sd.Byte.from_u32(u), Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(U32.shrn(u, 16n)), Sd.Byte.from_u32(U32.shrn(u, 24n))) == H.bits(u) : Word(32n)}:
  match u:
    case U32{+w}:
      X.w32_of_u32.bits(w)

def read.u32.four(+u: U32, +tail: Bs()) ->
  {XD.Read.u32(Ob.Four(u, tail)) == Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(u)), 4n, tail}} : Maybe<&2, XD.ImmRes>}:
  Equal.cong(Word(32n), Maybe<&2, XD.ImmRes>,
    w => Some{XD.ImmRes{Sd.Word.pad(32n, 32n, w), 4n, tail}},
    XW.U64.of_bytes4(Sd.Byte.from_u32(u), Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(U32.shrn(u, 16n)), Sd.Byte.from_u32(U32.shrn(u, 24n))),
    H.bits(u), of_bytes4.four(u))

def read.imm32.four(+u: U32, +tail: Bs()) ->
  {XD.Read.imm32(Ob.Four(u, tail)) == Some{XD.ImmRes{XW.U64.sext32(H.bits(u)), 4n, tail}} : Maybe<&2, XD.ImmRes>}:
  Equal.cong(Word(32n), Maybe<&2, XD.ImmRes>,
    w => Some{XD.ImmRes{XW.U64.sext32(w), 4n, tail}},
    XW.U64.of_bytes4(Sd.Byte.from_u32(u), Sd.Byte.from_u32(U32.shrn(u, 8n)), Sd.Byte.from_u32(U32.shrn(u, 16n)), Sd.Byte.from_u32(U32.shrn(u, 24n))),
    H.bits(u), of_bytes4.four(u))

def read.imm64.four(+lo: U32, +hi: U32, +tail: Bs()) ->
  {XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))) == Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}} : Maybe<&2, XD.ImmRes>}:
  +b_lo = XW.U64.of_bytes4(Sd.Byte.from_u32(lo), Sd.Byte.from_u32(U32.shrn(lo, 8n)), Sd.Byte.from_u32(U32.shrn(lo, 16n)), Sd.Byte.from_u32(U32.shrn(lo, 24n)))
  +b_hi = XW.U64.of_bytes4(Sd.Byte.from_u32(hi), Sd.Byte.from_u32(U32.shrn(hi, 8n)), Sd.Byte.from_u32(U32.shrn(hi, 16n)), Sd.Byte.from_u32(U32.shrn(hi, 24n)))
  %Equal.sym(Word(32n), b_lo, H.bits(lo), of_bytes4.four(lo)) :
    {Some{XD.ImmRes{W.cat(32n, 32n, _, b_hi), 8n, tail}} == Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}} : Maybe<&2, XD.ImmRes>}
  Equal.cong(Word(32n), Maybe<&2, XD.ImmRes>,
    w => Some{XD.ImmRes{W.cat(32n, 32n, H.bits(lo), w), 8n, tail}},
    b_hi, H.bits(hi), of_bytes4.four(hi))

# 4-bit register decomposition (r < 16)
# -------------------------------------

def Reg4(b0: Bool, b1: Bool, b2: Bool, b3: Bool) -> U32:
  U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, Word.zero(28n)}}}}}

def lt1.zero.c(c: Cmp, +p: Nat, b: Bool, +t: Word(1n+p),
  et: {Word.cmp(1n+p, t, Word.zero(1n+p)) == c : Cmp},
  hc: {Cmp.is_ge(Word.cmp(1n+p, t, Word.zero(1n+p))) == True{} : Bool},
  h: {Word.cmp.fin(b, True{}, Word.cmp(1n+p, t, Word.zero(1n+p))) == LT{} : Cmp}) ->
  {WCon{b, t} == Word.zero(2n+p) : Word(2n+p)}:
  match c b:
    case LT{} False{}:
      K.ff({WCon{False{}, t} == Word.zero(2n+p) : Word(2n+p)}, (%et : {Cmp.is_ge(_) == True{} : Bool}; hc))
    case EQ{} False{}:
      Equal.cong(Word(1n+p), Word(2n+p), z => WCon{False{}, z}, t, Word.zero(1n+p),
        W.eq.word(1n+p, t, Word.zero(1n+p), et))
    case GT{} False{}:
      K.ff({WCon{False{}, t} == Word.zero(2n+p) : Word(2n+p)},
        Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, (%et : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}; h)))
    case LT{} True{}:
      K.ff({WCon{True{}, t} == Word.zero(2n+p) : Word(2n+p)}, (%et : {Cmp.is_ge(_) == True{} : Bool}; hc))
    case EQ{} True{}:
      K.ff({WCon{True{}, t} == Word.zero(2n+p) : Word(2n+p)},
        Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), EQ{}, LT{}, (%et : {Word.cmp.fin(True{}, True{}, _) == LT{} : Cmp}; h)))
    case GT{} True{}:
      K.ff({WCon{True{}, t} == Word.zero(2n+p) : Word(2n+p)},
        Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, (%et : {Word.cmp.fin(True{}, True{}, _) == LT{} : Cmp}; h)))

def lt1.zero(k: Nat, w: Word(1n+k), h: {Word.cmp(1n+k, w, WCon{True{}, Word.zero(k)}) == LT{} : Cmp}) ->
  {w == Word.zero(1n+k) : Word(1n+k)}:
  match k w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      K.ff({WCon{True{}, WNil{}} == Word.zero(1n) : Word(1n)}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h))
    case 1n++p WCon{+b, +t}:
      lt1.zero.c(Word.cmp(1n+p, t, Word.zero(1n+p)), p, b, t, {==}, EN.cmp.ge.zero(1n+p, t), h)

def seq.lt.l(a: Cmp, b: Cmp, hge: {Cmp.is_ge(b) == True{} : Bool}, hlt: {Cmp.is_lt(W.seq(a, b)) == True{} : Bool}) ->
  {a == LT{} : Cmp}:
  match a b:
    case LT{} _:
      {==}
    case EQ{} LT{}:
      K.ff({EQ{} == LT{} : Cmp}, hge)
    case EQ{} EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, hlt)
    case EQ{} GT{}:
      K.ff({EQ{} == LT{} : Cmp}, hlt)
    case GT{} _:
      K.ff({GT{} == LT{} : Cmp}, hlt)

def reg.high.zero(+w: Word(32n), h: {Cmp.is_lt(Word.cmp(32n, w, H.bits(16))) == True{} : Bool}) ->
  {Sd.Word.high(4n, 28n, w) == Word.zero(28n) : Word(28n)}:
  +lo = Sd.Word.low(4n, 28n, w)
  +hi = Sd.Word.high(4n, 28n, w)
  +hcat = {(%Equal.sym(Word(32n), W.cat(4n, 28n, lo, hi), w, W.cat.eta(4n, 28n, w)) :
      {Cmp.is_lt(Word.cmp(32n, _, W.cat(4n, 28n, Word.zero(4n), WCon{True{}, Word.zero(27n)}))) == True{} : Bool};
    h) : {Cmp.is_lt(Word.cmp(32n, W.cat(4n, 28n, lo, hi), W.cat(4n, 28n, Word.zero(4n), WCon{True{}, Word.zero(27n)}))) == True{} : Bool}}
  +hseq = {(%W.cmp.cat(4n, 28n, lo, Word.zero(4n), hi, WCon{True{}, Word.zero(27n)}) : {Cmp.is_lt(_) == True{} : Bool}; hcat) :
    {Cmp.is_lt(W.seq(Word.cmp(28n, hi, WCon{True{}, Word.zero(27n)}), Word.cmp(4n, lo, Word.zero(4n)))) == True{} : Bool}}
  lt1.zero(27n, hi, seq.lt.l(Word.cmp(28n, hi, WCon{True{}, Word.zero(27n)}), Word.cmp(4n, lo, Word.zero(4n)), EN.cmp.ge.zero(4n, lo), hseq))

def reg.elim(P: U32 -> Type, r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool},
  f: @b0:Bool -> @b1:Bool -> @b2:Bool -> @b3:Bool -> P(Reg4(b0, b1, b2, b3))) -> P(r):
  match r:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, +hi}}}}}:
      +eh = reg.high.zero(WCon{b0, WCon{b1, WCon{b2, WCon{b3, hi}}}}, hr)
      %Equal.sym(Word(28n), hi, Word.zero(28n), eh) : P(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, _}}}}})
      f(b0, b1, b2, b3)

def reg2.elim(P: U32 -> U32 -> Type, r1: U32, r2: U32,
  h1: {U32.is_lt(r1, 16) == True{} : Bool}, h2: {U32.is_lt(r2, 16) == True{} : Bool},
  f: @a0:Bool -> @a1:Bool -> @a2:Bool -> @a3:Bool -> @b0:Bool -> @b1:Bool -> @b2:Bool -> @b3:Bool -> P(Reg4(a0, a1, a2, a3), Reg4(b0, b1, b2, b3))) -> P(r1, r2):
  match r1 r2:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, +ha}}}}} U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, +hb}}}}}:
      +ea = reg.high.zero(WCon{a0, WCon{a1, WCon{a2, WCon{a3, ha}}}}, h1)
      +eb = reg.high.zero(WCon{b0, WCon{b1, WCon{b2, WCon{b3, hb}}}}, h2)
      %Equal.sym(Word(28n), ha, Word.zero(28n), ea) : P(U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, _}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, hb}}}}})
      %Equal.sym(Word(28n), hb, Word.zero(28n), eb) : P(Reg4(a0, a1, a2, a3), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, _}}}}})
      f(a0, a1, a2, a3, b0, b1, b2, b3)

# Symbolic ModRM(3, src, dst) decode (ZERO case splits on low 3 bits!)
# --------------------------------------------------------------------

def or.false.r(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def and.true.r(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def and.false.r(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def add.rex.bit(b0: Bool, b1: Bool, b2: Bool, b3: Bool) ->
  {U32.add(XD.Rex.bit(b3), U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}) == Reg4(b0, b1, b2, b3) : U32}:
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: {==}
    case True{} False{} False{} False{}: {==}
    case False{} True{} False{} False{}: {==}
    case True{} True{} False{} False{}: {==}
    case False{} False{} True{} False{}: {==}
    case True{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: {==}
    case True{} True{} True{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case True{} False{} False{} True{}: {==}
    case False{} True{} False{} True{}: {==}
    case True{} True{} False{} True{}: {==}
    case False{} False{} True{} True{}: {==}
    case True{} False{} True{} True{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} True{} True{} True{}: {==}

def and7.reg3(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool) ->
  {U32.and(Reg4(b0, b1, b2, b3), 7) == Reg4(b0, b1, b2, False{}) : U32}:
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, and.true.r(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, False{}), Word.zero(28n)}}}}} == Reg4(b0, b1, b2, False{}) : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, and.true.r(b1)) :
    {U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, False{}), Word.zero(28n)}}}}} == Reg4(b0, b1, b2, False{}) : U32}
  %Equal.sym(Bool, Bool.and(b2, True{}), b2, and.true.r(b2)) :
    {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, False{}), Word.zero(28n)}}}}} == Reg4(b0, b1, b2, False{}) : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, and.false.r(b3)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, Word.zero(28n)}}}}} == Reg4(b0, b1, b2, False{}) : U32}
  {==}

def modrm3.bits(+r0: Bool, +r1: Bool, +r2: Bool, +r3: Bool, +d0: Bool, +d1: Bool, +d2: Bool, +d3: Bool) ->
  {Ob.ModRM(3, Reg4(r0, r1, r2, r3), Reg4(d0, d1, d2, d3)) ==
   U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}:
  %Equal.sym(U32, U32.and(Reg4(r0, r1, r2, r3), 7), Reg4(r0, r1, r2, False{}), and7.reg3(r0, r1, r2, r3)) :
    {U32.or(U32.shln(3, 6n), U32.or(U32.shln(_, 3n), U32.and(Reg4(d0, d1, d2, d3), 7))) ==
     U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(U32, U32.and(Reg4(d0, d1, d2, d3), 7), Reg4(d0, d1, d2, False{}), and7.reg3(d0, d1, d2, d3)) :
    {U32.or(U32.shln(3, 6n), U32.or(U32.shln(Reg4(r0, r1, r2, False{}), 3n), _)) ==
     U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r0, False{}), r0, or.false.r(r0)) :
    {U32{WCon{d0, WCon{d1, WCon{d2, WCon{_, WCon{Bool.or(r1, False{}), WCon{Bool.or(r2, False{}), WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r1, False{}), r1, or.false.r(r1)) :
    {U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{_, WCon{Bool.or(r2, False{}), WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r2, False{}), r2, or.false.r(r2)) :
    {U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{_, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  {==}

def and7.byte(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {U32.and(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}), 7) ==
   U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, and.true.r(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, and.true.r(b1)) :
    {U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, True{}), b2, and.true.r(b2)) :
    {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, and.false.r(b3)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, and.false.r(b4)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, False{}), False{}, and.false.r(b5)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, and.false.r(b6)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, and.false.r(b7)) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, Word.zero(24n)}}}}}}}}} == U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}} : U32}
  {==}

def shr3.and7.byte(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) ->
  {U32.and(U32.shrn(Sd.Byte.to_u32(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}), 3n), 7) ==
   U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b3, True{}), b3, and.true.r(b3)) :
    {U32{WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(27n)}}}}}} == U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, True{}), b4, and.true.r(b4)) :
    {U32{WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(27n)}}}}}} == U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, True{}), b5, and.true.r(b5)) :
    {U32{WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), Word.zero(27n)}}}}}} == U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, and.false.r(b6)) :
    {U32{WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, False{}), Word.zero(27n)}}}}}} == U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, and.false.r(b7)) :
    {U32{WCon{b3, WCon{b4, WCon{b5, WCon{False{}, WCon{_, Word.zero(27n)}}}}}} == U32{WCon{b3, WCon{b4, WCon{b5, Word.zero(29n)}}}} : U32}
  {==}

def modrm.decode.go(+rr: Bool, +rx: Bool, +rb: Bool, +md: U32, +reg_low: U32, +rm_low: U32, +rest: Bs()) -> Maybe<&2, XD.ModrmRes>:
  +reg = U32.add(XD.Rex.bit(rr), reg_low)
  +rm = U32.add(XD.Rex.bit(rb), rm_low)
  XD.If.maybe(~XD.ModrmRes, U32.is_eq(md, 3),
    u => Some{XD.ModrmRes{reg, XS.Op.reg{rm}, 1n, rest}},
    u => XD.If.maybe(~XD.ModrmRes, U32.is_eq(rm_low, 4),
      u => XD.Modrm.sib(reg, md, rx, rb, rest),
      u => XD.If.maybe(~XD.ModrmRes, Bool.and(U32.is_eq(md, 0), U32.is_eq(rm_low, 5)),
        u => XD.Modrm.rip.of(reg, XD.Read.imm32(rest)),
        u => XD.Modrm.disp(reg, Some{rm}, None{}, 1, 1n, md, rest))))

def modrm.decode.bits(has: Bool, w: Bool, +rr: Bool, +rx: Bool, +rb: Bool,
  +d0: Bool, +d1: Bool, +d2: Bool, +r0: Bool, +r1: Bool, +r2: Bool, +m0: Bool, +m1: Bool, +rest: Bs()) ->
  {XD.Modrm.decode(XD.Rex{has, w, rr, rx, rb},
     Con{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{m0, WCon{m1, WNil{}}}}}}}}}, rest}) ==
   modrm.decode.go(rr, rx, rb, U32{WCon{m0, WCon{m1, Word.zero(30n)}}},
     U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}},
     U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}}, rest) : Maybe<&2, XD.ModrmRes>}:
  %Equal.sym(U32,
    U32.and(U32.shrn(Sd.Byte.to_u32(WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{m0, WCon{m1, WNil{}}}}}}}}}), 3n), 7),
    U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}},
    shr3.and7.byte(d0, d1, d2, r0, r1, r2, m0, m1)) :
    {modrm.decode.go(rr, rx, rb, U32{WCon{m0, WCon{m1, Word.zero(30n)}}}, _,
       U32.and(Sd.Byte.to_u32(WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{m0, WCon{m1, WNil{}}}}}}}}}), 7), rest) ==
     modrm.decode.go(rr, rx, rb, U32{WCon{m0, WCon{m1, Word.zero(30n)}}},
       U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}},
       U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}}, rest) : Maybe<&2, XD.ModrmRes>}
  %Equal.sym(U32,
    U32.and(Sd.Byte.to_u32(WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{m0, WCon{m1, WNil{}}}}}}}}}), 7),
    U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}},
    and7.byte(d0, d1, d2, r0, r1, r2, m0, m1)) :
    {modrm.decode.go(rr, rx, rb, U32{WCon{m0, WCon{m1, Word.zero(30n)}}},
       U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, _, rest) ==
     modrm.decode.go(rr, rx, rb, U32{WCon{m0, WCon{m1, Word.zero(30n)}}},
       U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}},
       U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}}, rest) : Maybe<&2, XD.ModrmRes>}
  {==}

def modrm3.decode(has: Bool, w: Bool, x: Bool,
  +r0: Bool, +r1: Bool, +r2: Bool, +r3: Bool,
  +d0: Bool, +d1: Bool, +d2: Bool, +d3: Bool, +tail: Bs()) ->
  {XD.Modrm.decode(XD.Rex{has, w, r3, x, d3}, By.Put(Ob.ModRM(3, Reg4(r0, r1, r2, r3), Reg4(d0, d1, d2, d3)), tail)) ==
   Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.reg{Reg4(d0, d1, d2, d3)}, 1n, tail}} : Maybe<&2, XD.ModrmRes>}:
  %Equal.sym(U32, Ob.ModRM(3, Reg4(r0, r1, r2, r3), Reg4(d0, d1, d2, d3)),
    U32{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, Word.zero(24n)}}}}}}}}},
    modrm3.bits(r0, r1, r2, r3, d0, d1, d2, d3)) :
    {XD.Modrm.decode(XD.Rex{has, w, r3, x, d3}, By.Put(_, tail)) ==
     Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.reg{Reg4(d0, d1, d2, d3)}, 1n, tail}} : Maybe<&2, XD.ModrmRes>}
  %Equal.sym(Maybe<&2, XD.ModrmRes>,
    XD.Modrm.decode(XD.Rex{has, w, r3, x, d3}, Con{WCon{d0, WCon{d1, WCon{d2, WCon{r0, WCon{r1, WCon{r2, WCon{True{}, WCon{True{}, WNil{}}}}}}}}}, tail}),
    modrm.decode.go(r3, x, d3, 3, U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}}, tail),
    modrm.decode.bits(has, w, r3, x, d3, d0, d1, d2, r0, r1, r2, True{}, True{}, tail)) :
    {_ == Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.reg{Reg4(d0, d1, d2, d3)}, 1n, tail}} : Maybe<&2, XD.ModrmRes>}
  %Equal.sym(U32, U32.add(XD.Rex.bit(r3), U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}), Reg4(r0, r1, r2, r3), add.rex.bit(r0, r1, r2, r3)) :
    {Some{XD.ModrmRes{_, XS.Op.reg{U32.add(XD.Rex.bit(d3), U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}})}, 1n, tail}} ==
     Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.reg{Reg4(d0, d1, d2, d3)}, 1n, tail}} : Maybe<&2, XD.ModrmRes>}
  Equal.cong(U32, Maybe<&2, XD.ModrmRes>,
    z => Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.reg{z}, 1n, tail}},
    U32.add(XD.Rex.bit(d3), U32{WCon{d0, WCon{d1, WCon{d2, Word.zero(29n)}}}}), Reg4(d0, d1, d2, d3), add.rex.bit(d0, d1, d2, d3))

def Rex.w(rex: XD.Rex) -> Bool:
  match rex:
    case XD.Rex{_, w, _, _, _}:
      w

# 1. X.rr64 (op in {1=add, 9=or, 33=and, 41=sub, 49=xor, 57=cmp, 133=test, 137=mov})
# ----------------------------------------------------------------------------------

def decode.rr64.alu.go(+op: U32, +aop: XS.AluOp,
  hop: @pre:Nat -> @rex:XD.Rex -> @bs:Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))),
    By.Put(op, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, s3), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      +rx = {XD.Rex{True{}, True{}, False{}, False{}, False{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, False{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w64{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      +rx = {XD.Rex{True{}, True{}, False{}, False{}, True{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, True{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w64{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      +rx = {XD.Rex{True{}, True{}, True{}, False{}, False{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, False{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w64{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, True{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      +rx = {XD.Rex{True{}, True{}, True{}, False{}, True{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, True{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w64{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, True{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.rr64.alu(+op: U32, +aop: XS.AluOp,
  hop: @pre:Nat -> @rex:XD.Rex -> @bs:Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), By.Put(op, By.Put(Ob.ModRM(3, src, dst), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 0, Ob.Reg.hi(d)), By.Put(op, By.Put(Ob.ModRM(3, s, d), tail)))) ==
    Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w64{}, XS.Op.reg{d}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.rr64.alu.go(op, aop, hop, d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.rr64.mov.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))),
    By.Put(137, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, s3), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, True{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, s0, s1, s2, True{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.rr64.mov(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), By.Put(137, By.Put(Ob.ModRM(3, src, dst), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 0, Ob.Reg.hi(d)), By.Put(137, By.Put(Ob.ModRM(3, s, d), tail)))) ==
    Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{d}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.rr64.mov.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

# 2. X.rr32 (with optional REX prefix)
# ------------------------------------

def Rex.opt.put(+r: U32, +x: U32, +b: U32, +bs: Bs()) -> Bs():
  +v = Ob.Rex(0, r, x, b)
  Bool.pick(Bs(), U32.is_eq(v, 64), bs, By.Put(v, bs))

def Rex.opt.len(+r: U32, +x: U32, +b: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(Ob.Rex(0, r, x, b), 64), 0n, 1n)

def decode.rr32.alu.go(+op: U32, +aop: XS.AluOp,
  hop: @pre:Nat -> @rex:XD.Rex -> @bs:Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  +d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)),
    By.Put(op, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, s3), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 2n),
     XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      +rx = XD.Rex.none()
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, False{})), tail)
      %Equal.sym(Bool, Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)), False{}, hnr) :
        {XD.If.maybe(~XD.Decoded, _,
          u => XD.Decode.after_rex(XD.Rex{True{}, XD.Bit.test(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 8), XD.Bit.test(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 4), XD.Bit.test(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 2), XD.Bit.test(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 1)}, mb),
          u => XD.Decode.op(1n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb)) ==
         Some{XD.Decoded{2n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(1n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(1n, aop, XS.Width.w32{}, rx, mb), hop(1n, rx, mb)) :
        {_ == Some{XD.Decoded{2n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(False{}, False{}, False{}, s0, s1, s2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(1n, l, XS.Instr.alu{aop, XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{2n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      +rx = {XD.Rex{True{}, False{}, False{}, False{}, True{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, True{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w32{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      +rx = {XD.Rex{True{}, False{}, True{}, False{}, False{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, False{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w32{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, True{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      +rx = {XD.Rex{True{}, False{}, True{}, False{}, True{}} : XD.Rex}
      +mb = By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, True{})), tail)
      %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.op(2n, rx, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), mb), XD.Decode.alu_rm_r(2n, aop, XS.Width.w32{}, rx, mb), hop(2n, rx, mb)) :
        {_ == Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(rx, mb), Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, True{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.alu{aop, XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.rr32.alu(+op: U32, +aop: XS.AluOp,
  hop: @pre:Nat -> @rex:XD.Rex -> @bs:Bs() ->
    {XD.Decode.op(pre, rex, Sd.Byte.to_u32(Sd.Byte.from_u32(op)), bs) == XD.Decode.alu_rm_r(pre, aop, XD.Rex.width(Rex.w(rex)), rex, bs) : Maybe<&2, XD.Decoded>},
  +hnr: {Bool.and(U32.is_ge(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 64), U32.is_le(Sd.Byte.to_u32(Sd.Byte.from_u32(op)), 79)) == False{} : Bool},
  +dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), By.Put(op, By.Put(Ob.ModRM(3, src, dst), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n), XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{dst}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(s), 0, Ob.Reg.hi(d), By.Put(op, By.Put(Ob.ModRM(3, s, d), tail)))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(s), 0, Ob.Reg.hi(d)), 2n), XS.Instr.alu{aop, XS.Width.w32{}, XS.Op.reg{d}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.rr32.alu.go(op, aop, hop, hnr, d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.rr32.mov.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)),
    By.Put(137, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, s3), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 2n),
     XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex.none(), By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(False{}, False{}, False{}, s0, s1, s2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(1n, l, XS.Instr.mov{XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{2n, XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, False{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, True{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(s0, s1, s2, True{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, s0, s1, s2, True{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w32{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{3n, XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.rr32.mov(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), By.Put(137, By.Put(Ob.ModRM(3, src, dst), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), 2n), XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{dst}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(s), 0, Ob.Reg.hi(d), By.Put(137, By.Put(Ob.ModRM(3, s, d), tail)))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(s), 0, Ob.Reg.hi(d)), 2n), XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{d}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.rr32.mov.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

# 3. X.movsxd, X.imul64, X.imul32, X.cmove, X.setcc, X.div64, X.shift64, X.shift32
# --------------------------------------------------------------------------------

def decode.movsxd.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3))),
    By.Put(99, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, d3), Reg4(s0, s1, s2, s3)), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.movsxd{Reg4(d0, d1, d2, d3), XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.movsxd{reg, rm})) ==
         Some{XD.Decoded{3n, XS.Instr.movsxd{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.movsxd{reg, rm})) ==
         Some{XD.Decoded{3n, XS.Instr.movsxd{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.movsxd{reg, rm})) ==
         Some{XD.Decoded{3n, XS.Instr.movsxd{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.movsxd{reg, rm})) ==
         Some{XD.Decoded{3n, XS.Instr.movsxd{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.movsxd(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), By.Put(99, By.Put(Ob.ModRM(3, dst, src), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.movsxd{dst, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), 0, Ob.Reg.hi(s)), By.Put(99, By.Put(Ob.ModRM(3, d, s), tail)))) ==
    Some{XD.Decoded{3n, XS.Instr.movsxd{d, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.movsxd.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.imul64.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3))),
    By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, d3), Reg4(s0, s1, s2, s3)), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, Reg4(d0, d1, d2, d3), XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w64{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w64{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w64{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w64{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.imul64(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, dst, src), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, dst, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), 0, Ob.Reg.hi(s)), By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, d, s), tail))))) ==
    Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w64{}, d, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.imul64.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.imul32.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3)),
    By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, d3), Reg4(s0, s1, s2, s3)), tail))))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3))), 3n),
     XS.Instr.imul2{XS.Width.w32{}, Reg4(d0, d1, d2, d3), XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex.none(), By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(False{}, False{}, False{}, d0, d1, d2, False{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(2n, l, XS.Instr.imul2{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{3n, XS.Instr.imul2{XS.Width.w32{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, d0, d1, d2, False{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w32{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, d0, d1, d2, True{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w32{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, d0, d1, d2, True{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.imul2{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.imul2{XS.Width.w32{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.imul32(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, dst, src), tail))))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), 3n), XS.Instr.imul2{XS.Width.w32{}, dst, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(Rex.opt.put(Ob.Reg.hi(d), 0, Ob.Reg.hi(s), By.Put(15, By.Put(175, By.Put(Ob.ModRM(3, d, s), tail))))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(Ob.Reg.hi(d), 0, Ob.Reg.hi(s)), 3n), XS.Instr.imul2{XS.Width.w32{}, d, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.imul32.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.cmove.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3))),
    By.Put(15, By.Put(68, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, d3), Reg4(s0, s1, s2, s3)), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, Reg4(d0, d1, d2, d3), XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3 s3:
    case False{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.cmov{XW.Cond.e{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, False{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.cmov{XW.Cond.e{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.cmov{XW.Cond.e{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, d0, d1, d2, True{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.cmov{XW.Cond.e{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.cmove(+dst: U32, +src: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), By.Put(15, By.Put(68, By.Put(Ob.ModRM(3, dst, src), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, dst, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg2.elim(d => s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), 0, Ob.Reg.hi(s)), By.Put(15, By.Put(68, By.Put(Ob.ModRM(3, d, s), tail))))) ==
    Some{XD.Decoded{4n, XS.Instr.cmov{XW.Cond.e{}, d, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    dst, src, hd, hs, d0 => d1 => d2 => d3 => s0 => s1 => s2 => s3 =>
      decode.cmove.go(d0, d1, d2, d3, s0, s1, s2, s3, tail))

def decode.movzx8.r11.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, 1), By.Put(15, By.Put(182, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, d3), 3), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.movzx8{XS.Width.w32{}, Reg4(d0, d1, d2, d3), XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  match d3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, False{}), Reg4(True{}, True{}, False{}, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.reg{11}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, d0, d1, d2, False{}, True{}, True{}, False{}, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.movzx8{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.movzx8{XS.Width.w32{}, Reg4(d0, d1, d2, False{}), XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(d0, d1, d2, True{}), Reg4(True{}, True{}, False{}, True{})), tail)),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.reg{11}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, d0, d1, d2, True{}, True{}, True{}, False{}, True{}, tail)) :
        {XD.With.modrm.of(_, reg => op => l => rs => XD.Finish.ok(3n, l, XS.Instr.movzx8{XS.Width.w32{}, reg, op})) ==
         Some{XD.Decoded{4n, XS.Instr.movzx8{XS.Width.w32{}, Reg4(d0, d1, d2, True{}), XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.movzx8.r11(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1), By.Put(15, By.Put(182, By.Put(Ob.ModRM(3, dst, 3), tail))))) ==
   Some{XD.Decoded{4n, XS.Instr.movzx8{XS.Width.w32{}, dst, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => {XD.Decode.bytes(By.Put(Ob.Rex(0, Ob.Reg.hi(d), 0, 1), By.Put(15, By.Put(182, By.Put(Ob.ModRM(3, d, 3), tail))))) ==
    Some{XD.Decoded{4n, XS.Instr.movzx8{XS.Width.w32{}, d, XS.Op.reg{11}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.movzx8.r11.go(d0, d1, d2, d3, tail))

def decode.div64.go(+s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(Reg4(s0, s1, s2, s3))), By.Put(247, By.Put(Ob.ModRM(3, 6, Reg4(s0, s1, s2, s3)), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.div{False{}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match s3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, 6, Reg4(s0, s1, s2, False{})), tail)),
        Some{XD.ModrmRes{6, XS.Op.reg{Reg4(s0, s1, s2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, False{}, True{}, True{}, False{}, s0, s1, s2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Decode.f7.ext(2n, U32.and(reg, 7), rm, l)) ==
         Some{XD.Decoded{3n, XS.Instr.div{False{}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, 6, Reg4(s0, s1, s2, True{})), tail)),
        Some{XD.ModrmRes{6, XS.Op.reg{Reg4(s0, s1, s2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, False{}, True{}, True{}, False{}, s0, s1, s2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Decode.f7.ext(2n, U32.and(reg, 7), rm, l)) ==
         Some{XD.Decoded{3n, XS.Instr.div{False{}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.div64(+src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(src)), By.Put(247, By.Put(Ob.ModRM(3, 6, src), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.div{False{}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(s => {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(s)), By.Put(247, By.Put(Ob.ModRM(3, 6, s), tail)))) ==
    Some{XD.Decoded{3n, XS.Instr.div{False{}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    src, hs, s0 => s1 => s2 => s3 => decode.div64.go(s0, s1, s2, s3, tail))

def decode.shift64.go(+e0: Bool, +e1: Bool, +e2: Bool, +sop: XS.ShiftOp,
  he: {XD.Shift.of(Reg4(e0, e1, e2, False{})) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), By.Put(211, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, d3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(e0, e1, e2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, e0, e1, e2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(U32.and(reg, 7)), s0 => XD.Finish.ok(2n, l, XS.Instr.shift_cl{XS.Width.w64{}, s0, rm}))) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(U32, U32.and(Reg4(e0, e1, e2, False{}), 7), Reg4(e0, e1, e2, False{}), and7.reg3(e0, e1, e2, False{})) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(_), s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w64{}, s0, XS.Op.reg{Reg4(d0, d1, d2, False{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XS.ShiftOp>, XD.Shift.of(Reg4(e0, e1, e2, False{})), Some{sop}, he) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, _, s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w64{}, s0, XS.Op.reg{Reg4(d0, d1, d2, False{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(e0, e1, e2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, True{}, False{}, e0, e1, e2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(U32.and(reg, 7)), s0 => XD.Finish.ok(2n, l, XS.Instr.shift_cl{XS.Width.w64{}, s0, rm}))) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(U32, U32.and(Reg4(e0, e1, e2, False{}), 7), Reg4(e0, e1, e2, False{}), and7.reg3(e0, e1, e2, False{})) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(_), s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w64{}, s0, XS.Op.reg{Reg4(d0, d1, d2, True{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XS.ShiftOp>, XD.Shift.of(Reg4(e0, e1, e2, False{})), Some{sop}, he) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, _, s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w64{}, s0, XS.Op.reg{Reg4(d0, d1, d2, True{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.shift64(+ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), By.Put(211, By.Put(Ob.ModRM(3, ext, dst), tail)))) ==
   Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{dst}}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(U32, ext, Reg4(e0, e1, e2, False{}), ee) :
    {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), By.Put(211, By.Put(Ob.ModRM(3, _, dst), tail)))) ==
     Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{dst}}}} : Maybe<&2, XD.Decoded>}
  +he0 = {(%ee : {XD.Shift.of(_) == Some{sop} : Maybe<&2, XS.ShiftOp>}; he) :
    {XD.Shift.of(Reg4(e0, e1, e2, False{})) == Some{sop} : Maybe<&2, XS.ShiftOp>}}
  reg.elim(d => {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(d)), By.Put(211, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), d), tail)))) ==
    Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w64{}, sop, XS.Op.reg{d}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.shift64.go(e0, e1, e2, sop, he0, d0, d1, d2, d3, tail))

def decode.shift32.go(+e0: Bool, +e1: Bool, +e2: Bool, +sop: XS.ShiftOp,
  he: {XD.Shift.of(Reg4(e0, e1, e2, False{})) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), By.Put(211, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, d3)), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 2n), XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, d3)}}}} : Maybe<&2, XD.Decoded>}:
  match d3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex.none(), By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, False{})), tail)),
        Some{XD.ModrmRes{Reg4(e0, e1, e2, False{}), XS.Op.reg{Reg4(d0, d1, d2, False{})}, 1n, tail}},
        modrm3.decode(False{}, False{}, False{}, e0, e1, e2, False{}, d0, d1, d2, False{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(U32.and(reg, 7)), s0 => XD.Finish.ok(1n, l, XS.Instr.shift_cl{XS.Width.w32{}, s0, rm}))) ==
         Some{XD.Decoded{2n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(U32, U32.and(Reg4(e0, e1, e2, False{}), 7), Reg4(e0, e1, e2, False{}), and7.reg3(e0, e1, e2, False{})) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(_), s0 => XD.Finish.ok(1n, 1n, XS.Instr.shift_cl{XS.Width.w32{}, s0, XS.Op.reg{Reg4(d0, d1, d2, False{})}})) ==
         Some{XD.Decoded{2n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XS.ShiftOp>, XD.Shift.of(Reg4(e0, e1, e2, False{})), Some{sop}, he) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, _, s0 => XD.Finish.ok(1n, 1n, XS.Instr.shift_cl{XS.Width.w32{}, s0, XS.Op.reg{Reg4(d0, d1, d2, False{})}})) ==
         Some{XD.Decoded{2n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, False{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), Reg4(d0, d1, d2, True{})), tail)),
        Some{XD.ModrmRes{Reg4(e0, e1, e2, False{}), XS.Op.reg{Reg4(d0, d1, d2, True{})}, 1n, tail}},
        modrm3.decode(True{}, False{}, False{}, e0, e1, e2, False{}, d0, d1, d2, True{}, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(U32.and(reg, 7)), s0 => XD.Finish.ok(2n, l, XS.Instr.shift_cl{XS.Width.w32{}, s0, rm}))) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(U32, U32.and(Reg4(e0, e1, e2, False{}), 7), Reg4(e0, e1, e2, False{}), and7.reg3(e0, e1, e2, False{})) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, XD.Shift.of(_), s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w32{}, s0, XS.Op.reg{Reg4(d0, d1, d2, True{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XS.ShiftOp>, XD.Shift.of(Reg4(e0, e1, e2, False{})), Some{sop}, he) :
        {Maybe.bind(&2, XS.ShiftOp, XD.Decoded, _, s0 => XD.Finish.ok(2n, 1n, XS.Instr.shift_cl{XS.Width.w32{}, s0, XS.Op.reg{Reg4(d0, d1, d2, True{})}})) ==
         Some{XD.Decoded{3n, XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{Reg4(d0, d1, d2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.shift32(+ext: U32, +sop: XS.ShiftOp, he: {XD.Shift.of(ext) == Some{sop} : Maybe<&2, XS.ShiftOp>},
  +e0: Bool, +e1: Bool, +e2: Bool, +ee: {ext == Reg4(e0, e1, e2, False{}) : U32},
  +dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(dst), By.Put(211, By.Put(Ob.ModRM(3, ext, dst), tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n), XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{dst}}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(U32, ext, Reg4(e0, e1, e2, False{}), ee) :
    {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(dst), By.Put(211, By.Put(Ob.ModRM(3, _, dst), tail)))) ==
     Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 2n), XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{dst}}}} : Maybe<&2, XD.Decoded>}
  +he0 = {(%ee : {XD.Shift.of(_) == Some{sop} : Maybe<&2, XS.ShiftOp>}; he) :
    {XD.Shift.of(Reg4(e0, e1, e2, False{})) == Some{sop} : Maybe<&2, XS.ShiftOp>}}
  reg.elim(d => {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(d), By.Put(211, By.Put(Ob.ModRM(3, Reg4(e0, e1, e2, False{}), d), tail)))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(d)), 2n), XS.Instr.shift_cl{XS.Width.w32{}, sop, XS.Op.reg{d}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.shift32.go(e0, e1, e2, sop, he0, d0, d1, d2, d3, tail))

# 4. X.imm32, X.imm64, X.push, X.pop (register encoded in opcode low 3 bits)
# --------------------------------------------------------------------------

def decode.imm32.go(d0: Bool, d1: Bool, d2: Bool, d3: Bool, +lo: U32, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), By.Put(U32.add(184, Ob.Reg.lo(Reg4(d0, d1, d2, d3))), Ob.Four(lo, tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 5n), XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}:
  match d0 d1 d2 d3:
    case False{} False{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{1}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{1}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{2}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{2}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{3}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{3}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{4}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{4}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{5}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{5}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{6}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{6}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{7}, v})) ==
         Some{XD.Decoded{5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{7}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{8}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{8}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{9}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{9}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{11}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{11}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{12}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{12}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{13}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{13}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{14}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{14}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.u32(Ob.Four(lo, tail)), Some{XD.ImmRes{Sd.Word.pad(32n, 32n, H.bits(lo)), 4n, tail}}, read.u32.four(lo, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{15}, v})) ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{15}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.imm32(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +lo: U32, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(dst), By.Put(U32.add(184, Ob.Reg.lo(dst)), Ob.Four(lo, tail)))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(dst)), 5n), XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{dst}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(d), By.Put(U32.add(184, Ob.Reg.lo(d)), Ob.Four(lo, tail)))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(d)), 5n), XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{d}, Sd.Word.pad(32n, 32n, H.bits(lo))}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.imm32.go(d0, d1, d2, d3, lo, tail))

def decode.imm64.go(d0: Bool, d1: Bool, d2: Bool, d3: Bool, +lo: U32, +hi: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), By.Put(U32.add(184, Ob.Reg.lo(Reg4(d0, d1, d2, d3))), Ob.Four(lo, Ob.Four(hi, tail))))) ==
   Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}:
  match d0 d1 d2 d3:
    case False{} False{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{0}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{0}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{1}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{1}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{2}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{2}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} False{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{3}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{3}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{4}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{4}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{5}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{5}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{6}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{6}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} True{} False{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{7}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{7}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{8}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{8}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{9}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{9}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{10}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{10}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} False{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{11}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{11}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} False{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{12}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{12}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} False{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{13}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{13}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case False{} True{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{14}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{14}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{} True{} True{} True{}:
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm64(Ob.Four(lo, Ob.Four(hi, tail))), Some{XD.ImmRes{H.W64(hi, lo), 8n, tail}}, read.imm64.four(lo, hi, tail)) :
        {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{15}, v})) ==
         Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{15}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.imm64(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +lo: U32, +hi: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), By.Put(U32.add(184, Ob.Reg.lo(dst)), Ob.Four(lo, Ob.Four(hi, tail))))) ==
   Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{dst}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(d)), By.Put(U32.add(184, Ob.Reg.lo(d)), Ob.Four(lo, Ob.Four(hi, tail))))) ==
    Some{XD.Decoded{10n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{d}, H.W64(hi, lo)}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.imm64.go(d0, d1, d2, d3, lo, hi, tail))

def decode.push.go(d0: Bool, d1: Bool, d2: Bool, d3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), By.Put(U32.add(80, Ob.Reg.lo(Reg4(d0, d1, d2, d3))), tail))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 1n), XS.Instr.push{Reg4(d0, d1, d2, d3)}}} : Maybe<&2, XD.Decoded>}:
  match d0 d1 d2 d3:
    case False{} False{} False{} False{}: {==}
    case True{} False{} False{} False{}: {==}
    case False{} True{} False{} False{}: {==}
    case True{} True{} False{} False{}: {==}
    case False{} False{} True{} False{}: {==}
    case True{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: {==}
    case True{} True{} True{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case True{} False{} False{} True{}: {==}
    case False{} True{} False{} True{}: {==}
    case True{} True{} False{} True{}: {==}
    case False{} False{} True{} True{}: {==}
    case True{} False{} True{} True{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} True{} True{} True{}: {==}

def decode.push(+r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(r), By.Put(U32.add(80, Ob.Reg.lo(r)), tail))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n), XS.Instr.push{r}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(x => {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(x), By.Put(U32.add(80, Ob.Reg.lo(x)), tail))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(x)), 1n), XS.Instr.push{x}}} : Maybe<&2, XD.Decoded>},
    r, hr, d0 => d1 => d2 => d3 => decode.push.go(d0, d1, d2, d3, tail))

def decode.pop.go(d0: Bool, d1: Bool, d2: Bool, d3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), By.Put(U32.add(88, Ob.Reg.lo(Reg4(d0, d1, d2, d3))), tail))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(Reg4(d0, d1, d2, d3))), 1n), XS.Instr.pop{Reg4(d0, d1, d2, d3)}}} : Maybe<&2, XD.Decoded>}:
  match d0 d1 d2 d3:
    case False{} False{} False{} False{}: {==}
    case True{} False{} False{} False{}: {==}
    case False{} True{} False{} False{}: {==}
    case True{} True{} False{} False{}: {==}
    case False{} False{} True{} False{}: {==}
    case True{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: {==}
    case True{} True{} True{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case True{} False{} False{} True{}: {==}
    case False{} True{} False{} True{}: {==}
    case True{} True{} False{} True{}: {==}
    case False{} False{} True{} True{}: {==}
    case True{} False{} True{} True{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} True{} True{} True{}: {==}

def decode.pop(+r: U32, hr: {U32.is_lt(r, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(r), By.Put(U32.add(88, Ob.Reg.lo(r)), tail))) ==
   Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(r)), 1n), XS.Instr.pop{r}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(x => {XD.Decode.bytes(Rex.opt.put(0, 0, Ob.Reg.hi(x), By.Put(U32.add(88, Ob.Reg.lo(x)), tail))) ==
    Some{XD.Decoded{Nat.add(Rex.opt.len(0, 0, Ob.Reg.hi(x)), 1n), XS.Instr.pop{x}}} : Maybe<&2, XD.Decoded>},
    r, hr, d0 => d1 => d2 => d3 => decode.pop.go(d0, d1, d2, d3, tail))

# 5. Base+disp32 load/store (rbp=5 and r15=15) & indexed load/store (r12/r13 + r11 + disp32)
# ------------------------------------------------------------------------------------------

def modrm2.bits(+r0: Bool, +r1: Bool, +r2: Bool, +r3: Bool, +b1: Bool, +b3: Bool) ->
  {Ob.ModRM(2, Reg4(r0, r1, r2, r3), Reg4(True{}, b1, True{}, b3)) ==
   U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}:
  %Equal.sym(U32, U32.and(Reg4(r0, r1, r2, r3), 7), Reg4(r0, r1, r2, False{}), and7.reg3(r0, r1, r2, r3)) :
    {U32.or(U32.shln(2, 6n), U32.or(U32.shln(_, 3n), U32.and(Reg4(True{}, b1, True{}, b3), 7))) ==
     U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(U32, U32.and(Reg4(True{}, b1, True{}, b3), 7), Reg4(True{}, b1, True{}, False{}), and7.reg3(True{}, b1, True{}, b3)) :
    {U32.or(U32.shln(2, 6n), U32.or(U32.shln(Reg4(r0, r1, r2, False{}), 3n), _)) ==
     U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r0, False{}), r0, or.false.r(r0)) :
    {U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{_, WCon{Bool.or(r1, False{}), WCon{Bool.or(r2, False{}), WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r1, False{}), r1, or.false.r(r1)) :
    {U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{_, WCon{Bool.or(r2, False{}), WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(r2, False{}), r2, or.false.r(r2)) :
    {U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{_, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{True{}, WCon{b1, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}} : U32}
  {==}

def modrm2.base.decode(+r0: Bool, +r1: Bool, +r2: Bool, +r3: Bool, b1: Bool, b3: Bool, +disp: U32, +tail: Bs()) ->
  {XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, b3}, By.Put(Ob.ModRM(2, Reg4(r0, r1, r2, r3), Reg4(True{}, b1, True{}, b3)), Ob.Four(disp, tail))) ==
   Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{Reg4(True{}, b1, True{}, b3)}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}:
  match b1 b3:
    case False{} False{}:
      %Equal.sym(U32, Ob.ModRM(2, Reg4(r0, r1, r2, r3), 5),
        U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}},
        modrm2.bits(r0, r1, r2, r3, False{}, False{})) :
        {XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, False{}}, By.Put(_, Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, False{}}, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, Ob.Four(disp, tail)}),
        modrm.decode.go(r3, False{}, False{}, 2, U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, 5, Ob.Four(disp, tail)),
        modrm.decode.bits(True{}, True{}, r3, False{}, False{}, True{}, False{}, True{}, r0, r1, r2, False{}, True{}, Ob.Four(disp, tail))) :
        {_ == Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(U32, U32.add(XD.Rex.bit(r3), U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}), Reg4(r0, r1, r2, r3), add.rex.bit(r0, r1, r2, r3)) :
        {XD.Modrm.with_disp(_, Some{5}, None{}, 1, 1n, XD.Read.imm32(Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
        {XD.Modrm.with_disp(Reg4(r0, r1, r2, r3), Some{5}, None{}, 1, 1n, _) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      {==}
    case True{} True{}:
      %Equal.sym(U32, Ob.ModRM(2, Reg4(r0, r1, r2, r3), 15),
        U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}},
        modrm2.bits(r0, r1, r2, r3, True{}, True{})) :
        {XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, True{}}, By.Put(_, Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, True{}}, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, Ob.Four(disp, tail)}),
        modrm.decode.go(r3, False{}, True{}, 2, U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, 7, Ob.Four(disp, tail)),
        modrm.decode.bits(True{}, True{}, r3, False{}, True{}, True{}, True{}, True{}, r0, r1, r2, False{}, True{}, Ob.Four(disp, tail))) :
        {_ == Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(U32, U32.add(XD.Rex.bit(r3), U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}), Reg4(r0, r1, r2, r3), add.rex.bit(r0, r1, r2, r3)) :
        {XD.Modrm.with_disp(_, Some{15}, None{}, 1, 1n, XD.Read.imm32(Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
        {XD.Modrm.with_disp(Reg4(r0, r1, r2, r3), Some{15}, None{}, 1, 1n, _) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      {==}
    case False{} True{}:
      %Equal.sym(U32, Ob.ModRM(2, Reg4(r0, r1, r2, r3), 13),
        U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}},
        modrm2.bits(r0, r1, r2, r3, False{}, True{})) :
        {XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, True{}}, By.Put(_, Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{13}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, True{}}, Con{WCon{True{}, WCon{False{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, Ob.Four(disp, tail)}),
        modrm.decode.go(r3, False{}, True{}, 2, U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, 5, Ob.Four(disp, tail)),
        modrm.decode.bits(True{}, True{}, r3, False{}, True{}, True{}, False{}, True{}, r0, r1, r2, False{}, True{}, Ob.Four(disp, tail))) :
        {_ == Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{13}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(U32, U32.add(XD.Rex.bit(r3), U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}), Reg4(r0, r1, r2, r3), add.rex.bit(r0, r1, r2, r3)) :
        {XD.Modrm.with_disp(_, Some{13}, None{}, 1, 1n, XD.Read.imm32(Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{13}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
        {XD.Modrm.with_disp(Reg4(r0, r1, r2, r3), Some{13}, None{}, 1, 1n, _) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{13}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      {==}
    case True{} False{}:
      %Equal.sym(U32, Ob.ModRM(2, Reg4(r0, r1, r2, r3), 7),
        U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, Word.zero(24n)}}}}}}}}},
        modrm2.bits(r0, r1, r2, r3, True{}, False{})) :
        {XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, False{}}, By.Put(_, Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{7}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, r3, False{}, False{}}, Con{WCon{True{}, WCon{True{}, WCon{True{}, WCon{r0, WCon{r1, WCon{r2, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}, Ob.Four(disp, tail)}),
        modrm.decode.go(r3, False{}, False{}, 2, U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}, 7, Ob.Four(disp, tail)),
        modrm.decode.bits(True{}, True{}, r3, False{}, False{}, True{}, True{}, True{}, r0, r1, r2, False{}, True{}, Ob.Four(disp, tail))) :
        {_ == Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{7}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(U32, U32.add(XD.Rex.bit(r3), U32{WCon{r0, WCon{r1, WCon{r2, Word.zero(29n)}}}}), Reg4(r0, r1, r2, r3), add.rex.bit(r0, r1, r2, r3)) :
        {XD.Modrm.with_disp(_, Some{7}, None{}, 1, 1n, XD.Read.imm32(Ob.Four(disp, tail))) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{7}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
        {XD.Modrm.with_disp(Reg4(r0, r1, r2, r3), Some{7}, None{}, 1, 1n, _) ==
         Some{XD.ModrmRes{Reg4(r0, r1, r2, r3), XS.Op.mem{XS.Ea.mem{Some{7}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}} : Maybe<&2, XD.ModrmRes>}
      {==}

def decode.load_rbp.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, 0), By.Put(139, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, d3), 5), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}:
  match d3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, False{}), 5), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(d0, d1, d2, False{}, False{}, False{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{reg}, rm})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, True{}), 5), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(d0, d1, d2, True{}, False{}, False{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{reg}, rm})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.load_rbp(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), 0, 0), By.Put(139, By.Put(Ob.ModRM(2, dst, 5), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), 0, 0), By.Put(139, By.Put(Ob.ModRM(2, d, 5), Ob.Four(disp, tail))))) ==
    Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{d}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.load_rbp.go(d0, d1, d2, d3, disp, tail))

def decode.store_rbp.go(+s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, 0), By.Put(137, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, s3), 5), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match s3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}}, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, False{}), 5), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(s0, s1, s2, False{}, False{}, False{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}}, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, True{}), 5), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(s0, s1, s2, True{}, False{}, False{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.store_rbp(+disp: U32, +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 0, 0), By.Put(137, By.Put(Ob.ModRM(2, src, 5), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 0, 0), By.Put(137, By.Put(Ob.ModRM(2, s, 5), Ob.Four(disp, tail))))) ==
    Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    src, hs, s0 => s1 => s2 => s3 => decode.store_rbp.go(s0, s1, s2, s3, disp, tail))

def decode.load_r15.go(+d0: Bool, +d1: Bool, +d2: Bool, d3: Bool, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0, 1), By.Put(139, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, d3), 15), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}:
  match d3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, False{}), 15), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, False{}), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(d0, d1, d2, False{}, True{}, True{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{reg}, rm})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, False{})}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(2, Reg4(d0, d1, d2, True{}), 15), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(d0, d1, d2, True{}), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(d0, d1, d2, True{}, True{}, True{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{reg}, rm})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, True{})}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.load_r15(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), 0, 1), By.Put(139, By.Put(Ob.ModRM(2, dst, 15), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), 0, 1), By.Put(139, By.Put(Ob.ModRM(2, d, 15), Ob.Four(disp, tail))))) ==
    Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{d}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => decode.load_r15.go(d0, d1, d2, d3, disp, tail))

def decode.store_r15.go(+s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, +disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(s0, s1, s2, s3)), 0, 1), By.Put(137, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, s3), 15), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match s3:
    case False{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, True{}}, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, False{}), 15), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, False{}), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(s0, s1, s2, False{}, True{}, True{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, XD.ModrmRes>, XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, True{}}, By.Put(Ob.ModRM(2, Reg4(s0, s1, s2, True{}), 15), Ob.Four(disp, tail))),
        Some{XD.ModrmRes{Reg4(s0, s1, s2, True{}), XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, 5n, tail}},
        modrm2.base.decode(s0, s1, s2, True{}, True{}, True{}, disp, tail)) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      {==}

def decode.store_r15(+disp: U32, +src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 0, 1), By.Put(137, By.Put(Ob.ModRM(2, src, 15), Ob.Four(disp, tail))))) ==
   Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 0, 1), By.Put(137, By.Put(Ob.ModRM(2, s, 15), Ob.Four(disp, tail))))) ==
    Some{XD.Decoded{7n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    src, hs, s0 => s1 => s2 => s3 => decode.store_r15.go(s0, s1, s2, s3, disp, tail))

# Indexed load/store (r12/r13 + r11 + disp32)
def decode.load_idx.r12(+disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 1, 1, 1), By.Put(139, By.Put(Ob.ModRM(2, 11, 4), By.Put(Ob.Sib(0, 11, 12), Ob.Four(disp, tail)))))) ==
   Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
    {XD.With.modrm.of(XD.Modrm.with_disp(11, Some{12}, Some{11}, 1, 2n, _), reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{reg}, rm})) ==
     Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}}}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.store_idx.r12(+disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 1, 1), By.Put(137, By.Put(Ob.ModRM(2, 3, 4), By.Put(Ob.Sib(0, 11, 12), Ob.Four(disp, tail)))))) ==
   Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{3}}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
    {XD.With.modrm.of(XD.Modrm.with_disp(3, Some{12}, Some{11}, 1, 2n, _), reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
     Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{12}, Some{11}, 1, XW.U64.sext32(H.bits(disp))}}, XS.Op.reg{3}}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.load_idx.r13(+tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 1, 1, 1), By.Put(139, By.Put(Ob.ModRM(2, 11, 4), By.Put(Ob.Sib(0, 11, 13), Ob.Four(0, tail)))))) ==
   Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{11}, XS.Op.mem{XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}}}}} : Maybe<&2, XD.Decoded>}:
  {==}

def decode.store_idx.r13(+tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 1, 1), By.Put(137, By.Put(Ob.ModRM(2, 3, 4), By.Put(Ob.Sib(0, 11, 13), Ob.Four(0, tail)))))) ==
   Some{XD.Decoded{8n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{13}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{3}}}} : Maybe<&2, XD.Decoded>}:
  {==}

# 6. Far rbp load/store second instruction: mov dst, [rbp + dst + 0] / mov [rbp + tmp + 0], src
# ---------------------------------------------------------------------------------------------

def decode.load_rbp_far.go(d0: Bool, d1: Bool, d2: Bool, d3: Bool, hne: {U32.is_eq(Reg4(d0, d1, d2, d3), 4) == False{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(d0, d1, d2, d3)), Ob.Reg.hi(Reg4(d0, d1, d2, d3)), 0),
    By.Put(139, By.Put(Ob.ModRM(1, Reg4(d0, d1, d2, d3), 4), By.Put(Ob.Sib(0, Reg4(d0, d1, d2, d3), 5), By.Put(0, tail)))))) ==
   Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{Reg4(d0, d1, d2, d3)}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{Reg4(d0, d1, d2, d3)}, 1, XW.U64.zero()}}}}} : Maybe<&2, XD.Decoded>}:
  match d0 d1 d2 d3:
    case False{} False{} False{} False{}: {==}
    case True{} False{} False{} False{}: {==}
    case False{} True{} False{} False{}: {==}
    case True{} True{} False{} False{}: {==}
    case False{} False{} True{} False{}:
      K.ft({XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, 0), By.Put(139, By.Put(Ob.ModRM(1, 4, 4), By.Put(Ob.Sib(0, 4, 5), By.Put(0, tail)))))) ==
        Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{4}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{4}, 1, XW.U64.zero()}}}}} : Maybe<&2, XD.Decoded>}, hne)
    case True{} False{} True{} False{}: {==}
    case False{} True{} True{} False{}: {==}
    case True{} True{} True{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case True{} False{} False{} True{}: {==}
    case False{} True{} False{} True{}: {==}
    case True{} True{} False{} True{}: {==}
    case False{} False{} True{} True{}: {==}
    case True{} False{} True{} True{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} True{} True{} True{}: {==}

def decode.load_rbp_far(+dst: U32, hd: {U32.is_lt(dst, 16) == True{} : Bool}, hne: {U32.is_eq(dst, 4) == False{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0), By.Put(139, By.Put(Ob.ModRM(1, dst, 4), By.Put(Ob.Sib(0, dst, 5), By.Put(0, tail)))))) ==
   Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{dst}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{dst}, 1, XW.U64.zero()}}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(d => @h:{U32.is_eq(d, 4) == False{} : Bool} ->
    {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(d), Ob.Reg.hi(d), 0), By.Put(139, By.Put(Ob.ModRM(1, d, 4), By.Put(Ob.Sib(0, d, 5), By.Put(0, tail)))))) ==
     Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{d}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{d}, 1, XW.U64.zero()}}}}} : Maybe<&2, XD.Decoded>},
    dst, hd, d0 => d1 => d2 => d3 => h => decode.load_rbp_far.go(d0, d1, d2, d3, h, tail))(hne)

def modrm1.sib.bits(+s0: Bool, +s1: Bool, +s2: Bool, +s3: Bool) ->
  {Ob.ModRM(1, Reg4(s0, s1, s2, s3), 4) ==
   U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} : U32}:
  %Equal.sym(U32, U32.and(Reg4(s0, s1, s2, s3), 7), Reg4(s0, s1, s2, False{}), and7.reg3(s0, s1, s2, s3)) :
    {U32.or(U32.shln(1, 6n), U32.or(U32.shln(_, 3n), 4)) ==
     U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(s0, False{}), s0, or.false.r(s0)) :
    {U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{_, WCon{Bool.or(s1, False{}), WCon{Bool.or(s2, False{}), WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(s1, False{}), s1, or.false.r(s1)) :
    {U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{_, WCon{Bool.or(s2, False{}), WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(s2, False{}), s2, or.false.r(s2)) :
    {U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{_, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} ==
     U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}} : U32}
  {==}

def decode.store_rbp_far.tmp(+s0: Bool, +s1: Bool, +s2: Bool, s3: Bool, t3: Bool, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(Reg4(s0, s1, s2, s3)), Ob.Reg.hi(Reg4(True{}, True{}, False{}, t3)), 0),
    By.Put(137, By.Put(Ob.ModRM(1, Reg4(s0, s1, s2, s3), 4), By.Put(Ob.Sib(0, Reg4(True{}, True{}, False{}, t3), 5), By.Put(0, tail)))))) ==
   Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{Reg4(True{}, True{}, False{}, t3)}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, s3)}}}} : Maybe<&2, XD.Decoded>}:
  match s3 t3:
    case False{} False{}:
      %Equal.sym(U32, Ob.ModRM(1, Reg4(s0, s1, s2, False{}), 4),
        U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}},
        modrm1.sib.bits(s0, s1, s2, False{})) :
        {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 0, 0), By.Put(137, By.Put(_, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))))) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, False{}, False{}},
          Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail))}),
        modrm.decode.go(False{}, False{}, False{}, 1, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}, 4, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail))),
        modrm.decode.bits(True{}, True{}, False{}, False{}, False{}, False{}, False{}, True{}, s0, s1, s2, True{}, False{}, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      Equal.cong(U32, Maybe<&2, XD.Decoded>, z => Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{z}}}},
        U32.add(0, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}), Reg4(s0, s1, s2, False{}), add.rex.bit(s0, s1, s2, False{}))
    case False{} True{}:
      %Equal.sym(U32, Ob.ModRM(1, Reg4(s0, s1, s2, False{}), 4),
        U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}},
        modrm1.sib.bits(s0, s1, s2, False{})) :
        {XD.Decode.bytes(By.Put(Ob.Rex(1, 0, 1, 0), By.Put(137, By.Put(_, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))))) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, False{}, True{}, False{}},
          Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail))}),
        modrm.decode.go(False{}, True{}, False{}, 1, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}, 4, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail))),
        modrm.decode.bits(True{}, True{}, False{}, True{}, False{}, False{}, False{}, True{}, s0, s1, s2, True{}, False{}, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, False{})}}}} : Maybe<&2, XD.Decoded>}
      Equal.cong(U32, Maybe<&2, XD.Decoded>, z => Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{z}}}},
        U32.add(0, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}), Reg4(s0, s1, s2, False{}), add.rex.bit(s0, s1, s2, False{}))
    case True{} False{}:
      %Equal.sym(U32, Ob.ModRM(1, Reg4(s0, s1, s2, True{}), 4),
        U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}},
        modrm1.sib.bits(s0, s1, s2, True{})) :
        {XD.Decode.bytes(By.Put(Ob.Rex(1, 1, 0, 0), By.Put(137, By.Put(_, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))))) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, False{}, False{}},
          Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail))}),
        modrm.decode.go(True{}, False{}, False{}, 1, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}, 4, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail))),
        modrm.decode.bits(True{}, True{}, True{}, False{}, False{}, False{}, False{}, True{}, s0, s1, s2, True{}, False{}, By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      Equal.cong(U32, Maybe<&2, XD.Decoded>, z => Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{z}}}},
        U32.add(8, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}), Reg4(s0, s1, s2, True{}), add.rex.bit(s0, s1, s2, True{}))
    case True{} True{}:
      %Equal.sym(U32, Ob.ModRM(1, Reg4(s0, s1, s2, True{}), 4),
        U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, Word.zero(24n)}}}}}}}}},
        modrm1.sib.bits(s0, s1, s2, True{})) :
        {XD.Decode.bytes(By.Put(Ob.Rex(1, 1, 1, 0), By.Put(137, By.Put(_, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))))) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Maybe<&2, XD.ModrmRes>,
        XD.Modrm.decode(XD.Rex{True{}, True{}, True{}, True{}, False{}},
          Con{WCon{False{}, WCon{False{}, WCon{True{}, WCon{s0, WCon{s1, WCon{s2, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail))}),
        modrm.decode.go(True{}, True{}, False{}, 1, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}, 4, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail))),
        modrm.decode.bits(True{}, True{}, True{}, True{}, False{}, False{}, False{}, True{}, s0, s1, s2, True{}, False{}, By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))) :
        {XD.With.modrm.of(_, reg => rm => l => rs => XD.Finish.ok(2n, l, XS.Instr.mov{XS.Width.w64{}, rm, XS.Op.reg{reg}})) ==
         Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{Reg4(s0, s1, s2, True{})}}}} : Maybe<&2, XD.Decoded>}
      Equal.cong(U32, Maybe<&2, XD.Decoded>, z => Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{z}}}},
        U32.add(8, U32{WCon{s0, WCon{s1, WCon{s2, Word.zero(29n)}}}}), Reg4(s0, s1, s2, True{}), add.rex.bit(s0, s1, s2, True{}))

def decode.store_rbp_far.r11(+src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 1, 0), By.Put(137, By.Put(Ob.ModRM(1, src, 4), By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))))) ==
   Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 1, 0), By.Put(137, By.Put(Ob.ModRM(1, s, 4), By.Put(Ob.Sib(0, 11, 5), By.Put(0, tail)))))) ==
    Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{11}, 1, XW.U64.zero()}}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    src, hs, s0 => s1 => s2 => s3 => decode.store_rbp_far.tmp(s0, s1, s2, s3, True{}, tail))

def decode.store_rbp_far.rbx(+src: U32, hs: {U32.is_lt(src, 16) == True{} : Bool}, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(src), 0, 0), By.Put(137, By.Put(Ob.ModRM(1, src, 4), By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))))) ==
   Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}:
  reg.elim(s => {XD.Decode.bytes(By.Put(Ob.Rex(1, Ob.Reg.hi(s), 0, 0), By.Put(137, By.Put(Ob.ModRM(1, s, 4), By.Put(Ob.Sib(0, 3, 5), By.Put(0, tail)))))) ==
    Some{XD.Decoded{5n, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{5}, Some{3}, 1, XW.U64.zero()}}, XS.Op.reg{s}}}} : Maybe<&2, XD.Decoded>},
    src, hs, s0 => s1 => s2 => s3 => decode.store_rbp_far.tmp(s0, s1, s2, s3, False{}, tail))

# 7. Symbolic-immediate jumps, lea, sub rsp, cmp [r14+r11+8]
# ----------------------------------------------------------

def decode.jmp_rel32(+off: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(233, Ob.Four(off, tail))) ==
   Some{XD.Decoded{5n, XS.Instr.jmp_rel{XW.U64.sext32(H.bits(off))}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(off, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(off)), 4n, tail}}, read.imm32.four(off, tail)) :
    {XD.With.imm(1n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.jmp_rel{v})) ==
     Some{XD.Decoded{5n, XS.Instr.jmp_rel{XW.U64.sext32(H.bits(off))}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.je_rel32(+off: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Put(15, By.Put(132, Ob.Four(off, tail)))) ==
   Some{XD.Decoded{6n, XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext32(H.bits(off))}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(off, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(off)), 4n, tail}}, read.imm32.four(off, tail)) :
    {XD.With.imm(2n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.jcc_rel{XW.Cond.e{}, v})) ==
     Some{XD.Decoded{6n, XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext32(H.bits(off))}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.lea_rbp_rcx(+disp: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Puts([72, 141, 141], Ob.Four(disp, tail))) ==
   Some{XD.Decoded{7n, XS.Instr.lea{1, XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(disp, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(disp)), 4n, tail}}, read.imm32.four(disp, tail)) :
    {XD.With.modrm.of(XD.Modrm.with_disp(1, Some{5}, None{}, 1, 1n, _), reg => op => l => rs => XD.Decode.lea.op(2n, reg, op, l)) ==
     Some{XD.Decoded{7n, XS.Instr.lea{1, XS.Ea.mem{Some{5}, None{}, 1, XW.U64.sext32(H.bits(disp))}}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.sub_rsp_imm32(+imm: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Puts([72, 129, 236], Ob.Four(imm, tail))) ==
   Some{XD.Decoded{7n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, XW.U64.sext32(H.bits(imm))}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(imm, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(imm)), 4n, tail}}, read.imm32.four(imm, tail)) :
    {XD.With.imm(3n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, v})) ==
     Some{XD.Decoded{7n, XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, XW.U64.sext32(H.bits(imm))}}} : Maybe<&2, XD.Decoded>}
  {==}

def decode.cmp_fn_ty(+t: U32, +tail: Bs()) ->
  {XD.Decode.bytes(By.Puts([75, 129, 124, 30, 8], Ob.Four(t, tail))) ==
   Some{XD.Decoded{9n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}}, XW.U64.sext32(H.bits(t))}}} : Maybe<&2, XD.Decoded>}:
  %Equal.sym(Maybe<&2, XD.ImmRes>, XD.Read.imm32(Ob.Four(t, tail)), Some{XD.ImmRes{XW.U64.sext32(H.bits(t)), 4n, tail}}, read.imm32.four(t, tail)) :
    {XD.With.imm(5n, _, v => tot => XD.Finish.ok(0n, tot, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}}, v})) ==
     Some{XD.Decoded{9n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{14}, Some{11}, 1, XW.U64.from_nat(8n)}}, XW.U64.sext32(H.bits(t))}}} : Maybe<&2, XD.Decoded>}
  {==}
