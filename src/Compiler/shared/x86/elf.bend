# Facts about X86: ELF64 loader soundness for Module.code
# =======================================================
#
# Proves that XE.Elf.load(Md.Module.code(n, size, code), argc) succeeds with
# entry = 0x4000B0, rsp = XE.Stack.rsp(), and the exact 3 VMAs (stack, BSS, RX code)
# and loaded bytes whenever n < 2^27, size <= len(code), and 2048 + len(code) < 2^34.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XE
import ../../Module/impl.bend as Md
import ../wasm/kit.bend as K
import ../wasm/word.bend as W
import ../wasm/num.bend as N
import ../wasm/numop.bend as Q
import ../wasm/half.bend as H
import ./word.bend as X
import ./elf_num.bend as EN

def Bs() -> Data:
  List<&2, Word(8n)>

# Constants matching Module/impl.bend
# -----------------------------------

def Entry() -> Word(64n):
  H.W64(0, 4194480)

def Code.va() -> Word(64n):
  H.W64(0, 4194304)

def Data.va() -> Word(64n):
  H.W64(256, 0)

def Code.vma(+lo: U32, +hi: U32) -> XM.Vma:
  +ms = H.W64(hi, lo)
  +end = XM.Page.round4k(Word.add(64n, Code.va(), ms))
  XM.Vma{Code.va(), Word.sub(64n, end, Code.va()), True{}, False{}, True{}}

def Data.vma(+bss: U32) -> XM.Vma:
  XM.Vma{Data.va(), H.W64(0, bss), True{}, True{}, False{}}

def Stack.vma() -> XM.Vma:
  XM.Vma{XE.Stack.base(), XE.Stack.len(), True{}, True{}, False{}}

def Loaded.bytes(+file: Bs(), +full: Nat, +argc: Word(64n)) -> XM.Bytes:
  XM.Bytes.write_list(XW.U64.to_bytes8(argc),
    XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()),
    XE.Stack.rsp())

def Loaded.mem.of(+n: Nat, +full: Nat, +file: Bs(), +argc: Word(64n)) -> XM.Mem:
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +bss = Md.Bss.memsz(U32.from_nat(n))
  XM.Mem{[Stack.vma(), Data.vma(bss), Code.vma(lo, hi)], Loaded.bytes(file, full, argc), XM.Mmap.start()}

def Loaded.mem(+n: Nat, +size: Nat, +code: Bs(), +argc: Word(64n)) -> XM.Mem:
  Loaded.mem.of(n, Nat.add(size, 2048n), Md.Module.code(n, size, code), argc)

# Put.u32 / Put.u64 / Elf.ph0 / Elf.ph1 parsing
# ---------------------------------------------

def file_u64.put(+lo: U32, +hi: U32, +r: Bs()) -> {XE.File.u64.of(Md.Put.u64(lo, hi, r)) == Some{H.W64(hi, lo)} : Maybe<&2, Word(64n)>}:
  match lo hi:
    case U32{+wl} U32{+wh}:
      +el = X.w32_of_u32.bits(wl)
      +eh = X.w32_of_u32.bits(wh)
      %Equal.sym(Word(32n), XW.U64.w32_of_u32(U32{wl}), wl, el) :
        {Some{Sd.Word.cat(32n, 32n, _, XW.U64.w32_of_u32(U32{wh}))} == Some{Sd.Word.cat(32n, 32n, wl, wh)} : Maybe<&2, Word(64n)>}
      %Equal.sym(Word(32n), XW.U64.w32_of_u32(U32{wh}), wh, eh) :
        {Some{Sd.Word.cat(32n, 32n, wl, _)} == Some{Sd.Word.cat(32n, 32n, wl, wh)} : Maybe<&2, Word(64n)>}
      {==}

def ph0.parse(+lo: U32, +hi: U32, +r: Bs()) ->
  {XE.Phdr.parse(Md.Elf.ph0(lo, hi, r)) ==
    Some{XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)}} : Maybe<&2, XE.Phdr>}:
  +s = Md.Elf.ph0(lo, hi, r)
  +e1 = file_u64.put(lo, hi, Md.Put.u64(lo, hi, Md.Put.u64(4096, 0, r)))
  +e2 = file_u64.put(lo, hi, Md.Put.u64(4096, 0, r))
  %Equal.sym(Maybe<&2, Word(64n)>, XE.File.u64(s, 32n), Some{H.W64(hi, lo)}, e1) :
    {XE.Phdr.parse.p5(H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), _, s) ==
      Some{XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)}} : Maybe<&2, XE.Phdr>}
  %Equal.sym(Maybe<&2, Word(64n)>, XE.File.u64(s, 40n), Some{H.W64(hi, lo)}, e2) :
    {XE.Phdr.parse.p6(H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), _, s) ==
      Some{XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)}} : Maybe<&2, XE.Phdr>}
  {==}

def ph1.parse(+bss: U32, +r: Bs()) ->
  {XE.Phdr.parse(Md.Elf.ph1(bss, r)) ==
    Some{XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)}} : Maybe<&2, XE.Phdr>}:
  +s = Md.Elf.ph1(bss, r)
  +e = file_u64.put(bss, 0, Md.Put.u64(4096, 0, r))
  %Equal.sym(Maybe<&2, Word(64n)>, XE.File.u64(s, 40n), Some{H.W64(0, bss)}, e) :
    {XE.Phdr.parse.p6(H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), _, s) ==
      Some{XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)}} : Maybe<&2, XE.Phdr>}
  {==}

def phdrs.parse(+lo: U32, +hi: U32, +bss: U32, +r: Bs()) ->
  {XE.Phdrs.parse(2n, List.drop(&2, Word(8n), Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, r))), 64n)) ==
    Some{[
      XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)},
      XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)}
    ]} : Maybe<&2, List<&2, XE.Phdr>>}:
  +p0 = {XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)} : XE.Phdr}
  +p1 = {XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)} : XE.Phdr}
  +s0 = Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, r))
  +s1 = Md.Elf.ph1(bss, r)
  %Equal.sym(Maybe<&2, XE.Phdr>, XE.Phdr.parse(s0), Some{p0}, ph0.parse(lo, hi, s1)) :
    {XE.Phdrs.parse.cons(_, XE.Phdrs.parse.cons(XE.Phdr.parse(s1), Some{Nil{}})) == Some{[p0, p1]} : Maybe<&2, List<&2, XE.Phdr>>}
  %Equal.sym(Maybe<&2, XE.Phdr>, XE.Phdr.parse(s1), Some{p1}, ph1.parse(bss, r)) :
    {XE.Phdrs.parse.cons(Some{p0}, XE.Phdrs.parse.cons(_, Some{Nil{}})) == Some{[p0, p1]} : Maybe<&2, List<&2, XE.Phdr>>}
  {==}

# Prefix length of Module.code is 2048 + len(code)
# ------------------------------------------------

def times.len(n: Nat, +b: U32, +r: Bs()) -> {List.length(&2, Word(8n), Md.Puts.times(n, b, r)) == Nat.add(n, List.length(&2, Word(8n), r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), Md.Puts.times(p, b, r)), Nat.add(p, List.length(&2, Word(8n), r)), times.len(p, b, r))

def module_code.len(+n: Nat, +size: Nat, +code: Bs()) ->
  {List.length(&2, Word(8n), Md.Module.code(n, size, code)) == Nat.add(2048n, List.length(&2, Word(8n), code)) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(1303n, x), List.length(&2, Word(8n), Md.Elf.pad(code)), Nat.add(745n, List.length(&2, Word(8n), code)), times.len(745n, 0, code))

# Bit-level Word arithmetic & comparison lemmas (zero big Nat literals)
# ---------------------------------------------------------------------

def fits.weaken(+k: Nat, +d: Nat, +x: Nat, +h: {N.fits(k, x) == True{} : Bool}) -> {N.fits(Nat.add(k, d), x) == True{} : Bool}:
  N.fits.more(k, d, x, h)

def fits.down(+k: Nat, +a: Nat, +b: Nat, +hle: {Nat.is_le(a, b) == True{} : Bool}, h: {N.fits(k, b) == True{} : Bool}) ->
  {N.fits(k, a) == True{} : Bool}:
  N.fits.le(k, a, b, hle, h)

def cmp.flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def cmp.fin.flip(x: Bool, y: Bool, c: Cmp) -> {Word.cmp.fin(x, y, cmp.flip(c)) == cmp.flip(Word.cmp.fin(y, x, c)) : Cmp}:
  match x y c:
    case _ _ LT{}:
      {==}
    case _ _ GT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}

def cmp.sym(k: Nat, a: Word(k), b: Word(k)) -> {Word.cmp(k, a, b) == cmp.flip(Word.cmp(k, b, a)) : Cmp}:
  match k a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +at} WCon{+y, +bt}:
      %Equal.sym(Cmp, Word.cmp(p, at, bt), cmp.flip(Word.cmp(p, bt, at)), cmp.sym(p, at, bt)) :
        {Word.cmp.fin(x, y, _) == cmp.flip(Word.cmp.fin(y, x, Word.cmp(p, bt, at))) : Cmp}
      cmp.fin.flip(x, y, Word.cmp(p, bt, at))

def is_le.flip(c: Cmp) -> {Cmp.is_le(cmp.flip(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def u64.le.of_ge(+a: Word(64n), +b: Word(64n), h: {XW.U64.ge_u(b, a) == True{} : Bool}) -> {XW.U64.le_u(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, b), cmp.flip(Word.cmp(64n, b, a)), cmp.sym(64n, a, b)) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_le(cmp.flip(Word.cmp(64n, b, a))), Cmp.is_ge(Word.cmp(64n, b, a)), is_le.flip(Word.cmp(64n, b, a))) : {_ == True{} : Bool}
  h

def cmp.fin.same.eq(b: Bool, c: Cmp) -> {Word.cmp.fin(b, b, c) == c : Cmp}:
  match b c:
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}

def cmp.lt.trans.fin(c1: Cmp, c2: Cmp, x: Bool, y: Bool, z: Bool,
  h1: {Word.cmp.fin(x, y, c1) == LT{} : Cmp},
  h2: {Word.cmp.fin(y, z, c2) == LT{} : Cmp},
  +p: Nat, +at: Word(p), +bt: Word(p), +ct: Word(p),
  e1: {Word.cmp(p, at, bt) == c1 : Cmp},
  e2: {Word.cmp(p, bt, ct) == c2 : Cmp},
  ih: @ha:{Word.cmp(p, at, bt) == LT{} : Cmp} -> @hb:{Word.cmp(p, bt, ct) == LT{} : Cmp} -> {Word.cmp(p, at, ct) == LT{} : Cmp}) ->
  {Word.cmp.fin(x, z, Word.cmp(p, at, ct)) == LT{} : Cmp}:
  match c1 c2 x y z:
    case LT{} LT{} _ _ _:
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, ih(e1)(e2)) : {Word.cmp.fin(x, z, _) == LT{} : Cmp}
      {==}
    case LT{} EQ{} _ _ _:
      +eb = X.cmp.eq(p, bt, ct, e2)
      +eac = {(%eb : {Word.cmp(p, at, _) == LT{} : Cmp}; e1) : {Word.cmp(p, at, ct) == LT{} : Cmp}}
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, eac) : {Word.cmp.fin(x, z, _) == LT{} : Cmp}
      {==}
    case EQ{} LT{} _ _ _:
      +ea = X.cmp.eq(p, at, bt, e1)
      +eac = {(%Equal.sym(Word(p), at, bt, ea) : {Word.cmp(p, _, ct) == LT{} : Cmp}; e2) : {Word.cmp(p, at, ct) == LT{} : Cmp}}
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, eac) : {Word.cmp.fin(x, z, _) == LT{} : Cmp}
      {==}
    case EQ{} EQ{} False{} True{} True{}:
      K.ff({Word.cmp.fin(False{}, True{}, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h2))
    case EQ{} EQ{} False{} True{} False{}:
      K.ff({Word.cmp.fin(False{}, False{}, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h2))
    case EQ{} EQ{} False{} False{} _:
      K.ff({Word.cmp.fin(False{}, z, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h1))
    case EQ{} EQ{} True{} False{} _:
      K.ff({Word.cmp.fin(True{}, z, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h1))
    case EQ{} EQ{} True{} True{} _:
      K.ff({Word.cmp.fin(True{}, z, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h1))
    case GT{} _ _ _ _:
      K.ff({Word.cmp.fin(x, z, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h1))
    case _ GT{} _ _ _:
      K.ff({Word.cmp.fin(x, z, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h2))

def cmp.lt.trans(k: Nat, a: Word(k), b: Word(k), c: Word(k),
  hab: {Word.cmp(k, a, b) == LT{} : Cmp},
  hbc: {Word.cmp(k, b, c) == LT{} : Cmp}) -> {Word.cmp(k, a, c) == LT{} : Cmp}:
  match k a b c:
    case 0n WNil{} WNil{} WNil{}:
      K.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, r => Cmp.is_lt(r), EQ{}, LT{}, hab))
    case 1n++p WCon{+x, +at} WCon{+y, +bt} WCon{+z, +ct}:
      cmp.lt.trans.fin(Word.cmp(p, at, bt), Word.cmp(p, bt, ct), x, y, z, hab, hbc, p, at, bt, ct, {==}, {==},
        ha => hb => cmp.lt.trans(p, at, bt, ct, ha, hb))

def cmp.le.trans.of(c1: Cmp, c2: Cmp, +k: Nat, +a: Word(k), +b: Word(k), +c: Word(k),
  e1: {Word.cmp(k, a, b) == c1 : Cmp}, e2: {Word.cmp(k, b, c) == c2 : Cmp},
  h1: {Cmp.is_le(c1) == True{} : Bool}, h2: {Cmp.is_le(c2) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(k, a, c)) == True{} : Bool}:
  match c1 c2:
    case GT{} _:
      K.ff({Cmp.is_le(Word.cmp(k, a, c)) == True{} : Bool}, h1)
    case _ GT{}:
      K.ff({Cmp.is_le(Word.cmp(k, a, c)) == True{} : Bool}, h2)
    case EQ{} LT{}:
      +eab = X.cmp.eq(k, a, b, e1)
      %Equal.sym(Word(k), a, b, eab) : {Cmp.is_le(Word.cmp(k, _, c)) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(k, b, c), LT{}, e2) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case EQ{} EQ{}:
      +eab = X.cmp.eq(k, a, b, e1)
      %Equal.sym(Word(k), a, b, eab) : {Cmp.is_le(Word.cmp(k, _, c)) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(k, b, c), EQ{}, e2) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case LT{} EQ{}:
      +ebc = X.cmp.eq(k, b, c, e2)
      %ebc : {Cmp.is_le(Word.cmp(k, a, _)) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(k, a, b), LT{}, e1) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case LT{} LT{}:
      %Equal.sym(Cmp, Word.cmp(k, a, c), LT{}, cmp.lt.trans(k, a, b, c, e1, e2)) : {Cmp.is_le(_) == True{} : Bool}
      {==}

def cmp.lt_le.trans.of(c2: Cmp, +k: Nat, +a: Word(k), +b: Word(k), +c: Word(k),
  e1: {Word.cmp(k, a, b) == LT{} : Cmp}, e2: {Word.cmp(k, b, c) == c2 : Cmp},
  h2: {Cmp.is_le(c2) == True{} : Bool}) -> {Word.cmp(k, a, c) == LT{} : Cmp}:
  match c2:
    case GT{}:
      K.ff({Word.cmp(k, a, c) == LT{} : Cmp}, h2)
    case EQ{}:
      +ebc = X.cmp.eq(k, b, c, e2)
      %ebc : {Word.cmp(k, a, _) == LT{} : Cmp}
      e1
    case LT{}:
      cmp.lt.trans(k, a, b, c, e1, e2)

def u64.le.trans(+a: Word(64n), +b: Word(64n), +c: Word(64n),
  hab: {XW.U64.le_u(a, b) == True{} : Bool},
  hbc: {XW.U64.le_u(b, c) == True{} : Bool}) -> {XW.U64.le_u(a, c) == True{} : Bool}:
  cmp.le.trans.of(Word.cmp(64n, a, b), Word.cmp(64n, b, c), 64n, a, b, c, {==}, {==}, hab, hbc)

def u64.gt.of_gt_le(+a: Word(64n), +b: Word(64n), +c: Word(64n),
  hab: {XW.U64.gt_u(b, a) == True{} : Bool},
  hbc: {XW.U64.le_u(b, c) == True{} : Bool}) -> {XW.U64.gt_u(c, a) == True{} : Bool}:
  +eba = EN.is_gt.cmp(Word.cmp(64n, b, a), hab)
  +eab = {Equal.trans(Cmp, Word.cmp(64n, a, b), cmp.flip(Word.cmp(64n, b, a)), LT{},
    cmp.sym(64n, a, b),
    Equal.cong(Cmp, Cmp, x => cmp.flip(x), Word.cmp(64n, b, a), GT{}, eba)) : {Word.cmp(64n, a, b) == LT{} : Cmp}}
  +eac = cmp.lt_le.trans.of(Word.cmp(64n, b, c), 64n, a, b, c, eab, {==}, hbc)
  +eca = {Equal.trans(Cmp, Word.cmp(64n, c, a), cmp.flip(Word.cmp(64n, a, c)), GT{},
    cmp.sym(64n, c, a),
    Equal.cong(Cmp, Cmp, x => cmp.flip(x), Word.cmp(64n, a, c), LT{}, eac)) : {Word.cmp(64n, c, a) == GT{} : Cmp}}
  %Equal.sym(Cmp, Word.cmp(64n, c, a), GT{}, eca) : {Cmp.is_gt(_) == True{} : Bool}
  {==}

def cmp.fin.gt_of_ge(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Word.cmp.fin(True{}, False{}, c) == GT{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == GT{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def adc.ge.and.gt(k: Nat, a: Word(k), b: Word(k), ci: Bool, h: {W.out(k, a, b, False{}, ci) == False{} : Bool}) ->
  K.P2({Cmp.is_ge(Word.cmp(k, Word.adc(k, a, b, False{}, ci), a)) == True{} : Bool},
       {Bool.or(Bool.not(ci), Cmp.is_gt(Word.cmp(k, Word.adc(k, a, b, False{}, ci), a))) == True{} : Bool}):
  match k a b ci:
    case 0n WNil{} WNil{} False{}:
      ({==}, {==})
    case 0n WNil{} WNil{} True{}:
      K.ft(K.P2({Cmp.is_ge(EQ{}) == True{} : Bool}, {Bool.or(False{}, Cmp.is_gt(EQ{})) == True{} : Bool}), h)
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{}:
      +ih_ge = K.p2.fst({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)) == True{} : Bool},
        {Bool.or(True{}, Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, False{}, h))
      ((%Equal.sym(Cmp, Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)),
          Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at),
          cmp.fin.same.eq(False{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) : {Cmp.is_ge(_) == True{} : Bool}; ih_ge), {==})
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{}:
      +ih_ge = K.p2.fst({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)) == True{} : Bool},
        {Bool.or(True{}, Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, False{}, h))
      +egt = cmp.fin.gt_of_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at), ih_ge)
      ((%Equal.sym(Cmp, Word.cmp.fin(True{}, False{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)), GT{}, egt) : {Cmp.is_ge(_) == True{} : Bool}; {==}),
       (%Equal.sym(Cmp, Word.cmp.fin(True{}, False{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)), GT{}, egt) : {Cmp.is_gt(_) == True{} : Bool}; {==}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{}:
      +ih_ge = K.p2.fst({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)) == True{} : Bool},
        {Bool.or(True{}, Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, False{}, h))
      +egt = cmp.fin.gt_of_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at), ih_ge)
      ((%Equal.sym(Cmp, Word.cmp.fin(True{}, False{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)), GT{}, egt) : {Cmp.is_ge(_) == True{} : Bool}; {==}), {==})
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{}:
      +ih_gt = K.p2.snd({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        {Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, True{}, h))
      +egt = EN.is_gt.cmp(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), ih_gt)
      ((%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_ge(Word.cmp.fin(False{}, False{}, _)) == True{} : Bool}; {==}),
       (%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_gt(Word.cmp.fin(False{}, False{}, _)) == True{} : Bool}; {==}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{}:
      +ih_ge = K.p2.fst({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)) == True{} : Bool},
        {Bool.or(True{}, Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, False{}, h))
      ((%Equal.sym(Cmp, Word.cmp.fin(True{}, True{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at)),
          Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at),
          cmp.fin.same.eq(True{}, Word.cmp(p, Word.adc(p, at, bt, False{}, False{}), at))) : {Cmp.is_ge(_) == True{} : Bool}; ih_ge), {==})
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{}:
      +ih_gt = K.p2.snd({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        {Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, True{}, h))
      +egt = EN.is_gt.cmp(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), ih_gt)
      ((%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_ge(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}; {==}),
       (%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_gt(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}; {==}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{}:
      +ih_gt = K.p2.snd({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        {Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, True{}, h))
      +egt = EN.is_gt.cmp(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), ih_gt)
      ((%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_ge(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}; {==}), {==})
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{}:
      +ih_gt = K.p2.snd({Cmp.is_ge(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        {Cmp.is_gt(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at)) == True{} : Bool},
        adc.ge.and.gt(p, at, bt, True{}, h))
      +egt = EN.is_gt.cmp(Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), ih_gt)
      ((%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_ge(Word.cmp.fin(True{}, True{}, _)) == True{} : Bool}; {==}),
       (%Equal.sym(Cmp, Word.cmp(p, Word.adc(p, at, bt, False{}, True{}), at), GT{}, egt) : {Cmp.is_gt(Word.cmp.fin(True{}, True{}, _)) == True{} : Bool}; {==}))

def adc.ge(k: Nat, +a: Word(k), +b: Word(k), h: {W.out(k, a, b, False{}, False{}) == False{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(k, Word.adc(k, a, b, False{}, False{}), a)) == True{} : Bool}:
  K.p2.fst({Cmp.is_ge(Word.cmp(k, Word.adc(k, a, b, False{}, False{}), a)) == True{} : Bool},
    {Bool.or(True{}, Cmp.is_gt(Word.cmp(k, Word.adc(k, a, b, False{}, False{}), a))) == True{} : Bool},
    adc.ge.and.gt(k, a, b, False{}, h))

def inc.gt(k: Nat, a: Word(k), hf: {N.full(k, a) == False{} : Bool}) ->
  {Word.cmp(k, Word.inc(k, a), a) == GT{} : Cmp}:
  match k a:
    case 0n WNil{}:
      K.ft({EQ{} == GT{} : Cmp}, hf)
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, X.cmp.refl(p, t)) : {Word.cmp.fin(True{}, False{}, _) == GT{} : Cmp}
      {==}
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, t), t), GT{}, inc.gt(p, t, hf)) : {Word.cmp.fin(False{}, True{}, _) == GT{} : Cmp}
      {==}

def out.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m), f: Bool, +k: Bool) ->
  {W.out(Nat.add(n, m), W.cat(n, m, a, c), W.cat(n, m, b, d), f, k) == W.out(m, c, d, f, W.out(n, a, b, f, k)) : Bool}:
  match n a b f:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{+x, +at} WCon{+y, +bt} False{}:
      out.cat(p, m, at, bt, c, d, False{}, W.out.next(x, y, k))
    case 1n++p WCon{+x, +at} WCon{+y, +bt} True{}:
      out.cat(p, m, at, bt, c, d, True{}, W.out.next(x, Bool.not(y), k))

def round4k.ge(+w: Word(64n), hf: {N.full(52n, Sd.Word.high(12n, 52n, w)) == False{} : Bool}) ->
  {XW.U64.le_u(w, XM.Page.round4k(w)) == True{} : Bool}:
  +hle = K.p2.fst({Nat.is_le(Word.to_nat(64n, w), Word.to_nat(64n, XM.Page.round4k(w))) == True{} : Bool},
    {Nat.is_le(Word.to_nat(64n, XM.Page.round4k(w)), Nat.add(Word.to_nat(64n, w), 4095n)) == True{} : Bool},
    EN.round4k.to_nat(w, hf))
  %Equal.sym(Bool, XW.U64.le_u(w, XM.Page.round4k(w)), Nat.is_le(Word.to_nat(64n, w), Word.to_nat(64n, XM.Page.round4k(w))), X.u64.le.nat(w, XM.Page.round4k(w))) : {_ == True{} : Bool}
  hle

# Exact add/sub cancellation: a + (b - a) == b for any Word(k)
# ------------------------------------------------------------

def add.sub.cancel.aux(k: Nat, a: Word(k), b: Word(k), c: Bool) ->
  {Word.adc(k, a, Word.adc(k, b, a, True{}, c), False{}, Bool.not(c)) == b : Word(k)}:
  match k a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, True{}), False{}, False{}), bt, add.sub.cancel.aux(p, at, bt, True{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, True{}), False{}, False{}), bt, add.sub.cancel.aux(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, False{}), False{}, True{}), bt, add.sub.cancel.aux(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, True{}), False{}, False{}), bt, add.sub.cancel.aux(p, at, bt, True{}))
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, False{}), False{}, True{}), bt, add.sub.cancel.aux(p, at, bt, False{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, True{}), False{}, False{}), bt, add.sub.cancel.aux(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{}:
      W.con.eq(p, False{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, False{}), False{}, True{}), bt, add.sub.cancel.aux(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{}:
      W.con.eq(p, True{}, Word.adc(p, at, Word.adc(p, bt, at, True{}, False{}), False{}, True{}), bt, add.sub.cancel.aux(p, at, bt, False{}))

def add.sub.cancel(k: Nat, +a: Word(k), +b: Word(k)) ->
  {Word.add(k, a, Word.sub(k, b, a)) == b : Word(k)}:
  add.sub.cancel.aux(k, a, b, True{})

# Data segment (PT_LOAD 1) algebra
# --------------------------------

def data.add(+bss: U32) -> {Word.add(64n, Data.va(), H.W64(0, bss)) == H.W64(256, bss) : Word(64n)}:
  +wb = H.bits(bss)
  %Equal.sym(Word(64n), Word.adc(64n, W.cat(32n, 32n, Word.zero(32n), H.bits(256)), W.cat(32n, 32n, wb, Word.zero(32n)), False{}, False{}),
    W.cat(32n, 32n, Word.adc(32n, Word.zero(32n), wb, False{}, False{}), Word.adc(32n, H.bits(256), Word.zero(32n), False{}, W.out(32n, Word.zero(32n), wb, False{}, False{}))),
    W.adc.cat(32n, 32n, Word.zero(32n), wb, H.bits(256), Word.zero(32n), False{}, False{})) :
    {_ == H.W64(256, bss) : Word(64n)}
  %Equal.sym(Word(32n), Word.adc(32n, Word.zero(32n), wb, False{}, False{}), wb, EN.zero.adc(32n, wb)) :
    {W.cat(32n, 32n, _, Word.adc(32n, H.bits(256), Word.zero(32n), False{}, W.out(32n, Word.zero(32n), wb, False{}, False{}))) == H.W64(256, bss) : Word(64n)}
  %Equal.sym(Bool, W.out(32n, Word.zero(32n), wb, False{}, False{}), False{}, EN.out.zero.l(32n, wb)) :
    {W.cat(32n, 32n, wb, Word.adc(32n, H.bits(256), Word.zero(32n), False{}, _)) == H.W64(256, bss) : Word(64n)}
  {==}

def cat.assoc12(a: Word(12n), +b: Word(20n), +c: Word(32n)) ->
  {W.cat(32n, 32n, W.cat(12n, 20n, a, b), c) == W.cat(12n, 52n, a, W.cat(20n, 32n, b, c)) : Word(64n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}:
      {==}

def data.end(+nu: U32) -> {XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, Md.Bss.memsz(nu)))) == H.W64(256, Md.Bss.memsz(nu)) : Word(64n)}:
  +bss = Md.Bss.memsz(nu)
  +wb = H.bits(bss)
  +hi20 = Sd.Word.high(12n, 20n, wb)
  +e_wb = {Equal.trans(Word(32n), wb, W.cat(12n, 20n, Sd.Word.low(12n, 20n, wb), hi20), W.cat(12n, 20n, Word.zero(12n), hi20),
    Equal.sym(Word(32n), W.cat(12n, 20n, Sd.Word.low(12n, 20n, wb), hi20), wb, W.cat.eta(12n, 20n, wb)),
    Equal.cong(Word(12n), Word(32n), z => W.cat(12n, 20n, z, hi20), Sd.Word.low(12n, 20n, wb), Word.zero(12n), EN.bss.aligned(nu))) :
    {wb == W.cat(12n, 20n, Word.zero(12n), hi20) : Word(32n)}}
  +e_va = data.add(bss)
  %Equal.sym(Word(64n), Word.add(64n, Data.va(), H.W64(0, bss)), H.W64(256, bss), e_va) :
    {XM.Page.round4k(_) == H.W64(256, bss) : Word(64n)}
  %Equal.sym(Word(32n), wb, W.cat(12n, 20n, Word.zero(12n), hi20), e_wb) :
    {XM.Page.round4k(W.cat(32n, 32n, _, H.bits(256))) == W.cat(32n, 32n, _, H.bits(256)) : Word(64n)}
  %Equal.sym(Word(64n), W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), hi20), H.bits(256)),
    W.cat(12n, 52n, Word.zero(12n), W.cat(20n, 32n, hi20, H.bits(256))),
    cat.assoc12(Word.zero(12n), hi20, H.bits(256))) :
    {XM.Page.round4k(_) == _ : Word(64n)}
  EN.round4k.aligned(W.cat(20n, 32n, hi20, H.bits(256)))

def sub.zero.w(k: Nat, a: Word(k)) -> {Word.adc(k, a, Word.zero(k), True{}, True{}) == a : Word(k)}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, sub.zero.w(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, sub.zero.w(p, t))

def sub.zero.o(k: Nat, a: Word(k)) -> {W.out(k, a, Word.zero(k), True{}, True{}) == True{} : Bool}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      sub.zero.o(p, t)
    case 1n++p WCon{True{}, +t}:
      sub.zero.o(p, t)

def data.vlen(+bss: U32) -> {Word.sub(64n, H.W64(256, bss), Data.va()) == H.W64(0, bss) : Word(64n)}:
  +wb = H.bits(bss)
  %Equal.sym(Word(64n), Word.adc(64n, W.cat(32n, 32n, wb, H.bits(256)), W.cat(32n, 32n, Word.zero(32n), H.bits(256)), True{}, True{}),
    W.cat(32n, 32n, Word.adc(32n, wb, Word.zero(32n), True{}, True{}), Word.adc(32n, H.bits(256), H.bits(256), True{}, W.out(32n, wb, Word.zero(32n), True{}, True{}))),
    W.adc.cat(32n, 32n, wb, Word.zero(32n), H.bits(256), H.bits(256), True{}, True{})) :
    {_ == H.W64(0, bss) : Word(64n)}
  %Equal.sym(Word(32n), Word.adc(32n, wb, Word.zero(32n), True{}, True{}), wb, sub.zero.w(32n, wb)) :
    {W.cat(32n, 32n, _, Word.adc(32n, H.bits(256), H.bits(256), True{}, W.out(32n, wb, Word.zero(32n), True{}, True{}))) == H.W64(0, bss) : Word(64n)}
  %Equal.sym(Bool, W.out(32n, wb, Word.zero(32n), True{}, True{}), True{}, sub.zero.o(32n, wb)) :
    {W.cat(32n, 32n, wb, Word.adc(32n, H.bits(256), H.bits(256), True{}, _)) == H.W64(0, bss) : Word(64n)}
  {==}

def u64.ge.zero(w: Word(64n)) -> {XW.U64.ge_u(w, H.W64(0, 0)) == True{} : Bool}:
  EN.cmp.ge.zero(64n, w)

def u64.le.of_ge_zero(+w: Word(64n)) -> {XW.U64.le_u(H.W64(0, 0), w) == True{} : Bool}:
  u64.le.of_ge(H.W64(0, 0), w, u64.ge.zero(w))

# Code segment (PT_LOAD 0) bounds from full < 2^39 and full >= 2048
# -----------------------------------------------------------------

def pad39.cat16(x: Word(16n), +y: Word(7n)) ->
  {Sd.Word.pad(23n, 25n, W.cat(16n, 7n, x, y)) == W.cat(16n, 32n, x, Sd.Word.pad(7n, 25n, y)) : Word(48n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}:
      {==}

def pad39.cat32(x: Word(32n), +y: Word(7n)) ->
  {Sd.Word.pad(39n, 25n, W.cat(32n, 7n, x, y)) == W.cat(32n, 32n, x, Sd.Word.pad(7n, 25n, y)) : Word(64n)}:
  match x:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, +t}}}}}}}}}}}}}}}}:
      Equal.cong(Word(48n), Word(64n),
        z => WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, z}}}}}}}}}}}}}}}},
        Sd.Word.pad(23n, 25n, W.cat(16n, 7n, t, y)),
        W.cat(16n, 32n, t, Sd.Word.pad(7n, 25n, y)),
        pad39.cat16(t, y))

def pad39.split(+w: Word(39n)) ->
  {Sd.Word.pad(39n, 25n, w) == W.cat(32n, 32n, Sd.Word.low(32n, 7n, w), Sd.Word.pad(7n, 25n, Sd.Word.high(32n, 7n, w))) : Word(64n)}:
  +lo = Sd.Word.low(32n, 7n, w)
  +hi = Sd.Word.high(32n, 7n, w)
  %W.cat.eta(32n, 7n, w) : {Sd.Word.pad(39n, 25n, _) == W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, hi)) : Word(64n)}
  pad39.cat32(lo, hi)

def pad7.split(h7: Word(7n)) ->
  {Sd.Word.pad(7n, 25n, h7) == W.cat(8n, 24n, Sd.Word.pad(7n, 1n, h7), Word.zero(24n)) : Word(32n)}:
  match h7:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def pad7.bit7(h7: Word(7n)) ->
  {Sd.Word.pad(7n, 1n, h7) == W.cat(7n, 1n, h7, WCon{False{}, WNil{}}) : Word(8n)}:
  match h7:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def pad6.bit6(h6: Word(6n)) ->
  {Sd.Word.pad(6n, 1n, h6) == W.cat(6n, 1n, h6, WCon{False{}, WNil{}}) : Word(7n)}:
  match h6:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}:
      {==}

def pad8.split(h8: Word(8n)) ->
  {Sd.Word.pad(8n, 24n, h8) == W.cat(8n, 24n, h8, Word.zero(24n)) : Word(32n)}:
  match h8:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def out1.zero(c: Bool) -> {W.out(1n, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, False{}, c) == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def hi7.out8(+h7: Word(7n), +c: Bool) ->
  {W.out(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c) == False{} : Bool}:
  %Equal.sym(Word(8n), Sd.Word.pad(7n, 1n, h7), W.cat(7n, 1n, h7, WCon{False{}, WNil{}}), pad7.bit7(h7)) :
    {W.out(8n, W.cat(7n, 1n, Word.zero(7n), WCon{False{}, WNil{}}), _, False{}, c) == False{} : Bool}
  %Equal.sym(Bool, W.out(8n, W.cat(7n, 1n, Word.zero(7n), WCon{False{}, WNil{}}), W.cat(7n, 1n, h7, WCon{False{}, WNil{}}), False{}, c),
    W.out(1n, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, False{}, W.out(7n, Word.zero(7n), h7, False{}, c)),
    out.cat(7n, 1n, Word.zero(7n), h7, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, False{}, c)) : {_ == False{} : Bool}
  out1.zero(W.out(7n, Word.zero(7n), h7, False{}, c))

def hi7.add.out(+h7: Word(7n), +c: Bool) ->
  K.P2({W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c) == False{} : Bool},
       {Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c) == Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c)) : Word(32n)}):
  +p7 = Sd.Word.pad(7n, 1n, h7)
  +es = pad7.split(h7)
  +ec8 = hi7.out8(h7, c)
  +h_out = {(%Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, h7), W.cat(8n, 24n, p7, Word.zero(24n)), es) :
      {W.out(32n, W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), _, False{}, c) == False{} : Bool};
    %Equal.sym(Bool, W.out(32n, W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), W.cat(8n, 24n, p7, Word.zero(24n)), False{}, c),
      W.out(24n, Word.zero(24n), Word.zero(24n), False{}, W.out(8n, Word.zero(8n), p7, False{}, c)),
      out.cat(8n, 24n, Word.zero(8n), p7, Word.zero(24n), Word.zero(24n), False{}, c)) : {_ == False{} : Bool};
    %Equal.sym(Bool, W.out(8n, Word.zero(8n), p7, False{}, c), False{}, ec8) : {W.out(24n, Word.zero(24n), Word.zero(24n), False{}, _) == False{} : Bool};
    {==}) : {W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c) == False{} : Bool}}
  +h8 = Word.adc(8n, Word.zero(8n), p7, False{}, c)
  +h_adc = {(%Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, h7), W.cat(8n, 24n, p7, Word.zero(24n)), es) :
      {Word.adc(32n, W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), _, False{}, c) == Sd.Word.pad(8n, 24n, h8) : Word(32n)};
    %Equal.sym(Word(32n), Word.adc(32n, W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), W.cat(8n, 24n, p7, Word.zero(24n)), False{}, c),
      W.cat(8n, 24n, h8, Word.adc(24n, Word.zero(24n), Word.zero(24n), False{}, W.out(8n, Word.zero(8n), p7, False{}, c))),
      W.adc.cat(8n, 24n, Word.zero(8n), p7, Word.zero(24n), Word.zero(24n), False{}, c)) : {_ == Sd.Word.pad(8n, 24n, h8) : Word(32n)};
    %Equal.sym(Bool, W.out(8n, Word.zero(8n), p7, False{}, c), False{}, ec8) :
      {W.cat(8n, 24n, h8, Word.adc(24n, Word.zero(24n), Word.zero(24n), False{}, _)) == Sd.Word.pad(8n, 24n, h8) : Word(32n)};
    Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, h8), W.cat(8n, 24n, h8, Word.zero(24n)), pad8.split(h8))) :
    {Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c) == Sd.Word.pad(8n, 24n, h8) : Word(32n)}}
  (h_out, h_adc)

def not_full.cat(k: Nat, +m: Nat, a: Word(k), +b: Word(m), hb: {N.full(m, b) == False{} : Bool}) ->
  {N.full(Nat.add(k, m), W.cat(k, m, a, b)) == False{} : Bool}:
  match k a:
    case 0n WNil{}:
      hb
    case 1n++p WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      not_full.cat(p, m, t, b, hb)

def hi8.not_full.hi(+h8: Word(8n)) -> {N.full(32n, Sd.Word.pad(8n, 24n, h8)) == False{} : Bool}:
  %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, h8), W.cat(8n, 24n, h8, Word.zero(24n)), pad8.split(h8)) : {N.full(32n, _) == False{} : Bool}
  not_full.cat(8n, 24n, h8, Word.zero(24n), {==})

def hi8.not_full(+h8: Word(8n), +lo20: Word(20n)) ->
  {N.full(52n, W.cat(20n, 32n, lo20, Sd.Word.pad(8n, 24n, h8))) == False{} : Bool}:
  not_full.cat(20n, 32n, lo20, Sd.Word.pad(8n, 24n, h8), hi8.not_full.hi(h8))

def hi8.not_full8(h7: Word(7n), c: Bool) ->
  {N.full(8n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c)) == False{} : Bool}:
  match h7 c:
    case +w False{}:
      %Equal.sym(Word(8n), Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, w), False{}, False{}), Sd.Word.pad(7n, 1n, w), EN.zero.adc(8n, Sd.Word.pad(7n, 1n, w))) :
        {N.full(8n, _) == False{} : Bool}
      %Equal.sym(Word(8n), Sd.Word.pad(7n, 1n, w), W.cat(7n, 1n, w, WCon{False{}, WNil{}}), pad7.bit7(w)) :
        {N.full(8n, _) == False{} : Bool}
      not_full.cat(7n, 1n, w, WCon{False{}, WNil{}}, {==})
    case WCon{True{}, _} True{}:
      {==}
    case WCon{False{}, +t6} True{}:
      %Equal.sym(Word(7n), Word.adc(7n, Word.zero(7n), Sd.Word.pad(6n, 1n, t6), False{}, False{}), Sd.Word.pad(6n, 1n, t6), EN.zero.adc(7n, Sd.Word.pad(6n, 1n, t6))) :
        {N.full(7n, _) == False{} : Bool}
      %Equal.sym(Word(7n), Sd.Word.pad(6n, 1n, t6), W.cat(6n, 1n, t6, WCon{False{}, WNil{}}), pad6.bit6(t6)) :
        {N.full(7n, _) == False{} : Bool}
      not_full.cat(6n, 1n, t6, WCon{False{}, WNil{}}, {==})

def out.zero.r(k: Nat, w: Word(k)) -> {W.out(k, w, Word.zero(k), False{}, False{}) == False{} : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      out.zero.r(p, t)
    case 1n++p WCon{True{}, +t}:
      out.zero.r(p, t)

def out.inc.not_full(k: Nat, w: Word(k), h: {N.full(k, w) == False{} : Bool}) ->
  {W.out(k, w, Word.zero(k), False{}, True{}) == False{} : Bool}:
  match k w:
    case 0n WNil{}:
      K.ft({True{} == False{} : Bool}, h)
    case 1n++p WCon{False{}, +t}:
      out.zero.r(p, t)
    case 1n++p WCon{True{}, +t}:
      out.inc.not_full(p, t, h)

def out.not_full.c(+k: Nat, +w: Word(k), c: Bool, h: {N.full(k, w) == False{} : Bool}) ->
  {W.out(k, w, Word.zero(k), False{}, c) == False{} : Bool}:
  match c:
    case False{}:
      out.zero.r(k, w)
    case True{}:
      out.inc.not_full(k, w, h)

def hi8.inc.lt_256(+h7: Word(7n), +c1: Bool, +c2: Bool) ->
  {Word.cmp(32n, Word.adc(32n, Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c1)), Word.zero(32n), False{}, c2), H.bits(256)) == LT{} : Cmp}:
  +h8 = Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c1)
  +hnc = out.not_full.c(8n, h8, c2, hi8.not_full8(h7, c1))
  +h8b = Word.adc(8n, h8, Word.zero(8n), False{}, c2)
  +e_sum = {(%Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, h8), W.cat(8n, 24n, h8, Word.zero(24n)), pad8.split(h8)) :
      {Word.adc(32n, _, W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), False{}, c2) == W.cat(8n, 24n, h8b, Word.zero(24n)) : Word(32n)};
    %Equal.sym(Word(32n), Word.adc(32n, W.cat(8n, 24n, h8, Word.zero(24n)), W.cat(8n, 24n, Word.zero(8n), Word.zero(24n)), False{}, c2),
      W.cat(8n, 24n, h8b, Word.adc(24n, Word.zero(24n), Word.zero(24n), False{}, W.out(8n, h8, Word.zero(8n), False{}, c2))),
      W.adc.cat(8n, 24n, h8, Word.zero(8n), Word.zero(24n), Word.zero(24n), False{}, c2)) : {_ == W.cat(8n, 24n, h8b, Word.zero(24n)) : Word(32n)};
    %Equal.sym(Bool, W.out(8n, h8, Word.zero(8n), False{}, c2), False{}, hnc) :
      {W.cat(8n, 24n, h8b, Word.adc(24n, Word.zero(24n), Word.zero(24n), False{}, _)) == W.cat(8n, 24n, h8b, Word.zero(24n)) : Word(32n)};
    {==}) : {Word.adc(32n, Sd.Word.pad(8n, 24n, h8), Word.zero(32n), False{}, c2) == W.cat(8n, 24n, h8b, Word.zero(24n)) : Word(32n)}}
  %Equal.sym(Word(32n), Word.adc(32n, Sd.Word.pad(8n, 24n, h8), Word.zero(32n), False{}, c2), W.cat(8n, 24n, h8b, Word.zero(24n)), e_sum) :
    {Word.cmp(32n, _, W.cat(8n, 24n, Word.zero(8n), WCon{True{}, Word.zero(23n)})) == LT{} : Cmp}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(8n, 24n, h8b, Word.zero(24n)), W.cat(8n, 24n, Word.zero(8n), WCon{True{}, Word.zero(23n)})),
    W.seq(Word.cmp(24n, Word.zero(24n), WCon{True{}, Word.zero(23n)}), Word.cmp(8n, h8b, Word.zero(8n))),
    W.cmp.cat(8n, 24n, h8b, Word.zero(8n), Word.zero(24n), WCon{True{}, Word.zero(23n)})) : {_ == LT{} : Cmp}
  {==}

def hi8.round4k.lt_data(+lo32: Word(32n), +h7: Word(7n), +c1: Bool) ->
  {XW.U64.le_u(XM.Page.round4k(W.cat(32n, 32n, lo32, Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c1)))), Data.va()) == True{} : Bool}:
  +h8 = Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c1)
  +lo12 = Sd.Word.low(12n, 20n, lo32)
  +mid20 = Sd.Word.high(12n, 20n, lo32)
  +hi32 = Sd.Word.pad(8n, 24n, h8)
  +w = W.cat(32n, 32n, lo32, hi32)
  +ew = {Equal.trans(Word(64n), w, W.cat(32n, 32n, W.cat(12n, 20n, lo12, mid20), hi32), W.cat(12n, 52n, lo12, W.cat(20n, 32n, mid20, hi32)),
    Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, z, hi32), lo32, W.cat(12n, 20n, lo12, mid20), Equal.sym(Word(32n), W.cat(12n, 20n, lo12, mid20), lo32, W.cat.eta(12n, 20n, lo32))),
    cat.assoc12(lo12, mid20, hi32)) :
    {w == W.cat(12n, 52n, lo12, W.cat(20n, 32n, mid20, hi32)) : Word(64n)}}
  +b = Bool.not(W.is_zero(12n, lo12))
  +c20 = W.out(20n, mid20, Word.zero(20n), False{}, b)
  +m20 = Word.adc(20n, mid20, Word.zero(20n), False{}, b)
  +h32 = Word.adc(32n, hi32, Word.zero(32n), False{}, c20)
  +er = {Equal.trans(Word(64n), XM.Page.round4k(w),
    XM.Page.round4k(W.cat(12n, 52n, lo12, W.cat(20n, 32n, mid20, hi32))),
    W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32),
    Equal.cong(Word(64n), Word(64n), z => XM.Page.round4k(z), w, W.cat(12n, 52n, lo12, W.cat(20n, 32n, mid20, hi32)), ew),
    Equal.trans(Word(64n), XM.Page.round4k(W.cat(12n, 52n, lo12, W.cat(20n, 32n, mid20, hi32))),
      W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, W.cat(20n, 32n, mid20, hi32), Word.zero(52n), False{}, b)),
      W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32),
      EN.round4k.parts(lo12, W.cat(20n, 32n, mid20, hi32)),
      Equal.trans(Word(64n), W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, W.cat(20n, 32n, mid20, hi32), W.cat(20n, 32n, Word.zero(20n), Word.zero(32n)), False{}, b)),
        W.cat(12n, 52n, Word.zero(12n), W.cat(20n, 32n, m20, h32)),
        W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32),
        Equal.cong(Word(52n), Word(64n), z => W.cat(12n, 52n, Word.zero(12n), z),
          Word.adc(52n, W.cat(20n, 32n, mid20, hi32), W.cat(20n, 32n, Word.zero(20n), Word.zero(32n)), False{}, b),
          W.cat(20n, 32n, m20, h32),
          W.adc.cat(20n, 32n, mid20, Word.zero(20n), hi32, Word.zero(32n), False{}, b)),
        Equal.sym(Word(64n), W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32), W.cat(12n, 52n, Word.zero(12n), W.cat(20n, 32n, m20, h32)),
          cat.assoc12(Word.zero(12n), m20, h32))))) :
    {XM.Page.round4k(w) == W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32) : Word(64n)}}
  %Equal.sym(Word(64n), XM.Page.round4k(w), W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32), er) :
    {Cmp.is_le(Word.cmp(64n, _, Data.va())) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(64n, W.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), h32), Data.va()),
    W.seq(Word.cmp(32n, h32, H.bits(256)), Word.cmp(32n, W.cat(12n, 20n, Word.zero(12n), m20), Word.zero(32n))),
    W.cmp.cat(32n, 32n, W.cat(12n, 20n, Word.zero(12n), m20), Word.zero(32n), h32, H.bits(256))) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, h32, H.bits(256)), LT{}, hi8.inc.lt_256(h7, c1, c20)) :
    {Cmp.is_le(W.seq(_, Word.cmp(32n, W.cat(12n, 20n, Word.zero(12n), m20), Word.zero(32n)))) == True{} : Bool}
  {==}

def out.one.not_full(k: Nat, w: Word(k), h: {W.out(k, Word.zero(k), w, False{}, True{}) == False{} : Bool}) ->
  {N.full(k, w) == False{} : Bool}:
  match k w:
    case 0n WNil{}:
      K.ft({True{} == False{} : Bool}, h)
    case 1n++p WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      out.one.not_full(p, t, h)

def cmp.gt.to_le(a: Nat, b: Nat, h: {Nat.cmp(a, b) == GT{} : Cmp}) -> {Nat.is_le(1n+b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), EQ{}, GT{}, h))
    case 0n 1n+_:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), LT{}, GT{}, h))
    case 1n++p 0n:
      EN.zero.le(p)
    case 1n++p 1n++q:
      cmp.gt.to_le(p, q, h)

def cmp.ge.to_le(a: Nat, b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      cmp.ge.to_le(p, q, h)

def le.to_cmp.gt(a: Nat, b: Nat, h: {Nat.is_le(1n+b, a) == True{} : Bool}) -> {Nat.cmp(a, b) == GT{} : Cmp}:
  match a b:
    case 0n _:
      K.ff({Nat.cmp(0n, b) == GT{} : Cmp}, h)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      le.to_cmp.gt(p, q, h)

def gt.of_gt_ge(+k: Nat, +a: Word(k), +b: Word(k), +c: Word(k),
  hab: {Word.cmp(k, a, b) == GT{} : Cmp},
  hbc: {Cmp.is_ge(Word.cmp(k, b, c)) == True{} : Bool}) ->
  {Word.cmp(k, a, c) == GT{} : Cmp}:
  +e1 = Q.cmp.to(k, a, b)
  +e2 = Q.cmp.to(k, b, c)
  +e3 = Q.cmp.to(k, a, c)
  +h1 = cmp.gt.to_le(Word.to_nat(k, a), Word.to_nat(k, b), (%e1 : {_ == GT{} : Cmp}; hab))
  +h2 = cmp.ge.to_le(Word.to_nat(k, b), Word.to_nat(k, c), (%e2 : {Cmp.is_ge(_) == True{} : Bool}; hbc))
  +h3 = K.le.trans(1n+Word.to_nat(k, c), 1n+Word.to_nat(k, b), Word.to_nat(k, a), h2, h1)
  %Equal.sym(Cmp, Word.cmp(k, a, c), Nat.cmp(Word.to_nat(k, a), Word.to_nat(k, c)), e3) : {_ == GT{} : Cmp}
  le.to_cmp.gt(Word.to_nat(k, a), Word.to_nat(k, c), h3)

def u32.hi10.inc_gt(h10: Word(10n), hnc: {W.out(10n, WCon{True{}, Word.zero(9n)}, h10, False{}, False{}) == False{} : Bool},
  hz: {W.is_zero(10n, h10) == False{} : Bool}) ->
  {Word.cmp(10n, Word.inc(10n, h10), WCon{True{}, Word.zero(9n)}) == GT{} : Cmp}:
  match h10:
    case WCon{False{}, +t}:
      +ht = EN.zero.gt(9n, t, hz)
      %Equal.sym(Cmp, Word.cmp(9n, t, Word.zero(9n)), GT{}, EN.is_gt.cmp(Word.cmp(9n, t, Word.zero(9n)), ht)) :
        {Word.cmp.fin(True{}, True{}, _) == GT{} : Cmp}
      {==}
    case WCon{True{}, +t}:
      +hnf = out.one.not_full(9n, t, hnc)
      +hgt = inc.gt(9n, t, hnf)
      +hge = EN.cmp.ge.zero(9n, t)
      +hgt0 = gt.of_gt_ge(9n, Word.inc(9n, t), t, Word.zero(9n), hgt, hge)
      %Equal.sym(Cmp, Word.cmp(9n, Word.inc(9n, t), Word.zero(9n)), GT{}, hgt0) :
        {Word.cmp.fin(False{}, True{}, _) == GT{} : Cmp}
      {==}

def u32.hi10.add_one(+h10: Word(10n), hnc: {W.out(10n, WCon{True{}, Word.zero(9n)}, h10, False{}, False{}) == False{} : Bool},
  hz: {W.is_zero(10n, h10) == False{} : Bool}) ->
  {Word.cmp(10n, Word.adc(10n, WCon{True{}, Word.zero(9n)}, h10, False{}, False{}), WCon{True{}, Word.zero(9n)}) == GT{} : Cmp}:
  %Equal.sym(Word(10n), Word.adc(10n, WCon{True{}, Word.zero(9n)}, h10, False{}, False{}), Word.inc(10n, h10), EN.adc.one.l(9n, h10)) :
    {Word.cmp(10n, _, WCon{True{}, Word.zero(9n)}) == GT{} : Cmp}
  u32.hi10.inc_gt(h10, hnc, hz)

def le.to_cmp.ge(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      le.to_cmp.ge(p, q, h)

def cmp.ge.zero22(+w: Word(22n), h: {Nat.is_le(177n, Word.to_nat(22n, w)) == True{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(22n, w, Sd.Word.from_nat(22n, 177n))) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(22n, w, Sd.Word.from_nat(22n, 177n)), Nat.cmp(Word.to_nat(22n, w), 177n), Q.cmp.to(22n, w, Sd.Word.from_nat(22n, 177n))) :
    {Cmp.is_ge(_) == True{} : Bool}
  le.to_cmp.ge(Word.to_nat(22n, w), 177n, h)

def add.code_va.ge_entry1.if(z: Bool, +lo22: Word(22n), +hi10: Word(10n), ez: {W.is_zero(10n, hi10) == z : Bool},
  hnc10: {W.out(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{}) == False{} : Bool},
  hge: {Nat.is_le(177n, Word.to_nat(32n, W.cat(22n, 10n, lo22, hi10))) == True{} : Bool}) ->
  {Cmp.is_ge(W.seq(Word.cmp(10n, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{}), WCon{True{}, Word.zero(9n)}),
    Word.cmp(22n, lo22, Sd.Word.from_nat(22n, 177n)))) == True{} : Bool}:
  match z:
    case True{}:
      +eh = W.zero.eq(10n, hi10, ez)
      +hge22 = {(%Equal.trans(Nat, Word.to_nat(32n, W.cat(22n, 10n, lo22, Word.zero(10n))),
          Nat.add(Word.to_nat(22n, lo22), Q.times2(22n, Word.to_nat(10n, Word.zero(10n)))),
          Word.to_nat(22n, lo22),
          EN.to_nat.cat(22n, 10n, lo22, Word.zero(10n)),
          K.add.zero(Word.to_nat(22n, lo22))) : {Nat.is_le(177n, _) == True{} : Bool};
        %eh : {Nat.is_le(177n, Word.to_nat(32n, W.cat(22n, 10n, lo22, _))) == True{} : Bool};
        hge) : {Nat.is_le(177n, Word.to_nat(22n, lo22)) == True{} : Bool}}
      %Equal.sym(Word(10n), hi10, Word.zero(10n), eh) :
        {Cmp.is_ge(W.seq(Word.cmp(10n, Word.adc(10n, WCon{True{}, Word.zero(9n)}, _, False{}, False{}), WCon{True{}, Word.zero(9n)}),
          Word.cmp(22n, lo22, Sd.Word.from_nat(22n, 177n)))) == True{} : Bool}
      cmp.ge.zero22(lo22, hge22)
    case False{}:
      +egt = u32.hi10.add_one(hi10, hnc10, ez)
      %Equal.sym(Cmp, Word.cmp(10n, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{}), WCon{True{}, Word.zero(9n)}), GT{}, egt) :
        {Cmp.is_ge(W.seq(_, Word.cmp(22n, lo22, Sd.Word.from_nat(22n, 177n)))) == True{} : Bool}
      {==}

def add.code_va.ge_entry1.lo(+lo: Word(32n), hnc: {W.out(32n, H.bits(4194304), lo, False{}, False{}) == False{} : Bool},
  hge: {Nat.is_le(177n, Word.to_nat(32n, lo)) == True{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481))) == True{} : Bool}:
  +lo22 = Sd.Word.low(22n, 10n, lo)
  +hi10 = Sd.Word.high(22n, 10n, lo)
  +e_lo = Equal.sym(Word(32n), W.cat(22n, 10n, lo22, hi10), lo, W.cat.eta(22n, 10n, lo))
  +c22 = W.out(22n, Word.zero(22n), lo22, False{}, False{})
  +ec22 = EN.out.zero.l(22n, lo22)
  +s22 = Word.adc(22n, Word.zero(22n), lo22, False{}, False{})
  +es22 = EN.zero.adc(22n, lo22)
  +s10 = Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{})
  +e_add = {Equal.trans(Word(32n), Word.adc(32n, H.bits(4194304), lo, False{}, False{}),
    W.cat(22n, 10n, s22, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, c22)),
    W.cat(22n, 10n, lo22, s10),
    (%Equal.sym(Word(32n), lo, W.cat(22n, 10n, lo22, hi10), e_lo) :
       {Word.adc(32n, W.cat(22n, 10n, Word.zero(22n), WCon{True{}, Word.zero(9n)}), _, False{}, False{}) == W.cat(22n, 10n, s22, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, c22)) : Word(32n)};
     W.adc.cat(22n, 10n, Word.zero(22n), lo22, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{})),
    (%Equal.sym(Word(22n), s22, lo22, es22) : {W.cat(22n, 10n, _, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, c22)) == W.cat(22n, 10n, lo22, s10) : Word(32n)};
     Equal.cong(Bool, Word(32n), k => W.cat(22n, 10n, lo22, Word.adc(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, k)), c22, False{}, ec22))) :
    {Word.adc(32n, H.bits(4194304), lo, False{}, False{}) == W.cat(22n, 10n, lo22, s10) : Word(32n)}}
  +hnc10 = {(%ec22 : {W.out(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, _) == False{} : Bool};
    %out.cat(22n, 10n, Word.zero(22n), lo22, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{}) : {_ == False{} : Bool};
    %e_lo : {W.out(32n, H.bits(4194304), _, False{}, False{}) == False{} : Bool};
    hnc) : {W.out(10n, WCon{True{}, Word.zero(9n)}, hi10, False{}, False{}) == False{} : Bool}}
  %Equal.sym(Word(32n), Word.adc(32n, H.bits(4194304), lo, False{}, False{}), W.cat(22n, 10n, lo22, s10), e_add) :
    {Cmp.is_ge(Word.cmp(32n, _, W.cat(22n, 10n, Sd.Word.from_nat(22n, 177n), WCon{True{}, Word.zero(9n)}))) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, lo22, s10), W.cat(22n, 10n, Sd.Word.from_nat(22n, 177n), WCon{True{}, Word.zero(9n)})),
    W.seq(Word.cmp(10n, s10, WCon{True{}, Word.zero(9n)}), Word.cmp(22n, lo22, Sd.Word.from_nat(22n, 177n))),
    W.cmp.cat(22n, 10n, lo22, Sd.Word.from_nat(22n, 177n), s10, WCon{True{}, Word.zero(9n)})) :
    {Cmp.is_ge(_) == True{} : Bool}
  add.code_va.ge_entry1.if(W.is_zero(10n, hi10), lo22, hi10, {==}, hnc10,
    (%e_lo : {Nat.is_le(177n, Word.to_nat(32n, _)) == True{} : Bool}; hge))

def adc.zero.inc(k: Nat, w: Word(k)) -> {Word.adc(k, Word.zero(k), w, False{}, True{}) == Word.inc(k, w) : Word(k)}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, EN.zero.adc(p, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, Word.zero(p), t, False{}, True{}), Word.inc(p, t), adc.zero.inc(p, t))

def pad7.is_zero(h7: Word(7n), h: {W.is_zero(7n, h7) == False{} : Bool}) ->
  {W.is_zero(32n, Sd.Word.pad(7n, 25n, h7)) == False{} : Bool}:
  match h7:
    case WCon{True{}, _}:
      {==}
    case WCon{False{}, WCon{True{}, _}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, _}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}:
      {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}:
      h

def pad7.not_full(+h7: Word(7n)) -> {N.full(32n, Sd.Word.pad(7n, 25n, h7)) == False{} : Bool}:
  %Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, h7), W.cat(8n, 24n, Sd.Word.pad(7n, 1n, h7), Word.zero(24n)), pad7.split(h7)) :
    {N.full(32n, _) == False{} : Bool}
  not_full.cat(8n, 24n, Sd.Word.pad(7n, 1n, h7), Word.zero(24n), {==})

def add.code_va.ge_entry1.hi.z(z: Bool, +h7: Word(7n), +lo: Word(32n),
  ez: {W.is_zero(7n, h7) == z : Bool},
  ec: {W.out(32n, H.bits(4194304), lo, False{}, False{}) == False{} : Bool},
  hge: {Nat.is_le(177n, Word.to_nat(64n, W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7)))) == True{} : Bool}) ->
  {Cmp.is_ge(W.seq(Word.cmp(32n, Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, False{}), Word.zero(32n)),
    Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}:
  match z:
    case True{}:
      +eh = W.zero.eq(7n, h7, ez)
      +hge32 = {(%Equal.trans(Nat, Word.to_nat(64n, W.cat(32n, 32n, lo, Word.zero(32n))),
          Nat.add(Word.to_nat(32n, lo), Q.times2(32n, Word.to_nat(32n, Word.zero(32n)))),
          Word.to_nat(32n, lo),
          EN.to_nat.cat(32n, 32n, lo, Word.zero(32n)),
          K.add.zero(Word.to_nat(32n, lo))) : {Nat.is_le(177n, _) == True{} : Bool};
        %eh : {Nat.is_le(177n, Word.to_nat(64n, W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, _)))) == True{} : Bool};
        hge) : {Nat.is_le(177n, Word.to_nat(32n, lo)) == True{} : Bool}}
      %Equal.sym(Word(7n), h7, Word.zero(7n), eh) :
        {Cmp.is_ge(W.seq(Word.cmp(32n, Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, _), False{}, False{}), Word.zero(32n)),
          Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}
      add.code_va.ge_entry1.lo(lo, ec, hge32)
    case False{}:
      +p = Sd.Word.pad(7n, 25n, h7)
      +hgt = EN.is_gt.cmp(Word.cmp(32n, p, Word.zero(32n)), EN.zero.gt(32n, p, pad7.is_zero(h7, ez)))
      %Equal.sym(Word(32n), Word.adc(32n, Word.zero(32n), p, False{}, False{}), p, EN.zero.adc(32n, p)) :
        {Cmp.is_ge(W.seq(Word.cmp(32n, _, Word.zero(32n)), Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, p, Word.zero(32n)), GT{}, hgt) :
        {Cmp.is_ge(W.seq(_, Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}
      {==}

def add.code_va.ge_entry1.hi(+h7: Word(7n), c32: Bool, +lo: Word(32n), ec: {W.out(32n, H.bits(4194304), lo, False{}, False{}) == c32 : Bool},
  hge: {Nat.is_le(177n, Word.to_nat(64n, W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7)))) == True{} : Bool}) ->
  {Cmp.is_ge(W.seq(Word.cmp(32n, Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32), Word.zero(32n)),
    Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}:
  match c32:
    case False{}:
      add.code_va.ge_entry1.hi.z(W.is_zero(7n, h7), h7, lo, {==}, ec, hge)
    case True{}:
      +p = Sd.Word.pad(7n, 25n, h7)
      +hgt = gt.of_gt_ge(32n, Word.inc(32n, p), p, Word.zero(32n), inc.gt(32n, p, pad7.not_full(h7)), EN.cmp.ge.zero(32n, p))
      %Equal.sym(Word(32n), Word.adc(32n, Word.zero(32n), p, False{}, True{}), Word.inc(32n, p), adc.zero.inc(32n, p)) :
        {Cmp.is_ge(W.seq(Word.cmp(32n, _, Word.zero(32n)), Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, Word.inc(32n, p), Word.zero(32n)), GT{}, hgt) :
        {Cmp.is_ge(W.seq(_, Word.cmp(32n, Word.adc(32n, H.bits(4194304), lo, False{}, False{}), H.bits(4194481)))) == True{} : Bool}
      {==}

def add.code_va.ge_entry1(+lo: Word(32n), +h7: Word(7n),
  hge: {Nat.is_le(177n, Word.to_nat(64n, W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7)))) == True{} : Bool}) ->
  {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7)))) == True{} : Bool}:
  +c32 = W.out(32n, H.bits(4194304), lo, False{}, False{})
  +slo = Word.adc(32n, H.bits(4194304), lo, False{}, False{})
  +shi = Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32)
  +eadd = W.adc.cat(32n, 32n, H.bits(4194304), lo, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, False{})
  +ge = {(%Equal.sym(Word(64n), Word.add(64n, Code.va(), W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7))), W.cat(32n, 32n, slo, shi), eadd) :
      {Cmp.is_ge(Word.cmp(64n, _, H.W64(0, 4194481))) == True{} : Bool};
    %Equal.sym(Cmp, Word.cmp(64n, W.cat(32n, 32n, slo, shi), H.W64(0, 4194481)),
      W.seq(Word.cmp(32n, shi, Word.zero(32n)), Word.cmp(32n, slo, H.bits(4194481))),
      W.cmp.cat(32n, 32n, slo, H.bits(4194481), shi, Word.zero(32n))) : {Cmp.is_ge(_) == True{} : Bool};
    add.code_va.ge_entry1.hi(h7, c32, lo, {==}, hge)) :
    {XW.U64.ge_u(Word.add(64n, Code.va(), W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7))), H.W64(0, 4194481)) == True{} : Bool}}
  u64.le.of_ge(H.W64(0, 4194481), Word.add(64n, Code.va(), W.cat(32n, 32n, lo, Sd.Word.pad(7n, 25n, h7))), ge)

# Combined bounds for PT_LOAD 0 (code segment)
# --------------------------------------------

def code_seg.bounds(+full: Nat, +hf: {N.fits(39n, full) == True{} : Bool}, h2k: {Nat.is_le(2048n, full) == True{} : Bool}) ->
  K.P2(
    K.P2({XW.U64.ge_u(Word.add(64n, Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full))), Code.va()) == True{} : Bool},
         {XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full)))), Code.va()) == True{} : Bool}),
    K.P2({XW.U64.le_u(XM.Page.round4k(Word.add(64n, Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full)))), Data.va()) == True{} : Bool},
         {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full))))) == True{} : Bool})):
  +ms = H.W64(Md.Nat.hi32(full), U32.from_nat(full))
  +hf64 = fits.weaken(39n, 25n, full, hf)
  +e_ms_nat = EN.hi32.cat(full)
  +w39 = N.from(39n, full)
  +lo32 = Sd.Word.low(32n, 7n, w39)
  +h7 = Sd.Word.high(32n, 7n, w39)
  +e_ms_cat = {Equal.trans(Word(64n), ms, N.from(64n, full), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)),
    e_ms_nat,
    Equal.trans(Word(64n), N.from(64n, full), Sd.Word.pad(39n, 25n, w39), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)),
      Equal.sym(Word(64n), Sd.Word.pad(39n, 25n, w39), N.from(64n, full), N.pad(full, 39n, 25n, hf)),
      pad39.split(w39))) :
    {ms == W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)) : Word(64n)}}
  +c32 = W.out(32n, H.bits(4194304), lo32, False{}, False{})
  +slo = Word.adc(32n, H.bits(4194304), lo32, False{}, False{})
  +hnc_hi = K.p2.fst({W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == False{} : Bool},
    {Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c32)) : Word(32n)},
    hi7.add.out(h7, c32))
  +e_shi = K.p2.snd({W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == False{} : Bool},
    {Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c32)) : Word(32n)},
    hi7.add.out(h7, c32))
  +h8 = Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c32)
  +e_sum = {Equal.trans(Word(64n), Word.add(64n, Code.va(), ms),
    Word.adc(64n, Code.va(), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), False{}, False{}),
    W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, Code.va(), z), ms, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), e_ms_cat),
    Equal.trans(Word(64n), Word.adc(64n, Code.va(), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), False{}, False{}),
      W.cat(32n, 32n, slo, Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32)),
      W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)),
      W.adc.cat(32n, 32n, H.bits(4194304), lo32, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, False{}),
      Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, slo, z),
        Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32), Sd.Word.pad(8n, 24n, h8), e_shi))) :
    {Word.add(64n, Code.va(), ms) == W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)) : Word(64n)}}
  +hnc64 = {(%Equal.sym(Word(64n), ms, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), e_ms_cat) :
      {W.out(64n, Code.va(), _, False{}, False{}) == False{} : Bool};
    %Equal.sym(Bool, W.out(64n, Code.va(), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), False{}, False{}),
      W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32),
      out.cat(32n, 32n, H.bits(4194304), lo32, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, False{})) : {_ == False{} : Bool};
    hnc_hi) : {W.out(64n, Code.va(), ms, False{}, False{}) == False{} : Bool}}
  +h_ge = adc.ge(64n, Code.va(), ms, hnc64)
  +h_nf52 = {(%Equal.sym(Word(64n), Word.add(64n, Code.va(), ms), W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)), e_sum) :
      {N.full(52n, Sd.Word.high(12n, 52n, _)) == False{} : Bool};
    +sl12 = Sd.Word.low(12n, 20n, slo)
    +sm20 = Sd.Word.high(12n, 20n, slo)
    +ec = {Equal.trans(Word(64n), W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)),
      W.cat(32n, 32n, W.cat(12n, 20n, sl12, sm20), Sd.Word.pad(8n, 24n, h8)),
      W.cat(12n, 52n, sl12, W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8))),
      Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, z, Sd.Word.pad(8n, 24n, h8)), slo, W.cat(12n, 20n, sl12, sm20),
        Equal.sym(Word(32n), W.cat(12n, 20n, sl12, sm20), slo, W.cat.eta(12n, 20n, slo))),
      cat.assoc12(sl12, sm20, Sd.Word.pad(8n, 24n, h8))) :
      {W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)) == W.cat(12n, 52n, sl12, W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8))) : Word(64n)}}
    %Equal.sym(Word(64n), W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)), W.cat(12n, 52n, sl12, W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8))), ec) :
      {N.full(52n, Sd.Word.high(12n, 52n, _)) == False{} : Bool}
    %Equal.sym(Word(52n), Sd.Word.high(12n, 52n, W.cat(12n, 52n, sl12, W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8)))),
      W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8)),
      W.high.cat(12n, 52n, sl12, W.cat(20n, 32n, sm20, Sd.Word.pad(8n, 24n, h8)))) : {N.full(52n, _) == False{} : Bool}
    hi8.not_full(h8, sm20)) : {N.full(52n, Sd.Word.high(12n, 52n, Word.add(64n, Code.va(), ms))) == False{} : Bool}}
  +h_r4k_ge = round4k.ge(Word.add(64n, Code.va(), ms), h_nf52)
  +h_177 = {(%Equal.sym(Nat, Word.to_nat(64n, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7))), full,
      Equal.trans(Nat, Word.to_nat(64n, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7))), Word.to_nat(64n, N.from(64n, full)), full,
        Equal.cong(Word(64n), Nat, z => Word.to_nat(64n, z), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), N.from(64n, full),
          Equal.trans(Word(64n), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), ms, N.from(64n, full),
            Equal.sym(Word(64n), ms, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), e_ms_cat), e_ms_nat)),
        N.fits.eq(64n, full, hf64))) : {Nat.is_le(177n, _) == True{} : Bool};
    K.le.trans(177n, 2048n, full, {==}, h2k)) :
    {Nat.is_le(177n, Word.to_nat(64n, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)))) == True{} : Bool}}
  +h_en_sum = {(%Equal.sym(Word(64n), ms, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), e_ms_cat) :
      {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), _)) == True{} : Bool};
    add.code_va.ge_entry1(lo32, h7, h_177)) :
    {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), ms)) == True{} : Bool}}
  +h_en_end = u64.le.trans(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), ms), XM.Page.round4k(Word.add(64n, Code.va(), ms)), h_en_sum, h_r4k_ge)
  +h_gt_va = u64.gt.of_gt_le(Code.va(), Word.add(64n, Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, Code.va(), ms)), {==}, h_en_end)
  +h_le_data = {(%Equal.sym(Word(64n), Word.add(64n, Code.va(), ms), W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)), e_sum) :
      {XW.U64.le_u(XM.Page.round4k(_), Data.va()) == True{} : Bool};
    hi8.round4k.lt_data(slo, h7, c32)) :
    {XW.U64.le_u(XM.Page.round4k(Word.add(64n, Code.va(), ms)), Data.va()) == True{} : Bool}}
  ((h_ge, h_gt_va), (h_le_data, h_en_end))

# Main ELF64 loader theorem for Module.code
# -----------------------------------------

def and.true(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def or.true.l(a: Bool, +b: Bool, ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.or(_, b) == True{} : Bool}
  {==}

def u64.to_nat.full(+full: Nat, hf: {N.fits(64n, full) == True{} : Bool}) ->
  {Word.to_nat(64n, H.W64(Md.Nat.hi32(full), U32.from_nat(full))) == full : Nat}:
  Equal.trans(Nat, Word.to_nat(64n, H.W64(Md.Nat.hi32(full), U32.from_nat(full))), Word.to_nat(64n, N.from(64n, full)), full,
    Equal.cong(Word(64n), Nat, z => Word.to_nat(64n, z), H.W64(Md.Nat.hi32(full), U32.from_nat(full)), N.from(64n, full), EN.hi32.cat(full)),
    N.fits.eq(64n, full, hf))

def elf.hdr.ok(+lo: U32, +hi: U32, +bss: U32, +rest: Bs(), +flen: Nat, +argc: Word(64n),
  h176: {Nat.is_le(176n, flen) == True{} : Bool}) ->
  {XE.Elf.load.hdr(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), flen, argc,
    XE.File.u16(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 16n),
    XE.File.u16(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 18n),
    XE.File.u32(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 20n),
    XE.File.u64(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 24n),
    XE.File.u64(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 32n),
    XE.File.u16(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 52n),
    XE.File.u16(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 54n),
    XE.File.u16(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), 56n)) ==
   XE.Elf.finish(XE.Load.segs([
     XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)},
     XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)}
   ], Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest))), XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc) : Maybe<&2, XE.Loaded>}:
  +file = Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest)))
  +p0 = {XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(hi, lo), H.W64(hi, lo), H.W64(0, 4096)} : XE.Phdr}
  +p1 = {XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)} : XE.Phdr}
  %Equal.sym(Bool, Nat.is_le(176n, flen), True{}, h176) :
    {XE.Elf.load.check(_, file, XW.U64.from_nat(flen), Entry(), 64n, 2n, argc) ==
     XE.Elf.finish(XE.Load.segs([p0, p1], file, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc) : Maybe<&2, XE.Loaded>}
  %Equal.sym(Maybe<&2, List<&2, XE.Phdr>>, XE.Phdrs.parse(2n, List.drop(&2, Word(8n), file, 64n)), Some{[p0, p1]}, phdrs.parse(lo, hi, bss, rest)) :
    {XE.Elf.load.phdrs(_, file, XW.U64.from_nat(flen), Entry(), argc) ==
     XE.Elf.finish(XE.Load.segs([p0, p1], file, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc) : Maybe<&2, XE.Loaded>}
  {==}

def file.take.zero(xs: Bs()) -> {XE.File.take(xs, 0n, 0n) == Nil{} : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def load.segs.ok(+file: Bs(), +n: Nat, +full: Nat, +flen: Nat,
  hn: {N.fits(27n, n) == True{} : Bool},
  h2k: {Nat.is_le(2048n, full) == True{} : Bool},
  hfull_le_flen: {Nat.is_le(full, flen) == True{} : Bool},
  +hf39: {N.fits(39n, full) == True{} : Bool},
  +hc64: {N.fits(64n, flen) == True{} : Bool}) ->
  {XE.Load.segs([
     XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full)), H.W64(Md.Nat.hi32(full), U32.from_nat(full)), H.W64(0, 4096)},
     XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, Md.Bss.memsz(U32.from_nat(n))), H.W64(0, 4096)}
   ], file, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}) ==
   Some{XM.Mem{[Data.vma(Md.Bss.memsz(U32.from_nat(n))), Code.vma(U32.from_nat(full), Md.Nat.hi32(full))],
     XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} : Maybe<&2, XM.Mem>}:
  +hf64 = fits.weaken(39n, 25n, full, hf39)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +bss = Md.Bss.memsz(U32.from_nat(n))
  +ms0 = H.W64(hi, lo)
  +end0 = XM.Page.round4k(Word.add(64n, Code.va(), ms0))
  +v0 = Code.vma(lo, hi)
  +v1 = Data.vma(bss)
  +p1 = {XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)} : XE.Phdr}
  +bnds = code_seg.bounds(full, hf39, h2k)
  +b_l = K.p2.fst(
    K.P2({XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()) == True{} : Bool}, {XW.U64.gt_u(end0, Code.va()) == True{} : Bool}),
    K.P2({XW.U64.le_u(end0, Data.va()) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), end0) == True{} : Bool}),
    bnds)
  +b_r = K.p2.snd(
    K.P2({XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()) == True{} : Bool}, {XW.U64.gt_u(end0, Code.va()) == True{} : Bool}),
    K.P2({XW.U64.le_u(end0, Data.va()) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), end0) == True{} : Bool}),
    bnds)
  +h_ge0 = K.p2.fst({XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()) == True{} : Bool}, {XW.U64.gt_u(end0, Code.va()) == True{} : Bool}, b_l)
  +h_gt0 = K.p2.snd({XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()) == True{} : Bool}, {XW.U64.gt_u(end0, Code.va()) == True{} : Bool}, b_l)
  +h_le_data0 = K.p2.fst({XW.U64.le_u(end0, Data.va()) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), end0) == True{} : Bool}, b_r)
  +h_le_max0 = u64.le.trans(end0, Data.va(), XE.User.max_va(), h_le_data0, {==})
  +e_ms0_add = EN.zero.adc(64n, ms0)
  +h_fs_le_ms = {(%Equal.sym(Cmp, Word.cmp(64n, ms0, ms0), EQ{}, X.cmp.refl(64n, ms0)) : {Cmp.is_le(_) == True{} : Bool}; {==}) : {XW.U64.le_u(ms0, ms0) == True{} : Bool}}
  +h_off_ge0 = {(%Equal.sym(Word(64n), Word.add(64n, H.W64(0, 0), ms0), ms0, e_ms0_add) : {XW.U64.ge_u(_, H.W64(0, 0)) == True{} : Bool}; u64.ge.zero(ms0)) :
    {XW.U64.ge_u(Word.add(64n, H.W64(0, 0), ms0), H.W64(0, 0)) == True{} : Bool}}
  +h_off_le_fl = {(%Equal.sym(Word(64n), Word.add(64n, H.W64(0, 0), ms0), ms0, e_ms0_add) : {XW.U64.le_u(_, XW.U64.from_nat(flen)) == True{} : Bool};
    %Equal.sym(Bool, XW.U64.le_u(ms0, XW.U64.from_nat(flen)), Nat.is_le(Word.to_nat(64n, ms0), Word.to_nat(64n, XW.U64.from_nat(flen))), X.u64.le.nat(ms0, XW.U64.from_nat(flen))) : {_ == True{} : Bool};
    %Equal.sym(Nat, Word.to_nat(64n, ms0), full, u64.to_nat.full(full, hf64)) : {Nat.is_le(_, Word.to_nat(64n, XW.U64.from_nat(flen))) == True{} : Bool};
    %Equal.sym(Nat, Word.to_nat(64n, N.from(64n, flen)), flen, N.fits.eq(64n, flen, hc64)) : {Nat.is_le(full, _) == True{} : Bool};
    hfull_le_flen) : {XW.U64.le_u(Word.add(64n, H.W64(0, 0), ms0), XW.U64.from_nat(flen)) == True{} : Bool}}
  +ok0 = and.true(XW.U64.le_u(ms0, ms0),
    Bool.and(XW.U64.ge_u(Word.add(64n, H.W64(0, 0), ms0), H.W64(0, 0)),
      Bool.and(XW.U64.le_u(Word.add(64n, H.W64(0, 0), ms0), XW.U64.from_nat(flen)),
        Bool.and(XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()),
          Bool.and(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{}))))),
    h_fs_le_ms,
    and.true(XW.U64.ge_u(Word.add(64n, H.W64(0, 0), ms0), H.W64(0, 0)),
      Bool.and(XW.U64.le_u(Word.add(64n, H.W64(0, 0), ms0), XW.U64.from_nat(flen)),
        Bool.and(XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()),
          Bool.and(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{})))),
      h_off_ge0,
      and.true(XW.U64.le_u(Word.add(64n, H.W64(0, 0), ms0), XW.U64.from_nat(flen)),
        Bool.and(XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()),
          Bool.and(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{}))),
        h_off_le_fl,
        and.true(XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()),
          Bool.and(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{})),
          h_ge0,
          and.true(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{}), h_gt0,
            and.true(XW.U64.le_u(end0, XE.User.max_va()), True{}, h_le_max0, {==}))))))
  +e_data_add = data.add(bss)
  +e_data_end = data.end(U32.from_nat(n))
  +e_data_vlen = data.vlen(bss)
  +h_bss_gt0 = {(%EN.u32.gt.bits(bss) : {_ == True{} : Bool}; EN.bss.pos(n, hn)) :
    {Cmp.is_gt(Word.cmp(32n, H.bits(bss), Word.zero(32n))) == True{} : Bool}}
  +h_va1_ge = {(%Equal.sym(Word(64n), Word.add(64n, Data.va(), H.W64(0, bss)), H.W64(256, bss), e_data_add) : {XW.U64.ge_u(_, Data.va()) == True{} : Bool};
    %Equal.sym(Cmp, Word.cmp(64n, H.W64(256, bss), Data.va()), W.seq(EQ{}, Word.cmp(32n, H.bits(bss), Word.zero(32n))),
      W.cmp.cat(32n, 32n, H.bits(bss), Word.zero(32n), H.bits(256), H.bits(256))) : {Cmp.is_ge(_) == True{} : Bool};
    EN.cmp.ge.zero(32n, H.bits(bss))) : {XW.U64.ge_u(Word.add(64n, Data.va(), H.W64(0, bss)), Data.va()) == True{} : Bool}}
  +h_end1_gt = {(%Equal.sym(Word(64n), XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), H.W64(256, bss), e_data_end) : {XW.U64.gt_u(_, Data.va()) == True{} : Bool};
    %Equal.sym(Cmp, Word.cmp(64n, H.W64(256, bss), Data.va()), W.seq(EQ{}, Word.cmp(32n, H.bits(bss), Word.zero(32n))),
      W.cmp.cat(32n, 32n, H.bits(bss), Word.zero(32n), H.bits(256), H.bits(256))) : {Cmp.is_gt(_) == True{} : Bool};
    h_bss_gt0) : {XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()) == True{} : Bool}}
  +h_end1_max = {(%Equal.sym(Word(64n), XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), H.W64(256, bss), e_data_end) : {XW.U64.le_u(_, XE.User.max_va()) == True{} : Bool};
    %Equal.sym(Cmp, Word.cmp(64n, H.W64(256, bss), XE.User.max_va()), W.seq(LT{}, Word.cmp(32n, H.bits(bss), Word.zero(32n))),
      W.cmp.cat(32n, 32n, H.bits(bss), Word.zero(32n), H.bits(256), H.bits(28672))) : {Cmp.is_le(_) == True{} : Bool};
    {==}) : {XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()) == True{} : Bool}}
  +h_disj = {or.true.l(XW.U64.le_u(Word.add(64n, Code.va(), Word.sub(64n, end0, Code.va())), Data.va()),
    XW.U64.le_u(Word.add(64n, Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va())), Code.va()),
    (%Equal.sym(Word(64n), Word.add(64n, Code.va(), Word.sub(64n, end0, Code.va())), end0, add.sub.cancel(64n, Code.va(), end0)) : {XW.U64.le_u(_, Data.va()) == True{} : Bool}; h_le_data0)) :
    {XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}) == True{} : Bool}}
  +ok1 = and.true(XW.U64.le_u(H.W64(0, 0), H.W64(0, bss)),
    Bool.and(XW.U64.le_u(H.W64(0, 0), XW.U64.from_nat(flen)),
      Bool.and(XW.U64.ge_u(Word.add(64n, Data.va(), H.W64(0, bss)), Data.va()),
        Bool.and(XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
          Bool.and(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
            Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{}))))),
    u64.le.of_ge_zero(H.W64(0, bss)),
    and.true(XW.U64.le_u(H.W64(0, 0), XW.U64.from_nat(flen)),
      Bool.and(XW.U64.ge_u(Word.add(64n, Data.va(), H.W64(0, bss)), Data.va()),
        Bool.and(XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
          Bool.and(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
            Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{})))),
      u64.le.of_ge_zero(XW.U64.from_nat(flen)),
      and.true(XW.U64.ge_u(Word.add(64n, Data.va(), H.W64(0, bss)), Data.va()),
        Bool.and(XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
          Bool.and(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
            Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{}))),
        h_va1_ge,
        and.true(XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
          Bool.and(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
            Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{})),
          h_end1_gt,
          and.true(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
            Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{}),
            h_end1_max,
            and.true(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{}, h_disj, {==}))))))
  +e_v1 = Equal.cong(Word(64n), XM.Vma, z => XM.Vma{Data.va(), z, True{}, True{}, False{}},
    Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
    H.W64(0, bss),
    Equal.trans(Word(64n), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), Word.sub(64n, H.W64(256, bss), Data.va()), H.W64(0, bss),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, Data.va()), XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), H.W64(256, bss), e_data_end),
      e_data_vlen))
  %Equal.sym(Bool,
    Bool.and(XW.U64.le_u(ms0, ms0),
      Bool.and(XW.U64.ge_u(Word.add(64n, H.W64(0, 0), ms0), H.W64(0, 0)),
        Bool.and(XW.U64.le_u(Word.add(64n, H.W64(0, 0), ms0), XW.U64.from_nat(flen)),
          Bool.and(XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()),
            Bool.and(XW.U64.gt_u(end0, Code.va()), Bool.and(XW.U64.le_u(end0, XE.User.max_va()), True{})))))),
    True{}, ok0) :
    {XE.Load.seg.if(_, u => XE.Load.segs([p1], file, XW.U64.from_nat(flen), [v0], XM.Bytes.write_list(XE.File.take(file, 0n, Word.to_nat(64n, ms0)), XM.Bytes.zero{}, Code.va()))) ==
      Some{XM.Mem{[v1, v0], XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} : Maybe<&2, XM.Mem>}
  %Equal.sym(Bool,
    Bool.and(XW.U64.le_u(H.W64(0, 0), H.W64(0, bss)),
      Bool.and(XW.U64.le_u(H.W64(0, 0), XW.U64.from_nat(flen)),
        Bool.and(XW.U64.ge_u(Word.add(64n, Data.va(), H.W64(0, bss)), Data.va()),
          Bool.and(XW.U64.gt_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()),
            Bool.and(XW.U64.le_u(XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), XE.User.max_va()),
              Bool.and(XE.Vma.disjoint(v0, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}), True{})))))),
    True{}, ok1) :
    {XE.Load.seg.if(_, u => Some{XM.Mem{[XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}, v0], XM.Bytes.write_list(XE.File.take(file, 0n, 0n), XM.Bytes.write_list(XE.File.take(file, 0n, Word.to_nat(64n, ms0)), XM.Bytes.zero{}, Code.va()), Data.va()), XM.Mmap.start()}}) ==
      Some{XM.Mem{[v1, v0], XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} : Maybe<&2, XM.Mem>}
  %Equal.sym(Bs(), XE.File.take(file, 0n, 0n), Nil{}, file.take.zero(file)) :
    {Some{XM.Mem{[XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}, v0], XM.Bytes.write_list(_, XM.Bytes.write_list(XE.File.take(file, 0n, Word.to_nat(64n, ms0)), XM.Bytes.zero{}, Code.va()), Data.va()), XM.Mmap.start()}} ==
      Some{XM.Mem{[v1, v0], XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} : Maybe<&2, XM.Mem>}
  %Equal.sym(XM.Vma, XM.Vma{Data.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, Data.va(), H.W64(0, bss))), Data.va()), True{}, True{}, False{}}, v1, e_v1) :
    {Some{XM.Mem{[_, v0], XM.Bytes.write_list(XE.File.take(file, 0n, Word.to_nat(64n, ms0)), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} ==
      Some{XM.Mem{[v1, v0], XM.Bytes.write_list(XE.File.take(file, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}} : Maybe<&2, XM.Mem>}
  Equal.cong(Nat, Maybe<&2, XM.Mem>, k => Some{XM.Mem{[v1, v0], XM.Bytes.write_list(XE.File.take(file, 0n, k), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}},
    Word.to_nat(64n, ms0), full, u64.to_nat.full(full, hf64))

def elf.finish.ok(+bss: U32, +lo: U32, +hi: U32, +bs: XM.Bytes, +argc: Word(64n),
  hen: {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, Code.va(), H.W64(hi, lo)))) == True{} : Bool}) ->
  {XE.Elf.finish(Some{XM.Mem{[Data.vma(bss), Code.vma(lo, hi)], bs, XM.Mmap.start()}}, Entry(), argc) ==
   Some{XE.Loaded{Entry(), XE.Stack.rsp(), XM.Mem{[Stack.vma(), Data.vma(bss), Code.vma(lo, hi)], XM.Bytes.write_list(XW.U64.to_bytes8(argc), bs, XE.Stack.rsp()), XM.Mmap.start()}}} : Maybe<&2, XE.Loaded>}:
  +end0 = XM.Page.round4k(Word.add(64n, Code.va(), H.W64(hi, lo)))
  +h_can = {(%Equal.sym(Word(64n), Word.add(64n, Code.va(), Word.sub(64n, end0, Code.va())), end0, add.sub.cancel(64n, Code.va(), end0)) :
      {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), _) == True{} : Bool}; hen) :
    {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), Word.sub(64n, end0, Code.va()))) == True{} : Bool}}
  +mem2: XM.Mem = XM.Mem{[Stack.vma(), Data.vma(bss), Code.vma(lo, hi)], XM.Bytes.write_list(XW.U64.to_bytes8(argc), bs, XE.Stack.rsp()), XM.Mmap.start()}
  %Equal.sym(Bool, XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), Word.add(64n, Code.va(), Word.sub(64n, end0, Code.va()))), True{}, h_can) :
    {XE.Elf.finish.if(Bool.or(False{}, Bool.or(_, False{})), Entry(), mem2) == Some{XE.Loaded{Entry(), XE.Stack.rsp(), mem2}} : Maybe<&2, XE.Loaded>}
  {==}

def elf.load.go(+n: Nat, +full: Nat, +flen: Nat, +rest: Bs(), +file: Bs(), +argc: Word(64n),
  +ef: {file == Md.Elf.ehdr(Md.Elf.ph0(U32.from_nat(full), Md.Nat.hi32(full), Md.Elf.ph1(Md.Bss.memsz(U32.from_nat(n)), rest))) : Bs()},
  elen: {List.length(&2, Word(8n), file) == flen : Nat},
  hn: {N.fits(27n, n) == True{} : Bool},
  +h2k: {Nat.is_le(2048n, full) == True{} : Bool},
  h176: {Nat.is_le(176n, flen) == True{} : Bool},
  hfull_le_flen: {Nat.is_le(full, flen) == True{} : Bool},
  +hf39: {N.fits(39n, full) == True{} : Bool},
  +hc64: {N.fits(64n, flen) == True{} : Bool}) ->
  {XE.Elf.load(file, argc) == Some{XE.Loaded{Entry(), XE.Stack.rsp(), Loaded.mem.of(n, full, file, argc)}} : Maybe<&2, XE.Loaded>}:
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +bss = Md.Bss.memsz(U32.from_nat(n))
  +f0 = Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, rest)))
  +ms0 = H.W64(hi, lo)
  +end0 = XM.Page.round4k(Word.add(64n, Code.va(), ms0))
  +bnds = code_seg.bounds(full, hf39, h2k)
  +b_r = K.p2.snd(
    K.P2({XW.U64.ge_u(Word.add(64n, Code.va(), ms0), Code.va()) == True{} : Bool}, {XW.U64.gt_u(end0, Code.va()) == True{} : Bool}),
    K.P2({XW.U64.le_u(end0, Data.va()) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), end0) == True{} : Bool}),
    bnds)
  +h_en0 = K.p2.snd({XW.U64.le_u(end0, Data.va()) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, Entry(), XW.U64.one()), end0) == True{} : Bool}, b_r)
  +p0 = {XE.Phdr{H.bits(1), H.bits(5), H.W64(0, 0), Code.va(), ms0, ms0, H.W64(0, 4096)} : XE.Phdr}
  +p1 = {XE.Phdr{H.bits(1), H.bits(6), H.W64(0, 0), Data.va(), H.W64(0, 0), H.W64(0, bss), H.W64(0, 4096)} : XE.Phdr}
  %Equal.sym(Bs(), file, f0, ef) : {XE.Elf.load(_, argc) == Some{XE.Loaded{Entry(), XE.Stack.rsp(), Loaded.mem.of(n, full, _, argc)}} : Maybe<&2, XE.Loaded>}
  +elen0 = {(%ef : {List.length(&2, Word(8n), _) == flen : Nat}; elen) : {List.length(&2, Word(8n), f0) == flen : Nat}}
  +e1 = {(%Equal.sym(Nat, List.length(&2, Word(8n), f0), flen, elen0) :
      {XE.Elf.load.hdr(f0, _, argc, XE.File.u16(f0, 16n), XE.File.u16(f0, 18n), XE.File.u32(f0, 20n), XE.File.u64(f0, 24n), XE.File.u64(f0, 32n), XE.File.u16(f0, 52n), XE.File.u16(f0, 54n), XE.File.u16(f0, 56n)) ==
       XE.Elf.finish(XE.Load.segs([p0, p1], f0, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc) : Maybe<&2, XE.Loaded>};
    elf.hdr.ok(lo, hi, bss, rest, flen, argc, h176)) :
    {XE.Elf.load(f0, argc) == XE.Elf.finish(XE.Load.segs([p0, p1], f0, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc) : Maybe<&2, XE.Loaded>}}
  +e2 = Equal.cong(Maybe<&2, XM.Mem>, Maybe<&2, XE.Loaded>, m => XE.Elf.finish(m, Entry(), argc),
    XE.Load.segs([p0, p1], f0, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}),
    Some{XM.Mem{[Data.vma(bss), Code.vma(lo, hi)], XM.Bytes.write_list(XE.File.take(f0, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}},
    load.segs.ok(f0, n, full, flen, hn, h2k, hfull_le_flen, hf39, hc64))
  +e3 = elf.finish.ok(bss, lo, hi, XM.Bytes.write_list(XE.File.take(f0, 0n, full), XM.Bytes.zero{}, Code.va()), argc, h_en0)
  Equal.trans(Maybe<&2, XE.Loaded>, XE.Elf.load(f0, argc),
    XE.Elf.finish(XE.Load.segs([p0, p1], f0, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc),
    Some{XE.Loaded{Entry(), XE.Stack.rsp(), Loaded.mem.of(n, full, f0, argc)}},
    e1,
    Equal.trans(Maybe<&2, XE.Loaded>,
      XE.Elf.finish(XE.Load.segs([p0, p1], f0, XW.U64.from_nat(flen), Nil{}, XM.Bytes.zero{}), Entry(), argc),
      XE.Elf.finish(Some{XM.Mem{[Data.vma(bss), Code.vma(lo, hi)], XM.Bytes.write_list(XE.File.take(f0, 0n, full), XM.Bytes.zero{}, Code.va()), XM.Mmap.start()}}, Entry(), argc),
      Some{XE.Loaded{Entry(), XE.Stack.rsp(), Loaded.mem.of(n, full, f0, argc)}},
      e2, e3))

def elf.load(+n: Nat, +size: Nat, +code: Bs(), +file: Bs(), +argc: Word(64n),
  +ef: {file == Md.Module.code(n, size, code) : Bs()},
  hn: {N.fits(27n, n) == True{} : Bool},
  hs: {Nat.is_le(size, List.length(&2, Word(8n), code)) == True{} : Bool},
  +hf39: {N.fits(39n, Nat.add(2048n, size)) == True{} : Bool},
  +hc64: {N.fits(64n, Nat.add(2048n, List.length(&2, Word(8n), code))) == True{} : Bool}) ->
  {XE.Elf.load(file, argc) == Some{XE.Loaded{Entry(), XE.Stack.rsp(), Loaded.mem.of(n, Nat.add(size, 2048n), file, argc)}} : Maybe<&2, XE.Loaded>}:
  +full = Nat.add(size, 2048n)
  +len_c = List.length(&2, Word(8n), code)
  +flen = Nat.add(len_c, 2048n)
  +ec_s = K.add.comm(2048n, size)
  +ec_l = K.add.comm(2048n, len_c)
  +hfull_le_flen = {(%ec_s : {Nat.is_le(_, flen) == True{} : Bool};
    %ec_l : {Nat.is_le(Nat.add(2048n, size), _) == True{} : Bool};
    K.le.mono(2048n, size, len_c, hs)) : {Nat.is_le(full, flen) == True{} : Bool}}
  +hf39_c = {(%ec_s : {N.fits(39n, _) == True{} : Bool}; hf39) : {N.fits(39n, full) == True{} : Bool}}
  +hc64_c = {(%ec_l : {N.fits(64n, _) == True{} : Bool}; hc64) : {N.fits(64n, flen) == True{} : Bool}}
  +h2k = {(%ec_s : {Nat.is_le(2048n, _) == True{} : Bool}; K.le.add(2048n, size)) : {Nat.is_le(2048n, full) == True{} : Bool}}
  +h176 = {(%ec_l : {Nat.is_le(176n, _) == True{} : Bool}; K.le.trans(176n, 2048n, Nat.add(2048n, len_c), {==}, K.le.add(2048n, len_c))) : {Nat.is_le(176n, flen) == True{} : Bool}}
  +elen = {(%Equal.sym(Bs(), file, Md.Module.code(n, size, code), ef) : {List.length(&2, Word(8n), _) == flen : Nat};
    Equal.trans(Nat, List.length(&2, Word(8n), Md.Module.code(n, size, code)), Nat.add(2048n, len_c), flen, module_code.len(n, size, code), ec_l)) :
    {List.length(&2, Word(8n), file) == flen : Nat}}
  +rest = Md.Stub.pre(Md.Put.u32(U32.from_nat(n), Md.Stub.post(Md.Elf.pad(code))))
  elf.load.go(n, full, flen, rest, file, argc, ef, elen, hn, h2k, h176, hfull_le_flen, hf39_c, hc64_c)
