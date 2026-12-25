# Link: X86 ELF startup, function-table init, initial mmaps, __write_all, and exits
# ==================================================================================
#
# Proves:
# 1. CodeSpan extraction from El.Loaded.bytes for Stub.pre, Put.u32(nu), all logical
#    sections of Stub.post (Prologue, FnLoop, Mmaps, Branch, Batch, Session, Exit,
#    WriteAll, Grow, FlatGrow), and Lb.Slots.bytes at St.Slots.va() (0x400800).
# 2. Concrete-register stepping helpers over arbitrary VMA lists ending in Code.vma.
# 3. _start prologue (0x4000B0..0x400148): initializes Data/BSS globals, r14, rsi, rdi, r8.
# 4. .Lfn_loop (0x400149..0x400171): populates FnTab and establishes Wd.SlotsAt.
# 5. Initial mmap(17) + mmap(1) (0x400172..0x4001d5): exits(1) if pages < 17, else
#    reaches 0x4001d6 with Wd.StoreRel, Wd.FnWorld, and Iv.PinnedRegs.
# 6. Exit paths (0x4003fe..0x400417) and __write_all (0x400418..0x40043c).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/impl.bend as X8
import ../../shared/bytes.bend as By
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/table.bend as Tb
import ../../shared/wasm/inst.bend as InW
import ../../shared/wasm/grow.bend as Gw
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/elf_num.bend as EN
import ../../shared/x86/elf.bend as El
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./valid.bend as Va
import ./fine.bend as Fi
import ./laid_bytes.bend as Lb
import ./x86_emit.bend as Xe
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_ctrl.bend as Ct
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_sim.bend as Sm
import ./x86_init.bend as Xi

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 1. Logical stub byte slices & CodeSpan extraction from El.Loaded.bytes
# ---------------------------------------------------------------------------

def Stub.pre18() -> Bs():
  By.Puts([72, 139, 28, 36, 73, 191, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 95, 88], Nil{})

def Stub.mov_r10(+nu: U32) -> Bs():
  By.Puts([65, 186], Md.Put.u32(nu, Nil{}))

def Stub.prologue() -> Bs():
  By.Puts([
    77, 137, 87, 80, 72, 141, 5, 106, 3, 0, 0, 73, 137, 71, 96, 72, 141, 5, 204, 3, 0, 0, 73, 137, 71, 104,
    73, 199, 7, 0, 32, 0, 0, 73, 199, 71, 8, 0, 30, 16, 0, 73, 199, 71, 16, 0, 32, 16, 0, 73, 199, 71, 24, 0, 32, 48, 0,
    73, 199, 71, 32, 0, 32, 16, 0, 73, 199, 71, 40, 0, 32, 48, 0, 73, 199, 71, 48, 0, 0, 17, 0,
    72, 184, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 71, 56, 73, 199, 71, 64, 17, 0, 0, 0, 73, 199, 71, 72, 1, 0, 0, 0,
    77, 141, 183, 0, 0, 16, 0, 190, 0, 8, 64, 0, 49, 255, 77, 139, 71, 80
  ], Nil{})

def Stub.fn_loop() -> Bs():
  By.Puts([
    76, 57, 199, 115, 36, 72, 139, 6, 139, 86, 8, 72, 141, 78, 16, 73, 137, 249, 73, 193, 225, 4,
    75, 137, 12, 14, 75, 137, 84, 14, 8, 72, 141, 116, 6, 16, 72, 255, 199, 235, 215
  ], Nil{})

def Stub.mmaps() -> Bs():
  By.Puts([
    49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 97, 2, 0, 0, 73, 137, 196,
    49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197
  ], Nil{})

def Stub.branch() -> Bs():
  By.Puts([73, 131, 127, 88, 1, 15, 135, 20, 1, 0, 0], Nil{})

def Stub.batch() -> Bs():
  By.Puts([
    49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 242, 1, 0, 0, 72, 137, 197,
    187, 0, 0, 1, 0, 69, 49, 192, 73, 57, 216, 114, 41, 72, 137, 239, 72, 137, 222, 72, 141, 20, 27,
    65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 191, 1, 0, 0,
    72, 137, 197, 72, 1, 219, 49, 255, 74, 141, 116, 5, 0, 72, 137, 218, 76, 41, 194, 49, 192, 15, 5,
    72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 228, 72, 61, 1, 240, 255, 255, 15, 131, 145, 1, 0, 0,
    73, 1, 192, 235, 165, 85, 83, 65, 80, 72, 131, 236, 8, 76, 137, 192, 65, 187, 112, 1, 0, 0,
    67, 255, 20, 30, 72, 131, 196, 8, 65, 88, 91, 93, 72, 131, 248, 255, 15, 132, 101, 1, 0, 0,
    65, 137, 193, 75, 141, 60, 12, 49, 201, 76, 57, 193, 115, 12, 138, 84, 13, 0, 136, 20, 15, 72, 255, 193, 235, 239,
    72, 137, 239, 72, 137, 222, 184, 11, 0, 0, 0, 15, 5, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0,
    67, 255, 20, 30, 72, 133, 192, 15, 133, 49, 1, 0, 0, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230,
    232, 42, 1, 0, 0, 49, 255, 233, 28, 1, 0, 0
  ], Nil{})

def Stub.session() -> Bs():
  By.Puts([
    72, 131, 236, 16, 72, 137, 229, 69, 49, 192, 73, 131, 248, 4, 115, 63, 49, 255, 74, 141, 116, 5, 0,
    72, 199, 194, 4, 0, 0, 0, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 218,
    72, 61, 1, 240, 255, 255, 15, 131, 209, 0, 0, 0, 73, 1, 192, 235, 201, 77, 133, 192, 15, 132, 191, 0, 0, 0,
    233, 190, 0, 0, 0, 68, 139, 69, 0, 72, 131, 196, 16, 65, 80, 72, 131, 236, 8, 76, 137, 192,
    65, 187, 112, 1, 0, 0, 67, 255, 20, 30, 72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0,
    65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218,
    49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99,
    72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30, 72, 137, 195,
    72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16,
    65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
  ], Nil{})

def Stub.exit() -> Bs():
  By.Puts([49, 255, 235, 15, 191, 1, 0, 0, 0, 235, 8, 72, 137, 223, 235, 3, 72, 137, 199, 184, 231, 0, 0, 0, 15, 5], Nil{})

def Stub.write_all() -> Bs():
  By.Puts([
    72, 133, 210, 116, 31, 191, 1, 0, 0, 0, 184, 1, 0, 0, 0, 15, 5, 72, 131, 248, 252, 116, 238,
    72, 133, 192, 126, 206, 72, 1, 198, 72, 41, 194, 117, 225, 195
  ], Nil{})

def stub_pre.eq(+nu: U32, +r: Bs()) ->
  {Md.Stub.pre(Md.Put.u32(nu, r)) == K.app(Word(8n), Stub.pre18(), K.app(Word(8n), Stub.mov_r10(nu), r)) : Bs()}:
  {==}

def stub_post.eq(+r: Bs()) ->
  {Md.Stub.post(r) ==
   K.app(Word(8n), Stub.prologue(),
   K.app(Word(8n), Stub.fn_loop(),
   K.app(Word(8n), Stub.mmaps(),
   K.app(Word(8n), Stub.branch(),
   K.app(Word(8n), Stub.batch(),
   K.app(Word(8n), Stub.session(),
   K.app(Word(8n), Stub.exit(),
   K.app(Word(8n), Stub.write_all(),
   K.app(Word(8n), Ct.Grow.bytes(False{}),
   K.app(Word(8n), Ct.Grow.bytes(True{}), r)))))))))) : Bs()}:
  {==}

def list_take.zero(ys: Bs()) -> {List.take(&2, Word(8n), ys, 0n) == Nil{} : Bs()}:
  match ys:
    case Nil{}: {==}
    case Con{_, _}: {==}

def list_take.app(xs: Bs(), +ys: Bs()) ->
  {List.take(&2, Word(8n), K.app(Word(8n), xs, ys), List.length(&2, Word(8n), xs)) == xs : Bs()}:
  match xs:
    case Nil{}: list_take.zero(ys)
    case Con{+b, +rest}:
      Equal.cong(Bs(), Bs(), z => Con{b, z},
        List.take(&2, Word(8n), K.app(Word(8n), rest, ys), List.length(&2, Word(8n), rest)), rest, list_take.app(rest, ys))

def times.app(n: Nat, +b: U32, +r: Bs()) ->
  {Md.Puts.times(n, b, r) == K.app(Word(8n), Md.Puts.times(n, b, Nil{}), r) : Bs()}:
  match n:
    case 0n: {==}
    case 1n++p:
      Equal.cong(Bs(), Bs(), z => By.Put(b, z), Md.Puts.times(p, b, r), K.app(Word(8n), Md.Puts.times(p, b, Nil{}), r), times.app(p, b, r))

def Elf.prefix(+lo: U32, +hi: U32, +bss: U32, +nu: U32) -> Bs():
  Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(Nil{})))))))

def elf_prefix.len(+lo: U32, +hi: U32, +bss: U32, +nu: U32) ->
  {List.length(&2, Word(8n), Elf.prefix(lo, hi, bss, nu)) == 2048n : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(1303n, z), List.length(&2, Word(8n), Md.Elf.pad(Nil{})), 745n,
    Equal.trans(Nat, List.length(&2, Word(8n), Md.Elf.pad(Nil{})), Nat.add(745n, 0n), 745n, El.times.len(745n, 0, Nil{}), K.add.zero(745n)))

def elf_hdr.len(+lo: U32, +hi: U32, +bss: U32) ->
  {List.length(&2, Word(8n), Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Nil{})))) == 176n : Nat}:
  {==}

def elf_hdr.app(+lo: U32, +hi: U32, +bss: U32, +r: Bs()) ->
  {Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, r))) == K.app(Word(8n), Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Nil{}))), r) : Bs()}:
  {==}

def module_code.app(+nf: Nat, +size: Nat, +code: Bs()) ->
  {Md.Module.code(nf, size, code) ==
   K.app(Word(8n), Elf.prefix(U32.from_nat(Nat.add(size, 2048n)), Md.Nat.hi32(Nat.add(size, 2048n)), Md.Bss.memsz(U32.from_nat(nf)), U32.from_nat(nf)), code) : Bs()}:
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +e_pad = times.app(745n, 0, code)
  +e_post = Equal.trans(Bs(),
    Md.Stub.post(Md.Elf.pad(code)),
    K.app(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(code)),
    K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code),
    Equal.trans(Bs(),
      Md.Stub.post(Md.Elf.pad(code)),
      K.app(Word(8n), Stub.prologue(), K.app(Word(8n), Stub.fn_loop(), K.app(Word(8n), Stub.mmaps(), K.app(Word(8n), Stub.branch(), K.app(Word(8n), Stub.batch(), K.app(Word(8n), Stub.session(), K.app(Word(8n), Stub.exit(), K.app(Word(8n), Stub.write_all(), K.app(Word(8n), Ct.Grow.bytes(False{}), K.app(Word(8n), Ct.Grow.bytes(True{}), Md.Elf.pad(code))))))))))),
      K.app(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(code)),
      stub_post.eq(Md.Elf.pad(code)),
      {==}),
    Equal.trans(Bs(),
      K.app(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(code)),
      K.app(Word(8n), Md.Stub.post(Nil{}), K.app(Word(8n), Md.Elf.pad(Nil{}), code)),
      K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), Md.Stub.post(Nil{}), z), Md.Elf.pad(code), K.app(Word(8n), Md.Elf.pad(Nil{}), code), e_pad),
      Equal.sym(Bs(), K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code), K.app(Word(8n), Md.Stub.post(Nil{}), K.app(Word(8n), Md.Elf.pad(Nil{}), code)),
        Equal.trans(Bs(), K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code), K.app(Word(8n), K.app(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(Nil{})), code), K.app(Word(8n), Md.Stub.post(Nil{}), K.app(Word(8n), Md.Elf.pad(Nil{}), code)),
          Equal.cong(Bs(), Bs(), z => K.app(Word(8n), z, code), Md.Stub.post(Md.Elf.pad(Nil{})), K.app(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(Nil{})), {==}),
          K.app.assoc(Word(8n), Md.Stub.post(Nil{}), Md.Elf.pad(Nil{}), code)))))
  +e_pre = Equal.trans(Bs(),
    Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(code)))),
    Md.Stub.pre(Md.Put.u32(nu, K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code))),
    K.app(Word(8n), Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(Nil{})))), code),
    Equal.cong(Bs(), Bs(), z => Md.Stub.pre(Md.Put.u32(nu, z)), Md.Stub.post(Md.Elf.pad(code)), K.app(Word(8n), Md.Stub.post(Md.Elf.pad(Nil{})), code), e_post),
    {==})
  Equal.trans(Bs(),
    Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(code))))))),
    Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, K.app(Word(8n), Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(Nil{})))), code)))),
    K.app(Word(8n), Elf.prefix(lo, hi, bss, nu), code),
    Equal.cong(Bs(), Bs(), z => Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, z))),
      Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(code)))), K.app(Word(8n), Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(Nil{})))), code), e_pre),
    {==})

def k_app.len(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, K.app(A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, K.app(A, rest, ys)), Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), k_app.len(A, rest, ys))

def file_take.module_code(+nf: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs()) ->
  {XEl.File.take(Md.Module.code(nf, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), Lb.Slots.bytes(ss, n, tail)), 0n,
     Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)) ==
   K.app(Word(8n),
     Elf.prefix(U32.from_nat(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
       Md.Nat.hi32(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
       Md.Bss.memsz(U32.from_nat(nf)), U32.from_nat(nf)),
     Lb.Slots.bytes(ss, n, Nil{})) : Bs()}:
  +sb = Lb.Slots.bytes(ss, n, Nil{})
  +size = List.length(&2, Word(8n), sb)
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +pfx = Elf.prefix(lo, hi, bss, nu)
  +ef = Equal.trans(Bs(),
    Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail)),
    K.app(Word(8n), pfx, Lb.Slots.bytes(ss, n, tail)),
    K.app(Word(8n), K.app(Word(8n), pfx, sb), tail),
    module_code.app(nf, size, Lb.Slots.bytes(ss, n, tail)),
    Equal.trans(Bs(),
      K.app(Word(8n), pfx, Lb.Slots.bytes(ss, n, tail)),
      K.app(Word(8n), pfx, K.app(Word(8n), sb, tail)),
      K.app(Word(8n), K.app(Word(8n), pfx, sb), tail),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), pfx, z), Lb.Slots.bytes(ss, n, tail), K.app(Word(8n), sb, tail), Lb.slots.bytes.app(ss, n, tail)),
      Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), pfx, sb), tail), K.app(Word(8n), pfx, K.app(Word(8n), sb, tail)), K.app.assoc(Word(8n), pfx, sb, tail))))
  +elen = Equal.trans(Nat,
    List.length(&2, Word(8n), K.app(Word(8n), pfx, sb)),
    Nat.add(List.length(&2, Word(8n), pfx), size),
    full,
    k_app.len(Word(8n), pfx, sb),
    Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), pfx), size), Nat.add(2048n, size), full,
      Equal.cong(Nat, Nat, z => Nat.add(z, size), List.length(&2, Word(8n), pfx), 2048n, elf_prefix.len(lo, hi, bss, nu)),
      K.add.comm(2048n, size)))
  %Equal.sym(Bs(), Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail)), K.app(Word(8n), K.app(Word(8n), pfx, sb), tail), ef) :
    {List.take(&2, Word(8n), _, full) == K.app(Word(8n), pfx, sb) : Bs()}
  %elen : {List.take(&2, Word(8n), K.app(Word(8n), K.app(Word(8n), pfx, sb), tail), _) == K.app(Word(8n), pfx, sb) : Bs()}
  list_take.app(K.app(Word(8n), pfx, sb), tail)

# Pure bit-vector CodeSpan extraction from XM.Bytes.write_list(bs, m_init, va)
def seq.lt_hi_of_ge0(c1: Cmp, c2: Cmp, h: {Cmp.is_ge(c2) == True{} : Bool}) ->
  {Cmp.is_lt(W.seq(c1, c2)) == Cmp.is_lt(c1) : Bool}:
  match c1 c2 h:
    case LT{} _ _: {==}
    case GT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case EQ{} LT{} h0: K.ff({True{} == False{} : Bool}, h0)

def u32.lt_256.of_lt_data(+va: Word(64n), h: {XW.U64.lt_u(va, El.Data.va()) == True{} : Bool}) ->
  {U32.is_lt(St.Hi(va), 256) == True{} : Bool}:
  +hcmp = {(%XMm.w64.cmp.hi(va, El.Data.va()) : {Cmp.is_lt(_) == True{} : Bool}; h) :
    {Cmp.is_lt(W.seq(U32.cmp(St.Hi(va), 256), U32.cmp(St.Lo(va), 0))) == True{} : Bool}}
  %seq.lt_hi_of_ge0(U32.cmp(St.Hi(va), 256), U32.cmp(St.Lo(va), 0), H.ge.zero(St.Lo(va))) : {_ == True{} : Bool}
  hcmp

def cmp.pad7.lt128(+h7: Word(7n)) -> {Cmp.is_lt(Word.cmp(32n, Sd.Word.pad(7n, 25n, h7), H.bits(128))) == True{} : Bool}:
  +h128: {H.bits(128) == W.cat(7n, 25n, Word.zero(7n), WCon{True{}, Word.zero(24n)}) : Word(32n)} = {==}
  %Equal.sym(Word(32n), H.bits(128), W.cat(7n, 25n, Word.zero(7n), WCon{True{}, Word.zero(24n)}), h128) :
    {Cmp.is_lt(Word.cmp(32n, Sd.Word.pad(7n, 25n, h7), _)) == True{} : Bool}
  %Ct.cat.zero_pad(7n, 25n, h7) :
    {Cmp.is_lt(Word.cmp(32n, _, W.cat(7n, 25n, Word.zero(7n), WCon{True{}, Word.zero(24n)}))) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(7n, 25n, h7, Word.zero(25n)), W.cat(7n, 25n, Word.zero(7n), WCon{True{}, Word.zero(24n)})),
    W.seq(Word.cmp(25n, Word.zero(25n), WCon{True{}, Word.zero(24n)}), Word.cmp(7n, h7, Word.zero(7n))),
    W.cmp.cat(7n, 25n, h7, Word.zero(7n), Word.zero(25n), WCon{True{}, Word.zero(24n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def fits39.hi_lt128(+k: Nat, hk: {N.fits(39n, k) == True{} : Bool}) ->
  {U32.is_lt(St.Hi(XW.U64.from_nat(k)), 128) == True{} : Bool}:
  +w39 = N.from(39n, k)
  +lo32 = Sd.Word.low(32n, 7n, w39)
  +h7 = Sd.Word.high(32n, 7n, w39)
  +ek: {XW.U64.from_nat(k) == W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)) : Word(64n)} =
    Equal.trans(Word(64n), N.from(64n, k), Sd.Word.pad(39n, 25n, w39), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)),
      Equal.sym(Word(64n), Sd.Word.pad(39n, 25n, w39), N.from(64n, k), N.pad(k, 39n, 25n, hk)),
      El.pad39.split(w39))
  +ehi: {St.Hi(XW.U64.from_nat(k)) == U32{Sd.Word.pad(7n, 25n, h7)} : U32} =
    Equal.trans(U32, St.Hi(XW.U64.from_nat(k)), St.Hi(W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7))), U32{Sd.Word.pad(7n, 25n, h7)},
      Equal.cong(Word(64n), U32, z => St.Hi(z), XW.U64.from_nat(k), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), ek),
      H.hi.of(U32{Sd.Word.pad(7n, 25n, h7)}, U32{lo32}))
  %Equal.sym(U32, St.Hi(XW.U64.from_nat(k)), U32{Sd.Word.pad(7n, 25n, h7)}, ehi) : {U32.is_lt(_, 128) == True{} : Bool}
  cmp.pad7.lt128(h7)

def cmp.lt_to_le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c h:
    case LT{} _: {==}
    case EQ{} h0: K.ff({True{} == True{} : Bool}, h0)
    case GT{} h0: K.ff({False{} == True{} : Bool}, h0)

def u32.lt_to_le(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} h0: cmp.lt_to_le(Word.cmp(32n, wa, wb), h0)

def u32.le_to_word(a: U32, b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(32n, H.bits(a), H.bits(b))) == True{} : Bool}:
  match a b h:
    case U32{_} U32{_} h0: h0

def u32.lt_to_word(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp(32n, H.bits(a), H.bits(b))) == True{} : Bool}:
  match a b h:
    case U32{_} U32{_} h0: h0

def word.lt_one_23(h: Word(23n), hl: {Cmp.is_lt(Word.cmp(23n, h, WCon{True{}, Word.zero(22n)})) == True{} : Bool}) -> {h == Word.zero(23n) : Word(23n)}:
  match h hl:
    case WCon{+b0, +t} h0:
      Dc.lt1.zero.c(Word.cmp(22n, t, Word.zero(22n)), 21n, b0, t, {==},
        EN.cmp.ge.zero(22n, t),
        XMm.cmp.is_lt.eq(Word.cmp.fin(b0, True{}, Word.cmp(22n, t, Word.zero(22n))), h0))

def word.lt_512.high_zero(+w: Word(32n), h: {Cmp.is_lt(Word.cmp(32n, w, H.bits(512))) == True{} : Bool}) ->
  {Sd.Word.high(9n, 23n, w) == Word.zero(23n) : Word(23n)}:
  +h512: {H.bits(512) == W.cat(9n, 23n, Word.zero(9n), WCon{True{}, Word.zero(22n)}) : Word(32n)} = {==}
  +hc: {Cmp.is_lt(W.seq(Word.cmp(23n, Sd.Word.high(9n, 23n, w), WCon{True{}, Word.zero(22n)}), Word.cmp(9n, Sd.Word.low(9n, 23n, w), Word.zero(9n)))) == True{} : Bool} =
    (%W.cmp.cat(9n, 23n, Sd.Word.low(9n, 23n, w), Word.zero(9n), Sd.Word.high(9n, 23n, w), WCon{True{}, Word.zero(22n)}) : {Cmp.is_lt(_) == True{} : Bool};
     %Equal.sym(Word(32n), W.cat(9n, 23n, Sd.Word.low(9n, 23n, w), Sd.Word.high(9n, 23n, w)), w, W.cat.eta(9n, 23n, w)) :
       {Cmp.is_lt(Word.cmp(32n, _, W.cat(9n, 23n, Word.zero(9n), WCon{True{}, Word.zero(22n)}))) == True{} : Bool};
     %h512 : {Cmp.is_lt(Word.cmp(32n, w, _)) == True{} : Bool}; h)
  +hlo_ge: {Cmp.is_ge(Word.cmp(9n, Sd.Word.low(9n, 23n, w), Word.zero(9n))) == True{} : Bool} =
    EN.cmp.ge.zero(9n, Sd.Word.low(9n, 23n, w))
  +hhi_lt: {Cmp.is_lt(Word.cmp(23n, Sd.Word.high(9n, 23n, w), WCon{True{}, Word.zero(22n)})) == True{} : Bool} =
    (%seq.lt_hi_of_ge0(Word.cmp(23n, Sd.Word.high(9n, 23n, w), WCon{True{}, Word.zero(22n)}), Word.cmp(9n, Sd.Word.low(9n, 23n, w), Word.zero(9n)), hlo_ge) : {_ == True{} : Bool}; hc)
  word.lt_one_23(Sd.Word.high(9n, 23n, w), hhi_lt)

def u32.lt_512.not_full(+u: U32, h: {U32.is_lt(u, 512) == True{} : Bool}) -> {N.full(32n, H.bits(u)) == False{} : Bool}:
  XMm.word.lt_ones.not_full(32n, H.bits(u), XMm.cmp.trans.le_lt(32n, H.bits(u), H.bits(512), W.ones(32n), u32.le_to_word(u, 512, u32.lt_to_le(u, 512, h)), {==}))

def u64.not_full_of_hi_lt512(+a: Word(64n), h: {U32.is_lt(St.Hi(a), 512) == True{} : Bool}) -> {N.full(64n, a) == False{} : Bool}:
  %W.cat.eta(32n, 32n, a) : {N.full(64n, _) == False{} : Bool}
  El.not_full.cat(32n, 32n, Sd.Word.low(32n, 32n, a), Sd.Word.high(32n, 32n, a), u32.lt_512.not_full(St.Hi(a), h))

def u64.lt_inc_of_hi_lt512(+a: Word(64n), h: {U32.is_lt(St.Hi(a), 512) == True{} : Bool}) ->
  {XW.U64.lt_u(a, Word.add(64n, a, XW.U64.one())) == True{} : Bool}:
  %Equal.sym(Word(64n), Word.add(64n, a, XW.U64.one()), Word.inc(64n, a), St.add.one.is_inc(a)) : {XW.U64.lt_u(a, _) == True{} : Bool}
  Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(64n, a, Word.inc(64n, a)), LT{}, XMm.word.lt.inc(64n, a, u64.not_full_of_hi_lt512(a, h)))

def out23.zero(c: Bool) -> {W.out(23n, Word.zero(23n), Word.zero(23n), False{}, c) == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}: {==}

def u32.out_lt512_lt128(+a: U32, +b: U32, +c: Bool, ha: {U32.is_lt(a, 512) == True{} : Bool}, hb: {U32.is_lt(b, 128) == True{} : Bool}) ->
  {W.out(32n, H.bits(a), H.bits(b), False{}, c) == False{} : Bool}:
  +ea = word.lt_512.high_zero(H.bits(a), u32.lt_to_word(a, 512, ha))
  +eb = word.lt_512.high_zero(H.bits(b), u32.lt_to_word(b, 512, Op.u32.lt_le_lt(b, 128, 512, hb, {==})))
  %W.cat.eta(9n, 23n, H.bits(a)) : {W.out(32n, _, H.bits(b), False{}, c) == False{} : Bool}
  %W.cat.eta(9n, 23n, H.bits(b)) : {W.out(32n, W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(a)), Sd.Word.high(9n, 23n, H.bits(a))), _, False{}, c) == False{} : Bool}
  %Equal.sym(Word(23n), Sd.Word.high(9n, 23n, H.bits(a)), Word.zero(23n), ea) :
    {W.out(32n, W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(a)), _), W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(b)), Sd.Word.high(9n, 23n, H.bits(b))), False{}, c) == False{} : Bool}
  %Equal.sym(Word(23n), Sd.Word.high(9n, 23n, H.bits(b)), Word.zero(23n), eb) :
    {W.out(32n, W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(a)), Word.zero(23n)), W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(b)), _), False{}, c) == False{} : Bool}
  Equal.trans(Bool,
    W.out(32n, W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(a)), Word.zero(23n)), W.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(b)), Word.zero(23n)), False{}, c),
    W.out(23n, Word.zero(23n), Word.zero(23n), False{}, W.out(9n, Sd.Word.low(9n, 23n, H.bits(a)), Sd.Word.low(9n, 23n, H.bits(b)), False{}, c)),
    False{},
    El.out.cat(9n, 23n, Sd.Word.low(9n, 23n, H.bits(a)), Sd.Word.low(9n, 23n, H.bits(b)), Word.zero(23n), Word.zero(23n), False{}, c),
    out23.zero(W.out(9n, Sd.Word.low(9n, 23n, H.bits(a)), Sd.Word.low(9n, 23n, H.bits(b)), False{}, c)))

def u64.out_lt512_fits39(+va: Word(64n), +k: Nat, hva: {U32.is_lt(St.Hi(va), 512) == True{} : Bool}, hk: {N.fits(39n, k) == True{} : Bool}) ->
  {W.out(64n, va, XW.U64.from_nat(k), False{}, False{}) == False{} : Bool}:
  +b = XW.U64.from_nat(k)
  %W.cat.eta(32n, 32n, va) : {W.out(64n, _, b, False{}, False{}) == False{} : Bool}
  %W.cat.eta(32n, 32n, b) : {W.out(64n, W.cat(32n, 32n, Sd.Word.low(32n, 32n, va), Sd.Word.high(32n, 32n, va)), _, False{}, False{}) == False{} : Bool}
  Equal.trans(Bool,
    W.out(64n, W.cat(32n, 32n, Sd.Word.low(32n, 32n, va), Sd.Word.high(32n, 32n, va)), W.cat(32n, 32n, Sd.Word.low(32n, 32n, b), Sd.Word.high(32n, 32n, b)), False{}, False{}),
    W.out(32n, Sd.Word.high(32n, 32n, va), Sd.Word.high(32n, 32n, b), False{}, W.out(32n, Sd.Word.low(32n, 32n, va), Sd.Word.low(32n, 32n, b), False{}, False{})),
    False{},
    El.out.cat(32n, 32n, Sd.Word.low(32n, 32n, va), Sd.Word.low(32n, 32n, b), Sd.Word.high(32n, 32n, va), Sd.Word.high(32n, 32n, b), False{}, False{}),
    u32.out_lt512_lt128(St.Hi(va), St.Hi(b), W.out(32n, Sd.Word.low(32n, 32n, va), Sd.Word.low(32n, 32n, b), False{}, False{}), hva, fits39.hi_lt128(k, hk)))

def u64.add_one_add(+va: Word(64n), +p: Nat) ->
  {Word.add(64n, Word.add(64n, va, XW.U64.one()), XW.U64.from_nat(p)) == Word.add(64n, va, XW.U64.from_nat(1n+p)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, va, XW.U64.one()), XW.U64.from_nat(p)),
    Xm.add.nat(p, Word.add(64n, va, XW.U64.one())),
    Word.add(64n, va, XW.U64.from_nat(1n+p)),
    Equal.sym(Word(64n), Xm.add.nat(p, Word.add(64n, va, XW.U64.one())), Word.add(64n, Word.add(64n, va, XW.U64.one()), XW.U64.from_nat(p)),
      St.add.nat.eq(p, Word.add(64n, va, XW.U64.one()))),
    St.add.nat.eq(1n+p, va))

def hi_inc_lt512_of_le256.c(c: Bool, u: U32, h: {U32.is_le(u, 256) == True{} : Bool}) ->
  {U32.is_lt(H.plus(u, 0, c), 512) == True{} : Bool}:
  match c u h:
    case False{} U32{+w} h0:
      %Equal.sym(U32, H.plus(U32{w}, 0, False{}), U32{w}, Equal.trans(U32, H.plus(U32{w}, 0, False{}), U32.add(U32{w}, 0), U32{w}, H.plus.f(U32{w}, 0), H.u32.add.zero(U32{w}))) :
        {U32.is_lt(_, 512) == True{} : Bool}
      XMm.cmp.trans.le_lt(32n, w, H.bits(256), H.bits(512), h0, {==})
    case True{} U32{+w} h0:
      %Equal.sym(U32, H.plus(U32{w}, 0, True{}), U32.inc(U32{w}), XMm.plus.zero.t(U32{w})) : {U32.is_lt(_, 512) == True{} : Bool}
      XMm.u32.lt.inc_lt(U32{w}, 511, XMm.cmp.trans.le_lt(32n, w, H.bits(256), H.bits(511), h0, {==}), {==})

def hi_inc_lt512_of_le256(+va: Word(64n), h: {U32.is_le(St.Hi(va), 256) == True{} : Bool}) ->
  {U32.is_lt(St.Hi(Word.add(64n, va, XW.U64.one())), 512) == True{} : Bool}:
  +e1 = XMm.stack.end_eq(va, 1)
  +ehi: {St.Hi(Word.add(64n, va, XW.U64.one())) == H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)) : U32} =
    Equal.trans(U32, St.Hi(Word.add(64n, va, XW.U64.one())),
      St.Hi(H.W64(H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)), U32.add(St.Lo(va), 1))),
      H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.add(64n, va, XW.U64.one()), H.W64(H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)), U32.add(St.Lo(va), 1)), e1),
      H.hi.of(H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)), U32.add(St.Lo(va), 1)))
  %Equal.sym(U32, St.Hi(Word.add(64n, va, XW.U64.one())), H.plus(St.Hi(va), 0, H.carry(St.Lo(va), 1)), ehi) : {U32.is_lt(_, 512) == True{} : Bool}
  hi_inc_lt512_of_le256.c(H.carry(St.Lo(va), 1), St.Hi(va), h)

def hi_le256_of_le_data(+va: Word(64n), h: {XW.U64.le_u(va, El.Data.va()) == True{} : Bool}) ->
  {U32.is_le(St.Hi(va), 256) == True{} : Bool}:
  +hcmp = {(%XMm.w64.cmp.hi(va, El.Data.va()) : {Cmp.is_le(_) == True{} : Bool}; h) :
    {Cmp.is_le(W.seq(U32.cmp(St.Hi(va), 256), U32.cmp(St.Lo(va), 0))) == True{} : Bool}}
  Iv.seq.le.hi(U32.cmp(St.Hi(va), 256), U32.cmp(St.Lo(va), 0), hcmp)

def hi_lt512_of_le_data(+va: Word(64n), h: {XW.U64.le_u(va, El.Data.va()) == True{} : Bool}) ->
  {U32.is_lt(St.Hi(va), 512) == True{} : Bool}:
  XMm.cmp.trans.le_lt(32n, H.bits(St.Hi(va)), H.bits(256), H.bits(512), u32.le_to_word(St.Hi(va), 256, hi_le256_of_le_data(va, h)), {==})

def write_list.get_lt(xs: Bs(), +m: XM.Bytes, +va: Word(64n), +c: Word(64n), +end_f: Word(64n),
  +hlt: {XW.U64.lt_u(c, va) == True{} : Bool},
  +hva_data: {XW.U64.le_u(va, El.Data.va()) == True{} : Bool},
  +hle_end: {XW.U64.le_u(Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs))), end_f) == True{} : Bool},
  +he_data: {XW.U64.le_u(end_f, El.Data.va()) == True{} : Bool},
  +hfit: {N.fits(39n, List.length(&2, Word(8n), xs)) == True{} : Bool}) ->
  {XM.Bytes.get(XM.Bytes.write_list(xs, m, va), c) == XM.Bytes.get(m, c) : Word(8n)}:
  match xs:
    case Nil{}: {==}
    case Con{+b, +rest}:
      +p = List.length(&2, Word(8n), rest)
      +va1 = Word.add(64n, va, XW.U64.one())
      +hfit_p = N.fits.le(39n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), hfit)
      +hhi = hi_lt512_of_le_data(va, hva_data)
      +hhi1 = hi_inc_lt512_of_le256(va, hi_le256_of_le_data(va, hva_data))
      +hva_lt1 = u64.lt_inc_of_hi_lt512(va, hhi)
      +hc_lt1: {XW.U64.lt_u(c, va1) == True{} : Bool} =
        Iv.cmp.trans.lt_le(64n, c, va, va1, hlt, Op.u64.lt.to_le(va, va1, hva_lt1))
      +hle_end1: {XW.U64.le_u(Word.add(64n, va1, XW.U64.from_nat(p)), end_f) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, va1, XW.U64.from_nat(p)), Word.add(64n, va, XW.U64.from_nat(1n+p)), u64.add_one_add(va, p)) :
          {XW.U64.le_u(_, end_f) == True{} : Bool}; hle_end)
      +hva1_data: {XW.U64.le_u(va1, El.Data.va()) == True{} : Bool} =
        El.u64.le.trans(va1, end_f, El.Data.va(),
          El.u64.le.trans(va1, Word.add(64n, va1, XW.U64.from_nat(p)), end_f,
            El.u64.le.of_ge(va1, Word.add(64n, va1, XW.U64.from_nat(p)),
              El.adc.ge(64n, va1, XW.U64.from_nat(p), u64.out_lt512_fits39(va1, p, hhi1, hfit_p))),
            hle_end1), he_data)
      e_ne: {va != c : Word(64n)} =
        e => K.ff(Empty,
          (%W.cmp.same(64n, va) : {Cmp.is_lt(_) == True{} : Bool};
           %Equal.sym(Word(64n), va, c, e) : {XW.U64.lt_u(_, va) == True{} : Bool}; hlt))
      Equal.trans(Word(8n),
        XM.Bytes.get(XM.Bytes.write_list(rest, XM.Bytes.set(m, va, b), va1), c),
        XM.Bytes.get(XM.Bytes.set(m, va, b), c),
        XM.Bytes.get(m, c),
        write_list.get_lt(rest, XM.Bytes.set(m, va, b), va1, c, end_f, hc_lt1, hva1_data, hle_end1, he_data, hfit_p),
        Xm.bytes.get.set.ne(m, va, c, b, e_ne))

def code_vma.covers_one(+lo: U32, +hi: U32, +va: Word(64n),
  +hge_c: {XW.U64.ge_u(va, El.Code.va()) == True{} : Bool},
  +hge_a: {XW.U64.ge_u(Word.add(64n, va, XW.U64.one()), va) == True{} : Bool},
  +hle_r: {XW.U64.le_u(Word.add(64n, va, XW.U64.one()), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool}) ->
  {XM.Vma.covers(El.Code.vma(lo, hi), va, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}:
  +end0 = XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))
  +va1 = Word.add(64n, va, XW.U64.one())
  +e_sub = El.add.sub.cancel(64n, El.Code.va(), end0)
  %Equal.sym(Bool, XW.U64.ge_u(va1, va), True{}, hge_a) :
    {Bool.and(_, Bool.and(XW.U64.ge_u(va, El.Code.va()), XW.U64.le_u(va1, Word.add(64n, El.Code.va(), Word.sub(64n, end0, El.Code.va()))))) == True{} : Bool}
  %Equal.sym(Bool, XW.U64.ge_u(va, El.Code.va()), True{}, hge_c) :
    {Bool.and(_, XW.U64.le_u(va1, Word.add(64n, El.Code.va(), Word.sub(64n, end0, El.Code.va())))) == True{} : Bool}
  %Equal.sym(Word(64n), Word.add(64n, El.Code.va(), Word.sub(64n, end0, El.Code.va())), end0, e_sub) :
    {XW.U64.le_u(va1, _) == True{} : Bool}
  hle_r

def code_span.of_write_list(xs: Bs(), +m: XM.Bytes, +bss: U32, +lo: U32, +hi: U32, +va: Word(64n),
  +hge_c: {XW.U64.ge_u(va, El.Code.va()) == True{} : Bool},
  +hva_data: {XW.U64.le_u(va, El.Data.va()) == True{} : Bool},
  +hle_end: {XW.U64.le_u(Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs))), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool},
  +he_data: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool},
  +hfit: {N.fits(39n, List.length(&2, Word(8n), xs)) == True{} : Bool}) ->
  Mc.CodeSpan(xs, bss, lo, hi, XM.Bytes.write_list(xs, m, va), va):
  match xs:
    case Nil{}: Unit{}
    case Con{+b, +rest}:
      +p = List.length(&2, Word(8n), rest)
      +end0 = XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))
      +va1 = Word.add(64n, va, XW.U64.one())
      +hfit_p = N.fits.le(39n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), hfit)
      +hhi = hi_lt512_of_le_data(va, hva_data)
      +hhi1 = hi_inc_lt512_of_le256(va, hi_le256_of_le_data(va, hva_data))
      +hva_lt1 = u64.lt_inc_of_hi_lt512(va, hhi)
      +hle_end1: {XW.U64.le_u(Word.add(64n, va1, XW.U64.from_nat(p)), end0) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, va1, XW.U64.from_nat(p)), Word.add(64n, va, XW.U64.from_nat(1n+p)), u64.add_one_add(va, p)) :
          {XW.U64.le_u(_, end0) == True{} : Bool}; hle_end)
      +hva1_le_end: {XW.U64.le_u(va1, end0) == True{} : Bool} =
        El.u64.le.trans(va1, Word.add(64n, va1, XW.U64.from_nat(p)), end0,
          El.u64.le.of_ge(va1, Word.add(64n, va1, XW.U64.from_nat(p)),
            El.adc.ge(64n, va1, XW.U64.from_nat(p), u64.out_lt512_fits39(va1, p, hhi1, hfit_p))),
          hle_end1)
      +hva1_data: {XW.U64.le_u(va1, El.Data.va()) == True{} : Bool} =
        El.u64.le.trans(va1, end0, El.Data.va(), hva1_le_end, he_data)
      +hva_lt_data: {XW.U64.lt_u(va, El.Data.va()) == True{} : Bool} =
        Iv.cmp.trans.lt_le(64n, va, va1, El.Data.va(), hva_lt1, hva1_data)
      +hva_hi256: {U32.is_lt(St.Hi(va), 256) == True{} : Bool} = u32.lt_256.of_lt_data(va, hva_lt_data)
      +hcan: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), va, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool} =
        Equal.trans(Bool,
          XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), va, XW.U64.one(), False{}, False{}, True{}),
          XM.Vma.covers(El.Code.vma(lo, hi), va, XW.U64.one(), False{}, False{}, True{}),
          True{},
          XMm.vmas.can.exec(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi, va),
          code_vma.covers_one(lo, hi, va, hge_c, XMm.u64.ge.of_le(va1, va, Op.u64.lt.to_le(va, va1, hva_lt1)), hva1_le_end))
      +hget: {XM.Bytes.get(XM.Bytes.write_list(rest, XM.Bytes.set(m, va, b), va1), va) == b : Word(8n)} =
        Equal.trans(Word(8n),
          XM.Bytes.get(XM.Bytes.write_list(rest, XM.Bytes.set(m, va, b), va1), va),
          XM.Bytes.get(XM.Bytes.set(m, va, b), va),
          b,
          write_list.get_lt(rest, XM.Bytes.set(m, va, b), va1, va, end0, hva_lt1, hva1_data, hle_end1, he_data, hfit_p),
          Xm.bytes.get.set.eq(m, va, b))
      +hge_c1: {XW.U64.ge_u(va1, El.Code.va()) == True{} : Bool} =
        XMm.u64.ge.of_le(va1, El.Code.va(), El.u64.le.trans(El.Code.va(), va, va1, El.u64.le.of_ge(El.Code.va(), va, hge_c), Op.u64.lt.to_le(va, va1, hva_lt1)))
      (hcan, (hget, (hva_hi256, code_span.of_write_list(rest, XM.Bytes.set(m, va, b), bss, lo, hi, va1, hge_c1, hva1_data, hle_end1, he_data, hfit_p))))

# Stack write of argc at XEl.Stack.rsp() (Hi == 32767 >= 256) preserves CodeSpan
def code_span.code_same(xs: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +m1: XM.Bytes, +va: Word(64n),
  +cs: St.CodeSame(m1, m0), hc: Mc.CodeSpan(xs, bss, lo, hi, m0, va)) ->
  Mc.CodeSpan(xs, bss, lo, hi, m1, va):
  match xs:
    case Nil{}: Unit{}
    case Con{+b, +rest}:
      (hcan, (hget, (+hhi, hr))) = hc
      (hcan, (Equal.trans(Word(8n), XM.Bytes.get(m1, va), XM.Bytes.get(m0, va), b, St.code_same.get(m1, m0, va, cs, hhi), hget),
        (hhi, code_span.code_same(rest, bss, lo, hi, m0, m1, Word.add(64n, va, XW.U64.one()), cs, hr))))

def round4k.ge_code_full(+full: Nat, +hf: {N.fits(39n, full) == True{} : Bool}) ->
  {XW.U64.le_u(Word.add(64n, El.Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full))),
     XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(Md.Nat.hi32(full), U32.from_nat(full))))) == True{} : Bool}:
  +ms = H.W64(Md.Nat.hi32(full), U32.from_nat(full))
  +w39 = N.from(39n, full)
  +lo32 = Sd.Word.low(32n, 7n, w39)
  +h7 = Sd.Word.high(32n, 7n, w39)
  +e_ms_cat: {ms == W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)) : Word(64n)} =
    Equal.trans(Word(64n), ms, N.from(64n, full), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)),
      EN.hi32.cat(full),
      Equal.trans(Word(64n), N.from(64n, full), Sd.Word.pad(39n, 25n, w39), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)),
        Equal.sym(Word(64n), Sd.Word.pad(39n, 25n, w39), N.from(64n, full), N.pad(full, 39n, 25n, hf)),
        El.pad39.split(w39)))
  +c32 = W.out(32n, H.bits(4194304), lo32, False{}, False{})
  +slo = Word.adc(32n, H.bits(4194304), lo32, False{}, False{})
  +e_shi = K.p2.snd({W.out(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == False{} : Bool},
    {Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32) == Sd.Word.pad(8n, 24n, Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c32)) : Word(32n)},
    El.hi7.add.out(h7, c32))
  +h8 = Word.adc(8n, Word.zero(8n), Sd.Word.pad(7n, 1n, h7), False{}, c32)
  +e_sum: {Word.add(64n, El.Code.va(), ms) == W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, El.Code.va(), ms),
      Word.adc(64n, El.Code.va(), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), False{}, False{}),
      W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, El.Code.va(), z), ms, W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), e_ms_cat),
      Equal.trans(Word(64n), Word.adc(64n, El.Code.va(), W.cat(32n, 32n, lo32, Sd.Word.pad(7n, 25n, h7)), False{}, False{}),
        W.cat(32n, 32n, slo, Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32)),
        W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)),
        W.adc.cat(32n, 32n, H.bits(4194304), lo32, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, False{}),
        Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, slo, z),
          Word.adc(32n, Word.zero(32n), Sd.Word.pad(7n, 25n, h7), False{}, c32), Sd.Word.pad(8n, 24n, h8), e_shi)))
  +h_nf: {N.full(52n, Sd.Word.high(12n, 52n, Word.add(64n, El.Code.va(), ms))) == False{} : Bool} =
    (%Equal.sym(Word(64n), Word.add(64n, El.Code.va(), ms), W.cat(32n, 32n, slo, Sd.Word.pad(8n, 24n, h8)), e_sum) :
      {N.full(52n, Sd.Word.high(12n, 52n, _)) == False{} : Bool};
     %W.cat.eta(12n, 20n, slo) : {N.full(52n, Sd.Word.high(12n, 52n, W.cat(32n, 32n, _, Sd.Word.pad(8n, 24n, h8)))) == False{} : Bool};
     %Equal.sym(Word(64n), W.cat(32n, 32n, W.cat(12n, 20n, Sd.Word.low(12n, 20n, slo), Sd.Word.high(12n, 20n, slo)), Sd.Word.pad(8n, 24n, h8)),
       W.cat(12n, 52n, Sd.Word.low(12n, 20n, slo), W.cat(20n, 32n, Sd.Word.high(12n, 20n, slo), Sd.Word.pad(8n, 24n, h8))),
       El.cat.assoc12(Sd.Word.low(12n, 20n, slo), Sd.Word.high(12n, 20n, slo), Sd.Word.pad(8n, 24n, h8))) :
       {N.full(52n, Sd.Word.high(12n, 52n, _)) == False{} : Bool};
     %Equal.sym(Word(52n), Sd.Word.high(12n, 52n, W.cat(12n, 52n, Sd.Word.low(12n, 20n, slo), W.cat(20n, 32n, Sd.Word.high(12n, 20n, slo), Sd.Word.pad(8n, 24n, h8)))),
       W.cat(20n, 32n, Sd.Word.high(12n, 20n, slo), Sd.Word.pad(8n, 24n, h8)),
       W.high.cat(12n, 52n, Sd.Word.low(12n, 20n, slo), W.cat(20n, 32n, Sd.Word.high(12n, 20n, slo), Sd.Word.pad(8n, 24n, h8)))) :
       {N.full(52n, _) == False{} : Bool};
     El.hi8.not_full(h8, Sd.Word.high(12n, 20n, slo)))
  El.round4k.ge(Word.add(64n, El.Code.va(), ms), h_nf)

# All logical stub spans + slots span extracted once from El.Loaded.bytes
def StubSpans(+nu: U32, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +ss: List<&2, Sl.Slot>, +n: Nu.Nums) -> Data:
  K.P2(Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m0, H.W64(0, 4194480)),
  K.P2(Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m0, H.W64(0, 4194498)),
  K.P2(Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m0, H.W64(0, 4194504)),
  K.P2(Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m0, H.W64(0, 4194633)),
  K.P2(Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m0, H.W64(0, 4194674)),
  K.P2(Mc.CodeSpan(Stub.branch(), bss, lo, hi, m0, H.W64(0, 4194774)),
  K.P2(Mc.CodeSpan(Stub.batch(), bss, lo, hi, m0, H.W64(0, 4194785)),
  K.P2(Mc.CodeSpan(Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061)),
  K.P2(Mc.CodeSpan(Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  K.P2(Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(False{}), bss, lo, hi, m0, St.Grow.va()),
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(True{}), bss, lo, hi, m0, St.FlatGrow.va()),
       Mc.CodeSpan(Lb.Slots.bytes(ss, n, Nil{}), bss, lo, hi, m0, St.Slots.va())))))))))))))

def cs.l(+xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  +h: Mc.CodeSpan(K.app(Word(8n), xs, ys), bss, lo, hi, m0, va)) -> Mc.CodeSpan(xs, bss, lo, hi, m0, va):
  K.p2.fst(Mc.CodeSpan(xs, bss, lo, hi, m0, va), Mc.CodeSpan(ys, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs)))),
    Mc.code_span.split_k(xs, ys, bss, lo, hi, m0, va, h))

def cs.r(+xs: Bs(), +ys: Bs(), +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n), +va2: Word(64n),
  e: {Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs))) == va2 : Word(64n)},
  +h: Mc.CodeSpan(K.app(Word(8n), xs, ys), bss, lo, hi, m0, va)) -> Mc.CodeSpan(ys, bss, lo, hi, m0, va2):
  %e : Mc.CodeSpan(ys, bss, lo, hi, m0, _)
  K.p2.snd(Mc.CodeSpan(xs, bss, lo, hi, m0, va), Mc.CodeSpan(ys, bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs)))),
    Mc.code_span.split_k(xs, ys, bss, lo, hi, m0, va, h))

# Split Stub.post(tail) keeping tail abstract so Bend never unfolds CodeSpan over 745 zero bytes of Elf.pad
def stub_post.spans(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +tail: Bs(),
  +hc_post: Mc.CodeSpan(Md.Stub.post(tail), bss, lo, hi, m0, H.W64(0, 4194504))) ->
  K.P2(Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m0, H.W64(0, 4194504)),
  K.P2(Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m0, H.W64(0, 4194633)),
  K.P2(Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m0, H.W64(0, 4194674)),
  K.P2(Mc.CodeSpan(Stub.branch(), bss, lo, hi, m0, H.W64(0, 4194774)),
  K.P2(Mc.CodeSpan(Stub.batch(), bss, lo, hi, m0, H.W64(0, 4194785)),
  K.P2(Mc.CodeSpan(Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061)),
  K.P2(Mc.CodeSpan(Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  K.P2(Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(False{}), bss, lo, hi, m0, St.Grow.va()),
       Mc.CodeSpan(Ct.Grow.bytes(True{}), bss, lo, hi, m0, St.FlatGrow.va())))))))))):
  +t9 = K.app(Word(8n), Ct.Grow.bytes(True{}), tail)
  +t8 = K.app(Word(8n), Ct.Grow.bytes(False{}), t9)
  +t7 = K.app(Word(8n), Stub.write_all(), t8)
  +t6 = K.app(Word(8n), Stub.exit(), t7)
  +t5 = K.app(Word(8n), Stub.session(), t6)
  +t4 = K.app(Word(8n), Stub.batch(), t5)
  +t3 = K.app(Word(8n), Stub.branch(), t4)
  +t2 = K.app(Word(8n), Stub.mmaps(), t3)
  +t1 = K.app(Word(8n), Stub.fn_loop(), t2)
  +hc1: Mc.CodeSpan(K.app(Word(8n), Stub.prologue(), t1), bss, lo, hi, m0, H.W64(0, 4194504)) =
    (%stub_post.eq(tail) : Mc.CodeSpan(_, bss, lo, hi, m0, H.W64(0, 4194504)); hc_post)
  +hc_pro = cs.l(Stub.prologue(), t1, bss, lo, hi, m0, H.W64(0, 4194504), hc1)
  +hc_2 = cs.r(Stub.prologue(), t1, bss, lo, hi, m0, H.W64(0, 4194504), H.W64(0, 4194633), {==}, hc1)
  +hc_fnl = cs.l(Stub.fn_loop(), t2, bss, lo, hi, m0, H.W64(0, 4194633), hc_2)
  +hc_3 = cs.r(Stub.fn_loop(), t2, bss, lo, hi, m0, H.W64(0, 4194633), H.W64(0, 4194674), {==}, hc_2)
  +hc_mm = cs.l(Stub.mmaps(), t3, bss, lo, hi, m0, H.W64(0, 4194674), hc_3)
  +hc_4 = cs.r(Stub.mmaps(), t3, bss, lo, hi, m0, H.W64(0, 4194674), H.W64(0, 4194774), {==}, hc_3)
  +hc_br = cs.l(Stub.branch(), t4, bss, lo, hi, m0, H.W64(0, 4194774), hc_4)
  +hc_5 = cs.r(Stub.branch(), t4, bss, lo, hi, m0, H.W64(0, 4194774), H.W64(0, 4194785), {==}, hc_4)
  +hc_bat = cs.l(Stub.batch(), t5, bss, lo, hi, m0, H.W64(0, 4194785), hc_5)
  +hc_6 = cs.r(Stub.batch(), t5, bss, lo, hi, m0, H.W64(0, 4194785), H.W64(0, 4195061), {==}, hc_5)
  +hc_ses = cs.l(Stub.session(), t6, bss, lo, hi, m0, H.W64(0, 4195061), hc_6)
  +hc_7 = cs.r(Stub.session(), t6, bss, lo, hi, m0, H.W64(0, 4195061), H.W64(0, 4195326), {==}, hc_6)
  +hc_ex = cs.l(Stub.exit(), t7, bss, lo, hi, m0, H.W64(0, 4195326), hc_7)
  +hc_8 = cs.r(Stub.exit(), t7, bss, lo, hi, m0, H.W64(0, 4195326), H.W64(0, 4195352), {==}, hc_7)
  +hc_wa = cs.l(Stub.write_all(), t8, bss, lo, hi, m0, H.W64(0, 4195352), hc_8)
  +hc_9 = cs.r(Stub.write_all(), t8, bss, lo, hi, m0, H.W64(0, 4195352), St.Grow.va(), {==}, hc_8)
  +hc_g0 = cs.l(Ct.Grow.bytes(False{}), t9, bss, lo, hi, m0, St.Grow.va(), hc_9)
  +hc_10 = cs.r(Ct.Grow.bytes(False{}), t9, bss, lo, hi, m0, St.Grow.va(), St.FlatGrow.va(), {==}, hc_9)
  +hc_g1 = cs.l(Ct.Grow.bytes(True{}), tail, bss, lo, hi, m0, St.FlatGrow.va(), hc_10)
  (hc_pro, (hc_fnl, (hc_mm, (hc_br, (hc_bat, (hc_ses, (hc_ex, (hc_wa, (hc_g0, hc_g1)))))))))

def stub_pfx.spans(+nu: U32, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +tail: Bs(),
  +hc_pfx: Mc.CodeSpan(Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(tail)))))), bss, lo, hi, m0, El.Code.va())) ->
  K.P2(Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m0, H.W64(0, 4194480)),
  K.P2(Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m0, H.W64(0, 4194498)),
  K.P2(Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m0, H.W64(0, 4194504)),
  K.P2(Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m0, H.W64(0, 4194633)),
  K.P2(Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m0, H.W64(0, 4194674)),
  K.P2(Mc.CodeSpan(Stub.branch(), bss, lo, hi, m0, H.W64(0, 4194774)),
  K.P2(Mc.CodeSpan(Stub.batch(), bss, lo, hi, m0, H.W64(0, 4194785)),
  K.P2(Mc.CodeSpan(Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061)),
  K.P2(Mc.CodeSpan(Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  K.P2(Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  K.P2(Mc.CodeSpan(Ct.Grow.bytes(False{}), bss, lo, hi, m0, St.Grow.va()),
       Mc.CodeSpan(Ct.Grow.bytes(True{}), bss, lo, hi, m0, St.FlatGrow.va())))))))))))):
  +hdr = Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Nil{})))
  +after_hdr = Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(tail)))
  +hc_pfx1: Mc.CodeSpan(K.app(Word(8n), hdr, after_hdr), bss, lo, hi, m0, El.Code.va()) =
    (%elf_hdr.app(lo, hi, bss, after_hdr) : Mc.CodeSpan(_, bss, lo, hi, m0, El.Code.va()); hc_pfx)
  +hc_stub = cs.r(hdr, after_hdr, bss, lo, hi, m0, El.Code.va(), H.W64(0, 4194480), {==}, hc_pfx1)
  +after_pre = Md.Stub.post(tail)
  +t_mov = K.app(Word(8n), Stub.mov_r10(nu), after_pre)
  +hc_stub1: Mc.CodeSpan(K.app(Word(8n), Stub.pre18(), t_mov), bss, lo, hi, m0, H.W64(0, 4194480)) =
    (%stub_pre.eq(nu, after_pre) : Mc.CodeSpan(_, bss, lo, hi, m0, H.W64(0, 4194480)); hc_stub)
  +hc_pre18 = cs.l(Stub.pre18(), t_mov, bss, lo, hi, m0, H.W64(0, 4194480), hc_stub1)
  +hc_r1 = cs.r(Stub.pre18(), t_mov, bss, lo, hi, m0, H.W64(0, 4194480), H.W64(0, 4194498), {==}, hc_stub1)
  +hc_mov = cs.l(Stub.mov_r10(nu), after_pre, bss, lo, hi, m0, H.W64(0, 4194498), hc_r1)
  +hc_post = cs.r(Stub.mov_r10(nu), after_pre, bss, lo, hi, m0, H.W64(0, 4194498), H.W64(0, 4194504), {==}, hc_r1)
  (hc_pre18, (hc_mov, stub_post.spans(bss, lo, hi, m0, tail, hc_post)))

def stub_spans.pack(+nu: U32, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +ss: List<&2, Sl.Slot>, +n: Nu.Nums,
  h1: K.P2(Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m0, H.W64(0, 4194480)),
      K.P2(Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m0, H.W64(0, 4194498)),
      K.P2(Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m0, H.W64(0, 4194504)),
      K.P2(Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m0, H.W64(0, 4194633)),
      K.P2(Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m0, H.W64(0, 4194674)),
      K.P2(Mc.CodeSpan(Stub.branch(), bss, lo, hi, m0, H.W64(0, 4194774)),
      K.P2(Mc.CodeSpan(Stub.batch(), bss, lo, hi, m0, H.W64(0, 4194785)),
      K.P2(Mc.CodeSpan(Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061)),
      K.P2(Mc.CodeSpan(Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
      K.P2(Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
      K.P2(Mc.CodeSpan(Ct.Grow.bytes(False{}), bss, lo, hi, m0, St.Grow.va()),
           Mc.CodeSpan(Ct.Grow.bytes(True{}), bss, lo, hi, m0, St.FlatGrow.va())))))))))))),
  hc_slots: Mc.CodeSpan(Lb.Slots.bytes(ss, n, Nil{}), bss, lo, hi, m0, St.Slots.va())) ->
  StubSpans(nu, bss, lo, hi, m0, ss, n):
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, a11))))))))))) = h1
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, hc_slots))))))))))))

# Keep pfx abstract while building and splitting CodeSpan(K.app(pfx, sb))
def of_loaded.split(-R: Type, +file: Bs(), +pfx: Bs(), +sb: Bs(), +bss: U32, +argc: Word(64n),
  +epfx_len: {List.length(&2, Word(8n), pfx) == 2048n : Nat},
  +etake: {XEl.File.take(file, 0n, Nat.add(List.length(&2, Word(8n), sb), 2048n)) == K.app(Word(8n), pfx, sb) : Bs()},
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), sb))) == True{} : Bool},
  k: Mc.CodeSpan(pfx, bss, U32.from_nat(Nat.add(List.length(&2, Word(8n), sb), 2048n)),
       Md.Nat.hi32(Nat.add(List.length(&2, Word(8n), sb), 2048n)),
       El.Loaded.bytes(file, Nat.add(List.length(&2, Word(8n), sb), 2048n), argc), El.Code.va()) ->
     Mc.CodeSpan(sb, bss, U32.from_nat(Nat.add(List.length(&2, Word(8n), sb), 2048n)),
       Md.Nat.hi32(Nat.add(List.length(&2, Word(8n), sb), 2048n)),
       El.Loaded.bytes(file, Nat.add(List.length(&2, Word(8n), sb), 2048n), argc), St.Slots.va()) -> R) -> R:
  +size = List.length(&2, Word(8n), sb)
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +img = K.app(Word(8n), pfx, sb)
  +elen: {List.length(&2, Word(8n), img) == full : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), img), Nat.add(List.length(&2, Word(8n), pfx), size), full,
      k_app.len(Word(8n), pfx, sb),
      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), pfx), size), Nat.add(2048n, size), full,
        Equal.cong(Nat, Nat, z => Nat.add(z, size), List.length(&2, Word(8n), pfx), 2048n, epfx_len),
        K.add.comm(2048n, size)))
  +hf39_c: {N.fits(39n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {N.fits(39n, _) == True{} : Bool}; hf39)
  +h2k: {Nat.is_le(2048n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {Nat.is_le(2048n, _) == True{} : Bool}; K.le.add(2048n, size))
  +bnds = El.code_seg.bounds(full, hf39_c, h2k)
  +he_data: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool} =
    K.p2.fst({XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool},
      {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool},
      K.p2.snd(
        K.P2({XW.U64.ge_u(Word.add(64n, El.Code.va(), H.W64(hi, lo)), El.Code.va()) == True{} : Bool},
             {XW.U64.gt_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Code.va()) == True{} : Bool}),
        K.P2({XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool},
             {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool}), bnds))
  +hle_end: {XW.U64.le_u(Word.add(64n, El.Code.va(), XW.U64.from_nat(List.length(&2, Word(8n), img))), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), img), full, elen) : {XW.U64.le_u(Word.add(64n, El.Code.va(), XW.U64.from_nat(_)), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool};
     %EN.hi32.cat(full) : {XW.U64.le_u(Word.add(64n, El.Code.va(), _), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool};
     round4k.ge_code_full(full, hf39_c))
  +m_img = XM.Bytes.write_list(img, XM.Bytes.zero{}, El.Code.va())
  +hc_img = code_span.of_write_list(img, XM.Bytes.zero{}, bss, lo, hi, El.Code.va(), {==}, {==}, hle_end, he_data,
    (%Equal.sym(Nat, List.length(&2, Word(8n), img), full, elen) : {N.fits(39n, _) == True{} : Bool}; hf39_c))
  +m_ld = El.Loaded.bytes(file, full, argc)
  +hcs_ld: St.CodeSame(m_ld, m_img) =
    (%Equal.sym(Bs(), XEl.File.take(file, 0n, full), img, etake) : St.CodeSame(XM.Bytes.write_list(XW.U64.to_bytes8(argc), XM.Bytes.write_list(_, XM.Bytes.zero{}, El.Code.va()), XEl.Stack.rsp()), m_img);
     Iv.code_same.store64.aligned(m_img, m_img, XEl.Stack.rsp(), argc, St.code_same.refl(m_img), Iv.aligned8.stack_rsp(), {==}))
  +hc_all = code_span.code_same(img, bss, lo, hi, m_img, m_ld, El.Code.va(), hcs_ld, hc_img)
  +e_slots_va: {Word.add(64n, El.Code.va(), XW.U64.from_nat(List.length(&2, Word(8n), pfx))) == St.Slots.va() : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, El.Code.va(), XW.U64.from_nat(List.length(&2, Word(8n), pfx))),
      Word.add(64n, El.Code.va(), XW.U64.from_nat(2048n)), St.Slots.va(),
      Equal.cong(Nat, Word(64n), z => Word.add(64n, El.Code.va(), XW.U64.from_nat(z)), List.length(&2, Word(8n), pfx), 2048n, epfx_len), {==})
  k(cs.l(pfx, sb, bss, lo, hi, m_ld, El.Code.va(), hc_all),
    cs.r(pfx, sb, bss, lo, hi, m_ld, El.Code.va(), St.Slots.va(), e_slots_va, hc_all))

def of_loaded.with_pad(+nf: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs(), +argc: Word(64n),
  +pad: Bs(), epad: {pad == Md.Elf.pad(Nil{}) : Bs()},
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})))) == True{} : Bool}) ->
  StubSpans(U32.from_nat(nf), Md.Bss.memsz(U32.from_nat(nf)),
    U32.from_nat(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
    Md.Nat.hi32(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
    El.Loaded.bytes(Md.Module.code(nf, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), Lb.Slots.bytes(ss, n, tail)),
      Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n), argc), ss, n):
  +sb = Lb.Slots.bytes(ss, n, Nil{})
  +size = List.length(&2, Word(8n), sb)
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +file = Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail))
  +pfx = Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(pad))))))
  +epfx_eq: {pfx == Elf.prefix(lo, hi, bss, nu) : Bs()} =
    Equal.cong(Bs(), Bs(), z => Md.Elf.ehdr(Md.Elf.ph0(lo, hi, Md.Elf.ph1(bss, Md.Stub.pre(Md.Put.u32(nu, Md.Stub.post(z)))))),
      pad, Md.Elf.pad(Nil{}), epad)
  +epfx_len: {List.length(&2, Word(8n), pfx) == 2048n : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), pfx), List.length(&2, Word(8n), Elf.prefix(lo, hi, bss, nu)), 2048n,
      Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z), pfx, Elf.prefix(lo, hi, bss, nu), epfx_eq),
      elf_prefix.len(lo, hi, bss, nu))
  +etake: {XEl.File.take(file, 0n, full) == K.app(Word(8n), pfx, sb) : Bs()} =
    Equal.trans(Bs(), XEl.File.take(file, 0n, full), K.app(Word(8n), Elf.prefix(lo, hi, bss, nu), sb), K.app(Word(8n), pfx, sb),
      file_take.module_code(nf, ss, n, tail),
      Equal.cong(Bs(), Bs(), z => K.app(Word(8n), z, sb), Elf.prefix(lo, hi, bss, nu), pfx, Equal.sym(Bs(), pfx, Elf.prefix(lo, hi, bss, nu), epfx_eq)))
  of_loaded.split(StubSpans(nu, bss, lo, hi, El.Loaded.bytes(file, full, argc), ss, n),
    file, pfx, sb, bss, argc, epfx_len, etake, hf39,
    hc_pfx => hc_slots =>
      stub_spans.pack(nu, bss, lo, hi, El.Loaded.bytes(file, full, argc), ss, n,
        stub_pfx.spans(nu, bss, lo, hi, El.Loaded.bytes(file, full, argc), pad, hc_pfx), hc_slots))

def stub_spans.of_loaded(+nf: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs(), +argc: Word(64n),
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})))) == True{} : Bool}) ->
  StubSpans(U32.from_nat(nf), Md.Bss.memsz(U32.from_nat(nf)),
    U32.from_nat(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
    Md.Nat.hi32(Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n)),
    El.Loaded.bytes(Md.Module.code(nf, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), Lb.Slots.bytes(ss, n, tail)),
      Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n), argc), ss, n):
  of_loaded.with_pad(nf, ss, n, tail, argc, Md.Elf.pad(Nil{}), {==}, hf39)

# ---------------------------------------------------------------------------
# 2. Generic VMA stepping helpers & initial memory invariants
# ---------------------------------------------------------------------------

def Vs0(+bss: U32, +lo: U32, +hi: U32) -> List<&2, XM.Vma>:
  [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)]

def Vs1(+bss: U32, +lo: U32, +hi: U32) -> List<&2, XM.Vma>:
  [XM.Vma{St.Heap.va(), XMm.Shl16(H.W64(0, 17)), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)]

type VmaKind is Data:
  VK.vs0{}
  VK.vs1{}
  VK.vmas{batch: Maybe<&2, Word(64n)>, p0: Word(64n), p1: Word(64n)}

def VmaKind.vs(vk: VmaKind, +bss: U32, +lo: U32, +hi: U32) -> List<&2, XM.Vma>:
  match vk:
    case VK.vs0{}: Vs0(bss, lo, hi)
    case VK.vs1{}: Vs1(bss, lo, hi)
    case VK.vmas{batch, p0, p1}: XMm.Vmas.of(batch, p0, p1, bss, lo, hi)

def vma_kind.lift.go(vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  +hcov: {XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XM.Vmas.can(VmaKind.vs(vk, bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}:
  match vk:
    case VK.vs0{}:
      Xm.vmas.can.tail(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, XW.U64.one(), False{}, False{}, True{},
        Xm.vmas.can.tail(El.Data.vma(bss), [El.Code.vma(lo, hi)], a, XW.U64.one(), False{}, False{}, True{},
          Xm.vmas.can.head(El.Code.vma(lo, hi), Nil{}, a, XW.U64.one(), False{}, False{}, True{}, hcov)))
    case VK.vs1{}:
      Xm.vmas.can.tail(XM.Vma{St.Heap.va(), XMm.Shl16(H.W64(0, 17)), True{}, True{}, False{}},
        Vs0(bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{},
        Xm.vmas.can.tail(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, XW.U64.one(), False{}, False{}, True{},
          Xm.vmas.can.tail(El.Data.vma(bss), [El.Code.vma(lo, hi)], a, XW.U64.one(), False{}, False{}, True{},
            Xm.vmas.can.head(El.Code.vma(lo, hi), Nil{}, a, XW.U64.one(), False{}, False{}, True{}, hcov))))
    case VK.vmas{+batch, +p0, +p1}:
      Equal.trans(Bool,
        XM.Vmas.can(XMm.Vmas.of(batch, p0, p1, bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
        XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
        True{},
        XMm.vmas.can.exec(batch, p0, p1, bss, lo, hi, a), hcov)

def vma_kind.lift(vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  h: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XM.Vmas.can(VmaKind.vs(vk, bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}:
  +hcov: {XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool} =
    Equal.trans(Bool,
      XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
      XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
      True{},
      Equal.sym(Bool,
        XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
        XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
        XMm.vmas.can.exec(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi, a)), h)
  vma_kind.lift.go(vk, bss, lo, hi, a, hcov)

def exec_at.lift(n: Nat, +vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +rip: Word(64n),
  hex: Dc.ExecAt(n, XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), rip)) ->
  Dc.ExecAt(n, VmaKind.vs(vk, bss, lo, hi), rip):
  match n hex:
    case 0n _: Unit{}
    case 1n+p hp:
      (h0, hr) = hp
      (vma_kind.lift(vk, bss, lo, hi, rip, h0), exec_at.lift(p, vk, bss, lo, hi, Word.add(64n, rip, XW.U64.one()), hr))

def step.raw(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat, +ins: XS.Instr,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Con{b0, rest}, bss, lo, hi, m0, XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) == Some{XD.Decoded{len, ins}} : Maybe<&2, XD.Decoded>}) ->
  {XE.Exec.step(XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}) ==
   XE.Exec.instr(ins, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, bits) : XE.Step}:
  +rip = XE.Regs.rip(rs)
  +bs: Bs() = Con{b0, rest}
  hex0 = Mc.code_span.exec(bs, bss, lo, hi, m0, rip, hc)
  hbs0 = Mc.code_span.bytes(bs, bss, lo, hi, m0, rip, hc)
  hhz = Mc.code_span.hiz(bs, bss, lo, hi, m0, rip, hc)
  hex = exec_at.lift(1n+List.length(&2, Word(8n), rest), vk, bss, lo, hi, rip, hex0)
  hbs = Iv.code_same.bytes_at(bs, xb, m0, rip, cs, hbs0, hhz)
  St.exec.at(rs, VmaKind.vs(vk, bss, lo, hi), xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode,
    b0, rest, r, len, ins, e15, hex, hbs, hdec)

def steps.of_eq(+s1: XE.State, +s2: XE.State, e: {XE.Exec.step(s1) == XE.Step.next{s2} : XE.Step}) ->
  XSt.Steps(1n, s1, s2):
  XSt.steps.one(s1, s2, e)

# Data VMA coverage in Vs0
def vma.covers.data(+bss: U32, +off: U32, +sz: U32, +nr: Bool, +nw: Bool,
  +hnc: {H.carry(off, sz) == False{} : Bool},
  hle: {U32.is_le(U32.add(off, sz), bss) == True{} : Bool}) ->
  {XM.Vma.covers(El.Data.vma(bss), H.W64(256, off), H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  +a = H.W64(256, off)
  +end = Word.add(64n, a, H.W64(0, sz))
  +vend = Word.add(64n, St.Data.va(), H.W64(0, bss))
  +e_end: {end == H.W64(256, U32.add(off, sz)) : Word(64n)} =
    Equal.trans(Word(64n), end, H.W64(H.plus(256, 0, H.carry(off, sz)), U32.add(off, sz)), H.W64(256, U32.add(off, sz)),
      H.add(256, off, 0, sz),
      (%Equal.sym(Bool, H.carry(off, sz), False{}, hnc) : {H.W64(H.plus(256, 0, _), U32.add(off, sz)) == H.W64(256, U32.add(off, sz)) : Word(64n)}; {==}))
  +e_vend: {vend == H.W64(256, bss) : Word(64n)} =
    Equal.trans(Word(64n), vend, H.W64(H.plus(256, 0, H.carry(0, bss)), U32.add(0, bss)), H.W64(256, bss),
      H.add(256, 0, 0, bss),
      (%Equal.sym(Bool, H.carry(0, bss), False{}, XMm.carry.zero.l(bss)) :
        {H.W64(H.plus(256, 0, _), U32.add(0, bss)) == H.W64(256, bss) : Word(64n)};
       Equal.cong(U32, Word(64n), x => H.W64(256, x), U32.add(0, bss), bss, XMm.u32.add.zero.l(bss))))
  +h_ge_a: {XW.U64.ge_u(end, a) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(256, U32.add(off, sz)), e_end) : {XW.U64.ge_u(_, a) == True{} : Bool};
     XMm.u64.ge.same_hi(256, U32.add(off, sz), off, XMm.u32.add.ge_l(off, sz, hnc)))
  +h_ge_base: {XW.U64.ge_u(a, St.Data.va()) == True{} : Bool} =
    XMm.u64.ge.same_hi(256, off, 0, H.ge.zero(off))
  +h_le_vend: {XW.U64.le_u(end, vend) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(256, U32.add(off, sz)), e_end) : {XW.U64.le_u(_, vend) == True{} : Bool};
     %Equal.sym(Word(64n), vend, H.W64(256, bss), e_vend) : {XW.U64.le_u(H.W64(256, U32.add(off, sz)), _) == True{} : Bool};
     XMm.u64.le.same_hi(256, U32.add(off, sz), bss, hle))
  %Equal.sym(Bool, XM.Vma.perm_ok(El.Data.vma(bss), nr, nw, False{}), True{}, XMm.perm_ok.rw(nr, nw)) :
    {Bool.and(_, Bool.and(XW.U64.ge_u(end, a), Bool.and(XW.U64.ge_u(a, St.Data.va()), XW.U64.le_u(end, vend)))) == True{} : Bool}
  %Equal.sym(Bool, XW.U64.ge_u(end, a), True{}, h_ge_a) :
    {Bool.and(_, Bool.and(XW.U64.ge_u(a, St.Data.va()), XW.U64.le_u(end, vend))) == True{} : Bool}
  %Equal.sym(Bool, XW.U64.ge_u(a, St.Data.va()), True{}, h_ge_base) :
    {Bool.and(_, XW.U64.le_u(end, vend)) == True{} : Bool}
  h_le_vend

def vs0.can.data(+bss: U32, +lo: U32, +hi: U32, +off: U32, +sz: U32, +nr: Bool, +nw: Bool,
  +hnc: {H.carry(off, sz) == False{} : Bool},
  hle: {U32.is_le(U32.add(off, sz), bss) == True{} : Bool}) ->
  {XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, off), H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  Xm.vmas.can.tail(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], H.W64(256, off), H.W64(0, sz), nr, nw, False{},
    Xm.vmas.can.head(El.Data.vma(bss), [El.Code.vma(lo, hi)], H.W64(256, off), H.W64(0, sz), nr, nw, False{},
      vma.covers.data(bss, off, sz, nr, nw, hnc, hle)))

# Initial MemBytes(512/514, Zero) for El.Loaded.bytes via MemTrace
def u32.eq.false_of_lt(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case U32{+wa} U32{+wb} h0:
      %Equal.sym(Cmp, Word.cmp(32n, wa, wb), LT{}, XMm.cmp.is_lt.eq(Word.cmp(32n, wa, wb), h0)) : {Cmp.is_eq(_) == False{} : Bool}
      {==}

def mem_bytes.write_list_below(xs: Bs(), +m: XM.Bytes, +va: Word(64n), +end_f: Word(64n), +hb: U32, +wb: WmM.Wasm.Bytes,
  mb: St.MemBytes(m, hb, wb),
  +hva_data: {XW.U64.le_u(va, El.Data.va()) == True{} : Bool},
  +hle_end: {XW.U64.le_u(Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), xs))), end_f) == True{} : Bool},
  +he_data: {XW.U64.le_u(end_f, El.Data.va()) == True{} : Bool},
  +hfit: {N.fits(39n, List.length(&2, Word(8n), xs)) == True{} : Bool},
  +hgt_data: {U32.is_lt(256, hb) == True{} : Bool}) ->
  St.MemBytes(XM.Bytes.write_list(xs, m, va), hb, wb):
  match xs:
    case Nil{}: mb
    case Con{+b, +rest}:
      +p = List.length(&2, Word(8n), rest)
      +va1 = Word.add(64n, va, XW.U64.one())
      +hfit_p = N.fits.le(39n, p, 1n+p, K.le.succ(p, p, K.le.refl(p)), hfit)
      +hhi = hi_lt512_of_le_data(va, hva_data)
      +hhi1 = hi_inc_lt512_of_le256(va, hi_le256_of_le_data(va, hva_data))
      +hva_lt1 = u64.lt_inc_of_hi_lt512(va, hhi)
      +hle_end1: {XW.U64.le_u(Word.add(64n, va1, XW.U64.from_nat(p)), end_f) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, va1, XW.U64.from_nat(p)), Word.add(64n, va, XW.U64.from_nat(1n+p)), u64.add_one_add(va, p)) :
          {XW.U64.le_u(_, end_f) == True{} : Bool}; hle_end)
      +hva1_le_end: {XW.U64.le_u(va1, end_f) == True{} : Bool} =
        El.u64.le.trans(va1, Word.add(64n, va1, XW.U64.from_nat(p)), end_f,
          El.u64.le.of_ge(va1, Word.add(64n, va1, XW.U64.from_nat(p)),
            El.adc.ge(64n, va1, XW.U64.from_nat(p), u64.out_lt512_fits39(va1, p, hhi1, hfit_p))),
          hle_end1)
      +hva1_data: {XW.U64.le_u(va1, El.Data.va()) == True{} : Bool} =
        El.u64.le.trans(va1, end_f, El.Data.va(), hva1_le_end, he_data)
      +hva_lt_data: {XW.U64.lt_u(va, El.Data.va()) == True{} : Bool} =
        Iv.cmp.trans.lt_le(64n, va, va1, El.Data.va(), hva_lt1, hva1_data)
      +hlt_hb: {U32.is_lt(St.Hi(va), hb) == True{} : Bool} =
        Q.lt.trans(St.Hi(va), 256, hb, u32.lt_256.of_lt_data(va, hva_lt_data), hgt_data)
      +mb1 = St.mem_bytes.set_other(m, hb, wb, va, b, mb, u32.eq.false_of_lt(St.Hi(va), hb, hlt_hb))
      mem_bytes.write_list_below(rest, XM.Bytes.set(m, va, b), va1, end_f, hb, wb, mb1, hva1_data, hle_end1, he_data, hfit_p, hgt_data)

def mem_bytes.of_loaded.go(+file: Bs(), +img: Bs(), +full: Nat, +argc: Word(64n), +hb: U32,
  +etake: {XEl.File.take(file, 0n, full) == img : Bs()},
  +elen: {List.length(&2, Word(8n), img) == full : Nat},
  +hf39: {N.fits(39n, full) == True{} : Bool},
  +h2k: {Nat.is_le(2048n, full) == True{} : Bool},
  +hgt_data: {U32.is_lt(256, hb) == True{} : Bool},
  +hne_stk: {U32.is_eq(32767, hb) == False{} : Bool}) ->
  St.MemBytes(El.Loaded.bytes(file, full, argc), hb, WmM.Wasm.Bytes.zero{}):
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +end0 = XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))
  +bnds = El.code_seg.bounds(full, hf39, h2k)
  +he_data: {XW.U64.le_u(end0, El.Data.va()) == True{} : Bool} =
    K.p2.fst({XW.U64.le_u(end0, El.Data.va()) == True{} : Bool},
      {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), end0) == True{} : Bool},
      K.p2.snd(
        K.P2({XW.U64.ge_u(Word.add(64n, El.Code.va(), H.W64(hi, lo)), El.Code.va()) == True{} : Bool},
             {XW.U64.gt_u(end0, El.Code.va()) == True{} : Bool}),
        K.P2({XW.U64.le_u(end0, El.Data.va()) == True{} : Bool},
             {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), end0) == True{} : Bool}), bnds))
  +hle_end: {XW.U64.le_u(Word.add(64n, El.Code.va(), XW.U64.from_nat(List.length(&2, Word(8n), img))), end0) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), img), full, elen) : {XW.U64.le_u(Word.add(64n, El.Code.va(), XW.U64.from_nat(_)), end0) == True{} : Bool};
     %EN.hi32.cat(full) : {XW.U64.le_u(Word.add(64n, El.Code.va(), _), end0) == True{} : Bool};
     round4k.ge_code_full(full, hf39))
  +m_img = XM.Bytes.write_list(img, XM.Bytes.zero{}, El.Code.va())
  +mb_img = mem_bytes.write_list_below(img, XM.Bytes.zero{}, El.Code.va(), end0, hb, WmM.Wasm.Bytes.zero{},
    St.mem_bytes.zero(hb), {==}, hle_end, he_data,
    (%Equal.sym(Nat, List.length(&2, Word(8n), img), full, elen) : {N.fits(39n, _) == True{} : Bool}; hf39), hgt_data)
  %Equal.sym(Bs(), XEl.File.take(file, 0n, full), img, etake) :
    St.MemBytes(XM.Bytes.write_list(XW.U64.to_bytes8(argc), XM.Bytes.write_list(_, XM.Bytes.zero{}, El.Code.va()), XEl.Stack.rsp()), hb, WmM.Wasm.Bytes.zero{})
  Iv.mem_bytes.store64.aligned_other(m_img, hb, WmM.Wasm.Bytes.zero{}, XEl.Stack.rsp(), argc, mb_img, Iv.aligned8.stack_rsp(), hne_stk)

def mem_bytes.of_loaded(+nf: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs(), +argc: Word(64n), +hb: U32,
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})))) == True{} : Bool},
  +hgt_data: {U32.is_lt(256, hb) == True{} : Bool},
  +hne_stk: {U32.is_eq(32767, hb) == False{} : Bool}) ->
  St.MemBytes(El.Loaded.bytes(Md.Module.code(nf, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), Lb.Slots.bytes(ss, n, tail)),
    Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n), argc), hb, WmM.Wasm.Bytes.zero{}):
  +sb = Lb.Slots.bytes(ss, n, Nil{})
  +size = List.length(&2, Word(8n), sb)
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +pfx = Elf.prefix(lo, hi, bss, nu)
  +img = K.app(Word(8n), pfx, sb)
  +elen: {List.length(&2, Word(8n), img) == full : Nat} =
    Equal.trans(Nat, List.length(&2, Word(8n), img), Nat.add(List.length(&2, Word(8n), pfx), size), full,
      k_app.len(Word(8n), pfx, sb),
      Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), pfx), size), Nat.add(2048n, size), full,
        Equal.cong(Nat, Nat, z => Nat.add(z, size), List.length(&2, Word(8n), pfx), 2048n, elf_prefix.len(lo, hi, bss, nu)),
        K.add.comm(2048n, size)))
  +hf39_c: {N.fits(39n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {N.fits(39n, _) == True{} : Bool}; hf39)
  +h2k: {Nat.is_le(2048n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {Nat.is_le(2048n, _) == True{} : Bool}; K.le.add(2048n, size))
  mem_bytes.of_loaded.go(Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail)), img, full, argc, hb,
    file_take.module_code(nf, ss, n, tail), elen, hf39_c, h2k, hgt_data, hne_stk)

# ---------------------------------------------------------------------------
# 3. _start prologue (0x4000b0..0x400148, 24 steps)
# ---------------------------------------------------------------------------

def decode.mov_r10(nu: U32, +tail: Bs()) ->
  {XD.Decode.bytes(K.app(Word(8n), Stub.mov_r10(nu), tail)) ==
   Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, H.W64(0, nu)}}} : Maybe<&2, XD.Decoded>}:
  match nu:
    case U32{+w}:
      +ew = X.w32_of_u32.bits(w)
      %Equal.sym(Word(32n), XW.U64.w32_of_u32(U32{w}), w, ew) :
        {Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, Sd.Word.pad(32n, 32n, _)}}} ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, Sd.Word.cat(32n, 32n, w, Word.zero(32n))}}} : Maybe<&2, XD.Decoded>}
      %Equal.sym(Word(64n), Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.pad(32n, 32n, w), Ct.cat.zero_pad(32n, 32n, w)) :
        {Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, Sd.Word.pad(32n, 32n, w)}}} ==
         Some{XD.Decoded{6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, _}}} : Maybe<&2, XD.Decoded>}
      {==}

type DataWrite is Data:
  DW{o: U32, v: Word(64n)}

def Prologue.writes(+nu: U32, +argc: Word(64n)) -> List<&2, DataWrite>:
  [
    DW{88, argc},
    DW{80, H.W64(0, nu)},
    DW{96, St.Grow.va()},
    DW{104, St.FlatGrow.va()},
    DW{0, H.W64(0, 8192)},
    DW{8, H.W64(0, 1056256)},
    DW{16, H.W64(0, 1056768)},
    DW{24, H.W64(0, 3153920)},
    DW{32, H.W64(0, 1056768)},
    DW{40, H.W64(0, 3153920)},
    DW{48, H.W64(0, 1114112)},
    DW{56, H.W64(256, 0)},
    DW{64, H.W64(0, 17)},
    DW{72, H.W64(0, 1)}
  ]

def ApplyDataWrites(ws: List<&2, DataWrite>, m: XM.Bytes) -> XM.Bytes:
  match ws:
    case Nil{}: m
    case Con{DW{o, v}, rest}:
      ApplyDataWrites(rest, St.Bytes.store64(m, H.W64(256, o), v))

def Prologue.xb(+m_ld: XM.Bytes, +nu: U32, +argc: Word(64n)) -> XM.Bytes:
  ApplyDataWrites(Prologue.writes(nu, argc), m_ld)

def Prologue.rs(+nu: U32, +argc: Word(64n)) -> XE.Regs:
  +z = XW.U64.zero()
  XE.Regs{St.Data.va(), z, z, argc, XEl.Stack.rsp(), z, St.Slots.va(), z, H.W64(0, nu), z, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(),
    H.W64(0, 4194633), XW.Flags.logic(32n, Word.zero(32n))}

def AllAligned8(ws: List<&2, DataWrite>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{DW{o, _}, rest}: K.P2(St.Aligned8(H.W64(256, o)), AllAligned8(rest))

def apply_data.code_same(ws: List<&2, DataWrite>, +m: XM.Bytes, +m0: XM.Bytes,
  cs: St.CodeSame(m, m0), hal: AllAligned8(ws)) ->
  St.CodeSame(ApplyDataWrites(ws, m), m0):
  match ws hal:
    case Nil{} _: cs
    case Con{DW{+o, +v}, +rest} hp:
      (ha, hr) = hp
      +ehi: {St.Hi(H.W64(256, o)) == 256 : U32} = H.hi.of(256, o)
      +hge256: {U32.is_le(256, St.Hi(H.W64(256, o))) == True{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, o)), 256, ehi) : {U32.is_le(256, _) == True{} : Bool}; {==})
      apply_data.code_same(rest, St.Bytes.store64(m, H.W64(256, o), v), m0,
        Iv.code_same.store64.aligned(m, m0, H.W64(256, o), v, cs, ha, hge256), hr)

def apply_data.mem_bytes(ws: List<&2, DataWrite>, +m: XM.Bytes, +hb: U32, +wb: WmM.Wasm.Bytes,
  mb: St.MemBytes(m, hb, wb), hal: AllAligned8(ws), +hne: {U32.is_eq(256, hb) == False{} : Bool}) ->
  St.MemBytes(ApplyDataWrites(ws, m), hb, wb):
  match ws hal:
    case Nil{} _: mb
    case Con{DW{+o, +v}, +rest} hp:
      (ha, hr) = hp
      +ehi: {St.Hi(H.W64(256, o)) == 256 : U32} = H.hi.of(256, o)
      +hne_a: {U32.is_eq(St.Hi(H.W64(256, o)), hb) == False{} : Bool} =
        (%Equal.sym(U32, St.Hi(H.W64(256, o)), 256, ehi) : {U32.is_eq(_, hb) == False{} : Bool}; hne)
      apply_data.mem_bytes(rest, St.Bytes.store64(m, H.W64(256, o), v), hb, wb,
        Iv.mem_bytes.store64.aligned_other(m, hb, wb, H.W64(256, o), v, mb, ha, hne_a), hr, hne)

def AllNe(ws: List<&2, DataWrite>, +c: U32) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{DW{o, _}, rest}:
      K.P2(St.Aligned8(H.W64(256, o)),
      K.P2({XW.U64.eq(H.W64(256, o), H.W64(256, c)) == False{} : Bool}, AllNe(rest, c)))

def apply_data.load64_ne(ws: List<&2, DataWrite>, +m: XM.Bytes, +c: U32,
  +hc: St.Aligned8(H.W64(256, c)), hne: AllNe(ws, c)) ->
  {St.Bytes.load64(ApplyDataWrites(ws, m), H.W64(256, c)) == St.Bytes.load64(m, H.W64(256, c)) : Word(64n)}:
  match ws hne:
    case Nil{} _: {==}
    case Con{DW{+o, +v}, +rest} hp:
      (ha, (hneq, hr)) = hp
      Equal.trans(Word(64n),
        St.Bytes.load64(ApplyDataWrites(rest, St.Bytes.store64(m, H.W64(256, o), v)), H.W64(256, c)),
        St.Bytes.load64(St.Bytes.store64(m, H.W64(256, o), v), H.W64(256, c)),
        St.Bytes.load64(m, H.W64(256, c)),
        apply_data.load64_ne(rest, St.Bytes.store64(m, H.W64(256, o), v), c, hc, hr),
        St.load64.store64.ne_aligned(m, H.W64(256, o), H.W64(256, c), v, ha, hc, hneq))

def load64_after(+ws: List<&2, DataWrite>, +m: XM.Bytes, +c: U32, +v: Word(64n),
  +hc: St.Aligned8(H.W64(256, c)), hne: AllNe(ws, c)) ->
  {St.Bytes.load64(ApplyDataWrites(ws, St.Bytes.store64(m, H.W64(256, c), v)), H.W64(256, c)) == v : Word(64n)}:
  Equal.trans(Word(64n),
    St.Bytes.load64(ApplyDataWrites(ws, St.Bytes.store64(m, H.W64(256, c), v)), H.W64(256, c)),
    St.Bytes.load64(St.Bytes.store64(m, H.W64(256, c), v), H.W64(256, c)),
    v,
    apply_data.load64_ne(ws, St.Bytes.store64(m, H.W64(256, c), v), c, hc, hne),
    St.load64.store64.eq(m, H.W64(256, c), v))

def prologue.all_aligned(+nu: U32, +argc: Word(64n)) -> AllAligned8(Prologue.writes(nu, argc)):
  (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})),
  (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})),
  (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, ({==}, {==})),
  (({==}, ({==}, {==})), (({==}, ({==}, {==})), Unit{}))))))))))))))

def prologue.code_same(+m_ld: XM.Bytes, +nu: U32, +argc: Word(64n)) ->
  St.CodeSame(Prologue.xb(m_ld, nu, argc), m_ld):
  apply_data.code_same(Prologue.writes(nu, argc), m_ld, m_ld, St.code_same.refl(m_ld), prologue.all_aligned(nu, argc))

def prologue.mem_bytes(+m_ld: XM.Bytes, +nu: U32, +argc: Word(64n), +hb: U32,
  mb: St.MemBytes(m_ld, hb, WmM.Wasm.Bytes.zero{}), +hne: {U32.is_eq(256, hb) == False{} : Bool}) ->
  St.MemBytes(Prologue.xb(m_ld, nu, argc), hb, WmM.Wasm.Bytes.zero{}):
  apply_data.mem_bytes(Prologue.writes(nu, argc), m_ld, hb, WmM.Wasm.Bytes.zero{}, mb, prologue.all_aligned(nu, argc), hne)

def prologue.glob_rel(+m_ld: XM.Bytes, +nu: U32, +argc: Word(64n)) ->
  Iv.GlobRel(Prologue.xb(m_ld, nu, argc), InW.Gls.values(Mp.Regs(Md.Regs.start(Rt.Layout.main()))), H.W64(0, 17), H.W64(0, 1), nu, argc):
  +a: K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})) = ({==}, ({==}, {==}))
  +m1  = St.Bytes.store64(m_ld, H.W64(256, 88), argc)
  +m2  = St.Bytes.store64(m1,   H.W64(256, 80), H.W64(0, nu))
  +m3  = St.Bytes.store64(m2,   H.W64(256, 96), St.Grow.va())
  +m4  = St.Bytes.store64(m3,   H.W64(256, 104), St.FlatGrow.va())
  +m5  = St.Bytes.store64(m4,   H.W64(256, 0),  H.W64(0, 8192))
  +m6  = St.Bytes.store64(m5,   H.W64(256, 8),  H.W64(0, 1056256))
  +m7  = St.Bytes.store64(m6,   H.W64(256, 16), H.W64(0, 1056768))
  +m8  = St.Bytes.store64(m7,   H.W64(256, 24), H.W64(0, 3153920))
  +m9  = St.Bytes.store64(m8,   H.W64(256, 32), H.W64(0, 1056768))
  +m10 = St.Bytes.store64(m9,   H.W64(256, 40), H.W64(0, 3153920))
  +m11 = St.Bytes.store64(m10,  H.W64(256, 48), H.W64(0, 1114112))
  +m12 = St.Bytes.store64(m11,  H.W64(256, 56), H.W64(256, 0))
  +m13 = St.Bytes.store64(m12,  H.W64(256, 64), H.W64(0, 17))
  +w13: List<&2, DataWrite> = [DW{72, H.W64(0, 1)}]
  +w12: List<&2, DataWrite> = Con{DW{64, H.W64(0, 17)}, w13}
  +w11: List<&2, DataWrite> = Con{DW{56, H.W64(256, 0)}, w12}
  +w10: List<&2, DataWrite> = Con{DW{48, H.W64(0, 1114112)}, w11}
  +w9:  List<&2, DataWrite> = Con{DW{40, H.W64(0, 3153920)}, w10}
  +w8:  List<&2, DataWrite> = Con{DW{32, H.W64(0, 1056768)}, w9}
  +w7:  List<&2, DataWrite> = Con{DW{24, H.W64(0, 3153920)}, w8}
  +w6:  List<&2, DataWrite> = Con{DW{16, H.W64(0, 1056768)}, w7}
  +w5:  List<&2, DataWrite> = Con{DW{8, H.W64(0, 1056256)}, w6}
  +w4:  List<&2, DataWrite> = Con{DW{0, H.W64(0, 8192)}, w5}
  +w3:  List<&2, DataWrite> = Con{DW{104, St.FlatGrow.va()}, w4}
  +w2:  List<&2, DataWrite> = Con{DW{96, St.Grow.va()}, w3}
  +w1:  List<&2, DataWrite> = Con{DW{80, H.W64(0, nu)}, w2}
  +e0   = load64_after(w5,  m4,  0,   H.W64(0, 8192),    a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))))
  +e8   = load64_after(w6,  m5,  8,   H.W64(0, 1056256), a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))
  +e16  = load64_after(w7,  m6,  16,  H.W64(0, 1056768), a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))
  +e24  = load64_after(w8,  m7,  24,  H.W64(0, 3153920), a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))
  +e32  = load64_after(w9,  m8,  32,  H.W64(0, 1056768), a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))
  +e40  = load64_after(w10, m9,  40,  H.W64(0, 3153920), a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))
  +e48  = load64_after(w11, m10, 48,  H.W64(0, 1114112), a, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))
  +e56  = load64_after(w12, m11, 56,  H.W64(256, 0),     a, (a, ({==}, (a, ({==}, Unit{})))))
  +e64  = load64_after(w13, m12, 64,  H.W64(0, 17),      a, (a, ({==}, Unit{})))
  +e72  = St.load64.store64.eq(m13, H.W64(256, 72), H.W64(0, 1))
  +e80  = load64_after(w2,  m1,  80,  H.W64(0, nu),      a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))))))))))
  +e88  = load64_after(w1,  m_ld, 88, argc,               a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))))))))))))
  +e96  = load64_after(w3,  m2,  96,  St.Grow.va(),      a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))))))))
  +e104 = load64_after(w4,  m3,  104, St.FlatGrow.va(),  a, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, (a, ({==}, Unit{})))))))))))))))))))))
  (e0, (e8, (e16, (e24, (e32, (e40, (e48, (e56, (e64, (e72, (e80, (e88, (e96, e104)))))))))))))

def glob_rel.get80(+xb: XM.Bytes, +gs: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nu: U32, +argc: Word(64n),
  hg: Iv.GlobRel(xb, gs, p0, p1, nu, argc)) -> {St.Bytes.load64(xb, H.W64(256, 80)) == H.W64(0, nu) : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (e80, _))))))))))) = hg
  e80

# Execute a single concrete instruction in Vs0 whose Exec.instr reduces directly to Step.next
def step_vs0.next(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +rs: XE.Regs, +xb: XM.Bytes, +rs2: XE.Regs, +xb2: XM.Bytes,
  +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat, +ins: XS.Instr,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Con{b0, rest}, bss, lo, hi, m0, XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) == Some{XD.Decoded{len, ins}} : Maybe<&2, XD.Decoded>},
  heval: {XE.Exec.instr(ins, XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
            XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, bits) ==
          XE.Step.next{XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}) ->
  XSt.Steps(1n,
    XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}):
  XSt.steps.one(
    XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    Equal.trans(XE.Step,
      XE.Exec.step(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}),
      XE.Exec.instr(ins, XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
        XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, bits),
      XE.Step.next{XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}},
      step.raw(VK.vs0{}, bss, lo, hi, m0, rs, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode,
        b0, rest, r, len, ins, e15, cs, hc, hdec),
      heval))

# Helper for a concrete mov-to-Data-slot instruction in Vs0 (off <= 104, bss >= 1048576)
def vs0.can.data_slot(+bss: U32, +lo: U32, +hi: U32, +off: U32, +nr: Bool, +nw: Bool,
  +hnc: {H.carry(off, 8) == False{} : Bool},
  +hle1m: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool},
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool}) ->
  {XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, off), H.W64(0, 8), nr, nw, False{}) == True{} : Bool}:
  vs0.can.data(bss, lo, hi, off, 8, nr, nw, hnc, Op.u32.le.trans(U32.add(off, 8), 1048576, bss, hle1m, hbss))

# Step 1..4: Stub.pre18 + Stub.mov_r10(nu) (4 steps: 0x4000b0 -> 0x4000c8)
def prologue.part1(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hargc: {St.Bytes.load64(m_ld, XEl.Stack.rsp()) == argc : Word(64n)},
  +hc_pre18: Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m_ld, H.W64(0, 4194480)),
  +hc_mov: Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m_ld, H.W64(0, 4194498))) ->
  XSt.Steps(4n,
    XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), XM.Mem{Vs0(bss, lo, hi), m_ld, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{
      XE.Regs{XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
        XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
        H.W64(0, 4194504), XW.Flags.init()},
      XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(m_ld, H.W64(256, 88), argc), XM.Mmap.start()},
      0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +fl = XW.Flags.init()
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +rs0 = XE.Regs.init(El.Entry(), rsp)
  +rs1: XE.Regs = XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, z, z, z, z, z, z, H.W64(0, 4194484), fl}
  +rs2: XE.Regs = XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, z, z, z, z, z, St.Data.va(), H.W64(0, 4194494), fl}
  +rs3: XE.Regs = XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, z, z, z, z, z, St.Data.va(), H.W64(0, 4194498), fl}
  +rs4: XE.Regs = XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194504), fl}
  +m1 = St.Bytes.store64(m_ld, H.W64(256, 88), argc)
  +cs0 = St.code_same.refl(m_ld)
  +cs1 = Iv.code_same.store64.aligned(m_ld, m_ld, H.W64(256, 88), argc, cs0, ({==}, ({==}, {==})), {==})
  +i0 = By.Puts([72, 139, 28, 36], Nil{})
  +i1 = By.Puts([73, 191, 0, 0, 0, 0, 0, 1, 0, 0], Nil{})
  +i2 = By.Puts([73, 137, 95, 88], Nil{})
  +hc0 = cs.l(i0, K.app(Word(8n), i1, i2), bss, lo, hi, m_ld, H.W64(0, 4194480), hc_pre18)
  +hc_12 = cs.r(i0, K.app(Word(8n), i1, i2), bss, lo, hi, m_ld, H.W64(0, 4194480), H.W64(0, 4194484), {==}, hc_pre18)
  +hc1 = cs.l(i1, i2, bss, lo, hi, m_ld, H.W64(0, 4194484), hc_12)
  +hc2 = cs.r(i1, i2, bss, lo, hi, m_ld, H.W64(0, 4194484), H.W64(0, 4194494), {==}, hc_12)
  +st1 = step_vs0.next(bss, lo, hi, m_ld, rs0, m_ld, rs1, m_ld, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([139, 28, 36], Nil{}), 11n, 4n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.mem{XS.Ea.mem{Some{4}, None{}, 1, z}}}, {==}, cs0, hc0, +t => {==},
    (%Equal.sym(Word(64n), St.Bytes.load64(m_ld, rsp), argc, hargc) :
      {XE.Step.next{XE.State{XE.Regs{z, z, z, _, rsp, z, z, z, z, z, z, z, z, z, z, z, H.W64(0, 4194484), fl}, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +st2 = step_vs0.next(bss, lo, hi, m_ld, rs1, m_ld, rs2, m_ld, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([191, 0, 0, 0, 0, 0, 1, 0, 0], Nil{}), 5n, 10n,
    XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{15}, St.Data.va()}, {==}, cs0, hc1, +t => {==}, {==})
  +hcan88 = vs0.can.data_slot(bss, lo, hi, 88, False{}, True{}, {==}, {==}, hbss)
  +st3 = step_vs0.next(bss, lo, hi, m_ld, rs2, m_ld, rs3, m1, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 95, 88], Nil{}), 11n, 4n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, 88)}}, XS.Op.reg{3}}, {==}, cs0, hc2, +t => {==},
    (%Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, 88), H.W64(0, 8), False{}, True{}, False{}), True{}, hcan88) :
      {XE.Step.of_write(XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs3, m},
           XM.Mem.store_bytes.if(_, Vs0(bss, lo, hi), m_ld, nxt, H.W64(256, 88), XW.U64.to_bytes8(argc)))) ==
       XE.Step.next{XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +st4 = step_vs0.next(bss, lo, hi, m_ld, rs3, m1, rs4, m1, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(65), Con{Sd.Byte.from_u32(186), Md.Put.u32(nu, Nil{})}, 9n, 6n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, H.W64(0, nu)}, {==}, cs1, hc_mov, +t => decode.mov_r10(nu, t),
    (%Equal.sym(Word(64n), XW.U64.zext32(H.W64(0, nu)), H.W64(0, nu),
       Equal.trans(Word(64n), XW.U64.zext32(H.W64(0, nu)), XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(nu))), H.W64(0, nu),
         Equal.cong(Word(64n), Word(64n), z => XW.U64.zext32(z), H.W64(0, nu), Sd.Word.pad(32n, 32n, H.bits(nu)), Ct.cat.zero_pad(32n, 32n, H.bits(nu))),
         Mc.pad32.w64(nu))) :
      {XE.Step.next{XE.State{XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, _, z, z, z, z, St.Data.va(), H.W64(0, 4194504), fl}, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  XSt.steps.trans(1n, 3n,
    XE.State{rs0, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    st1,
    XSt.steps.trans(1n, 2n,
      XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
      XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
      XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
      st2,
      XSt.steps.trans(1n, 1n,
        XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), m_ld, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
        XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
        XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
        st3, st4)))

# Generic 1-step movq $imm32, off(%r15) in Vs0 (when r15 == St.Data.va())
def step_vs0.store_imm(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +rs: XE.Regs, +xb: XM.Bytes, +off: U32, +val: Word(64n), +rip2: Word(64n),
  +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +erip2: {Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)) == rip2 : Word(64n)},
  +hnc: {H.carry(off, 8) == False{} : Bool},
  +hle1m: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool},
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Con{b0, rest}, bss, lo, hi, m0, XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) ==
    Some{XD.Decoded{len, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, val}}} : Maybe<&2, XD.Decoded>}) ->
  XSt.Steps(1n,
    XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}):
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)))
  +hcan = vs0.can.data_slot(bss, lo, hi, off, False{}, True{}, hnc, hle1m, hbss)
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), er15)
  +eaddr: {Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)) == H.W64(256, off) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)),
      Word.add(64n, St.Data.va(), H.W64(0, off)),
      H.W64(256, off),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), er15_1) :
        {Word.add(64n, Word.add(64n, _, XW.U64.zero()), H.W64(0, off)) == Word.add(64n, St.Data.va(), H.W64(0, off)) : Word(64n)}; {==}),
      Equal.trans(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, off)), H.W64(H.plus(256, 0, H.carry(0, off)), U32.add(0, off)), H.W64(256, off),
        H.add(256, 0, 0, off),
        (%Equal.sym(Bool, H.carry(0, off), False{}, XMm.carry.zero.l(off)) : {H.W64(H.plus(256, 0, _), U32.add(0, off)) == H.W64(256, off) : Word(64n)};
         Equal.cong(U32, Word(64n), z => H.W64(256, z), U32.add(0, off), off, XMm.u32.add.zero.l(off)))))
  +heval: {XE.Exec.instr(XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, val},
            XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
            rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, bits) ==
           XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step} =
    (%Equal.sym(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)), H.W64(256, off), eaddr) :
      {XE.Step.of_write(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m},
           XM.Mem.store_bytes.if(XM.Vmas.can(Vs0(bss, lo, hi), _, H.W64(0, 8), False{}, True{}, False{}), Vs0(bss, lo, hi), xb, nxt, _, XW.U64.to_bytes8(val)))) ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, off), H.W64(0, 8), False{}, True{}, False{}), True{}, hcan) :
      {XE.Step.of_write(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m},
           XM.Mem.store_bytes.if(_, Vs0(bss, lo, hi), xb, nxt, H.W64(256, off), XW.U64.to_bytes8(val)))) ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)), rip2, erip2) :
      {XE.Step.next{XE.State{XE.Regs.set_rip(rs, _), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==})
  step_vs0.next(bss, lo, hi, m0, rs, xb, XE.Regs.set_rip(rs, rip2), St.Bytes.store64(xb, H.W64(256, off), val),
    nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, b0, rest, r, len,
    XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, val}, e15, cs, hc, hdec, heval)

# Generic 1-step mov %reg, off(%r15) in Vs0
def step_vs0.store_reg(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +rs: XE.Regs, +xb: XM.Bytes, +src: U32, +off: U32, +val: Word(64n), +rip2: Word(64n),
  +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +er15: {XE.Regs.get(rs, 15) == St.Data.va() : Word(64n)},
  +esrc: {XE.Regs.get(rs, src) == val : Word(64n)},
  +erip2: {Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)) == rip2 : Word(64n)},
  +hnc: {H.carry(off, 8) == False{} : Bool},
  +hle1m: {U32.is_le(U32.add(off, 8), 1048576) == True{} : Bool},
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Con{b0, rest}, bss, lo, hi, m0, XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) ==
    Some{XD.Decoded{len, XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, XS.Op.reg{src}}}} : Maybe<&2, XD.Decoded>}) ->
  XSt.Steps(1n,
    XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}):
  +rs1 = XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)))
  +hcan = vs0.can.data_slot(bss, lo, hi, off, False{}, True{}, hnc, hle1m, hbss)
  +er15_1: {XE.Regs.get(rs1, 15) == St.Data.va() : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, 15), XE.Regs.get(rs, 15), St.Data.va(), St.regs.get.set_rip(rs, 15, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), er15)
  +esrc_1: {XE.Regs.get(rs1, src) == val : Word(64n)} =
    Equal.trans(Word(64n), XE.Regs.get(rs1, src), XE.Regs.get(rs, src), val, St.regs.get.set_rip(rs, src, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), esrc)
  +eaddr: {Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)) == H.W64(256, off) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)),
      Word.add(64n, St.Data.va(), H.W64(0, off)),
      H.W64(256, off),
      (%Equal.sym(Word(64n), XE.Regs.get(rs1, 15), St.Data.va(), er15_1) :
        {Word.add(64n, Word.add(64n, _, XW.U64.zero()), H.W64(0, off)) == Word.add(64n, St.Data.va(), H.W64(0, off)) : Word(64n)}; {==}),
      Equal.trans(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, off)), H.W64(H.plus(256, 0, H.carry(0, off)), U32.add(0, off)), H.W64(256, off),
        H.add(256, 0, 0, off),
        (%Equal.sym(Bool, H.carry(0, off), False{}, XMm.carry.zero.l(off)) : {H.W64(H.plus(256, 0, _), U32.add(0, off)) == H.W64(256, off) : Word(64n)};
         Equal.cong(U32, Word(64n), z => H.W64(256, z), U32.add(0, off), off, XMm.u32.add.zero.l(off)))))
  +heval: {XE.Exec.instr(XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, XS.Op.reg{src}},
            XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
            rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, bits) ==
           XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step} =
    (%Equal.sym(Word(64n), XE.Regs.get(rs1, src), val, esrc_1) :
      {XE.Step.of_write(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m},
           XM.Mem.store_u64(XM.Mem{Vs0(bss, lo, hi), xb, nxt}, Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)), _))) ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, XE.Regs.get(rs1, 15), XW.U64.zero()), H.W64(0, off)), H.W64(256, off), eaddr) :
      {XE.Step.of_write(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m},
           XM.Mem.store_bytes.if(XM.Vmas.can(Vs0(bss, lo, hi), _, H.W64(0, 8), False{}, True{}, False{}), Vs0(bss, lo, hi), xb, nxt, _, XW.U64.to_bytes8(val)))) ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, off), H.W64(0, 8), False{}, True{}, False{}), True{}, hcan) :
      {XE.Step.of_write(XE.State{rs, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
         Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs1, m},
           XM.Mem.store_bytes.if(_, Vs0(bss, lo, hi), xb, nxt, H.W64(256, off), XW.U64.to_bytes8(val)))) ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Word(64n), Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len)), rip2, erip2) :
      {XE.Step.next{XE.State{XE.Regs.set_rip(rs, _), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{XE.Regs.set_rip(rs, rip2), XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(xb, H.W64(256, off), val), nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==})
  step_vs0.next(bss, lo, hi, m0, rs, xb, XE.Regs.set_rip(rs, rip2), St.Bytes.store64(xb, H.W64(256, off), val),
    nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, b0, rest, r, len,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, off)}}, XS.Op.reg{src}}, e15, cs, hc, hdec, heval)

# Split Stub.prologue (129B, 20 instructions) into 2 halves to keep type-checking fast
def Stub.pro_a() -> Bs():
  By.Puts([
    77, 137, 87, 80, 72, 141, 5, 106, 3, 0, 0, 73, 137, 71, 96, 72, 141, 5, 204, 3, 0, 0, 73, 137, 71, 104,
    73, 199, 7, 0, 32, 0, 0, 73, 199, 71, 8, 0, 30, 16, 0, 73, 199, 71, 16, 0, 32, 16, 0, 73, 199, 71, 24, 0, 32, 48, 0,
    73, 199, 71, 32, 0, 32, 16, 0
  ], Nil{})

def Stub.pro_b() -> Bs():
  By.Puts([
    73, 199, 71, 40, 0, 32, 48, 0, 73, 199, 71, 48, 0, 0, 17, 0,
    72, 184, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 71, 56, 73, 199, 71, 64, 17, 0, 0, 0, 73, 199, 71, 72, 1, 0, 0, 0,
    77, 141, 183, 0, 0, 16, 0, 190, 0, 8, 64, 0, 49, 255, 77, 139, 71, 80
  ], Nil{})

def stub_pro.split_eq() -> {Stub.prologue() == K.app(Word(8n), Stub.pro_a(), Stub.pro_b()) : Bs()}:
  {==}

# Steps 5..14: Stub.pro_a (10 steps: 0x4000c8 -> 0x400109)
def prologue.part2(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hc_a: Mc.CodeSpan(Stub.pro_a(), bss, lo, hi, m_ld, H.W64(0, 4194504))) ->
  XSt.Steps(10n,
    XE.State{
      XE.Regs{XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
        XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
        H.W64(0, 4194504), XW.Flags.init()},
      XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(m_ld, H.W64(256, 88), argc), XM.Mmap.start()},
      0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{
      XE.Regs{St.FlatGrow.va(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
        XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
        H.W64(0, 4194569), XW.Flags.init()},
      XM.Mem{Vs0(bss, lo, hi),
        St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(
        St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(m_ld,
          H.W64(256, 88), argc), H.W64(256, 80), H.W64(0, nu)), H.W64(256, 96), St.Grow.va()), H.W64(256, 104), St.FlatGrow.va()),
          H.W64(256, 0), H.W64(0, 8192)), H.W64(256, 8), H.W64(0, 1056256)), H.W64(256, 16), H.W64(0, 1056768)),
          H.W64(256, 24), H.W64(0, 3153920)), H.W64(256, 32), H.W64(0, 1056768)),
        XM.Mmap.start()},
      0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +fl = XW.Flags.init()
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +a8: K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})) = ({==}, ({==}, {==}))
  +m1 = St.Bytes.store64(m_ld, H.W64(256, 88), argc)
  +m2 = St.Bytes.store64(m1, H.W64(256, 80), H.W64(0, nu))
  +m3 = St.Bytes.store64(m2, H.W64(256, 96), St.Grow.va())
  +m4 = St.Bytes.store64(m3, H.W64(256, 104), St.FlatGrow.va())
  +m5 = St.Bytes.store64(m4, H.W64(256, 0), H.W64(0, 8192))
  +m6 = St.Bytes.store64(m5, H.W64(256, 8), H.W64(0, 1056256))
  +m7 = St.Bytes.store64(m6, H.W64(256, 16), H.W64(0, 1056768))
  +m8 = St.Bytes.store64(m7, H.W64(256, 24), H.W64(0, 3153920))
  +m9 = St.Bytes.store64(m8, H.W64(256, 32), H.W64(0, 1056768))
  +cs1 = Iv.code_same.store64.aligned(m_ld, m_ld, H.W64(256, 88), argc, St.code_same.refl(m_ld), a8, {==})
  +cs2 = Iv.code_same.store64.aligned(m1, m_ld, H.W64(256, 80), H.W64(0, nu), cs1, a8, {==})
  +cs3 = Iv.code_same.store64.aligned(m2, m_ld, H.W64(256, 96), St.Grow.va(), cs2, a8, {==})
  +cs4 = Iv.code_same.store64.aligned(m3, m_ld, H.W64(256, 104), St.FlatGrow.va(), cs3, a8, {==})
  +cs5 = Iv.code_same.store64.aligned(m4, m_ld, H.W64(256, 0), H.W64(0, 8192), cs4, a8, {==})
  +cs6 = Iv.code_same.store64.aligned(m5, m_ld, H.W64(256, 8), H.W64(0, 1056256), cs5, a8, {==})
  +cs7 = Iv.code_same.store64.aligned(m6, m_ld, H.W64(256, 16), H.W64(0, 1056768), cs6, a8, {==})
  +cs8 = Iv.code_same.store64.aligned(m7, m_ld, H.W64(256, 24), H.W64(0, 3153920), cs7, a8, {==})
  +r0: XE.Regs = XE.Regs{z, z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194504), fl}
  +r1 = XE.Regs.set_rip(r0, H.W64(0, 4194508))
  +r2: XE.Regs = XE.Regs{St.Grow.va(), z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194515), fl}
  +r3 = XE.Regs.set_rip(r2, H.W64(0, 4194519))
  +r4: XE.Regs = XE.Regs{St.FlatGrow.va(), z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194526), fl}
  +r5 = XE.Regs.set_rip(r4, H.W64(0, 4194530))
  +r6 = XE.Regs.set_rip(r5, H.W64(0, 4194537))
  +r7 = XE.Regs.set_rip(r6, H.W64(0, 4194545))
  +r8 = XE.Regs.set_rip(r7, H.W64(0, 4194553))
  +r9 = XE.Regs.set_rip(r8, H.W64(0, 4194561))
  +r10 = XE.Regs.set_rip(r9, H.W64(0, 4194569))
  +b0 = By.Puts([77, 137, 87, 80], Nil{})
  +b1 = By.Puts([72, 141, 5, 106, 3, 0, 0], Nil{})
  +b2 = By.Puts([73, 137, 71, 96], Nil{})
  +b3 = By.Puts([72, 141, 5, 204, 3, 0, 0], Nil{})
  +b4 = By.Puts([73, 137, 71, 104], Nil{})
  +b5 = By.Puts([73, 199, 7, 0, 32, 0, 0], Nil{})
  +b6 = By.Puts([73, 199, 71, 8, 0, 30, 16, 0], Nil{})
  +b7 = By.Puts([73, 199, 71, 16, 0, 32, 16, 0], Nil{})
  +b8 = By.Puts([73, 199, 71, 24, 0, 32, 48, 0], Nil{})
  +b9 = By.Puts([73, 199, 71, 32, 0, 32, 16, 0], Nil{})
  +t8 = b9
  +t7 = K.app(Word(8n), b8, t8)
  +t6 = K.app(Word(8n), b7, t7)
  +t5 = K.app(Word(8n), b6, t6)
  +t4 = K.app(Word(8n), b5, t5)
  +t3 = K.app(Word(8n), b4, t4)
  +t2 = K.app(Word(8n), b3, t3)
  +t1 = K.app(Word(8n), b2, t2)
  +t0 = K.app(Word(8n), b1, t1)
  +h0 = cs.l(b0, t0, bss, lo, hi, m_ld, H.W64(0, 4194504), hc_a)
  +c1 = cs.r(b0, t0, bss, lo, hi, m_ld, H.W64(0, 4194504), H.W64(0, 4194508), {==}, hc_a)
  +h1 = cs.l(b1, t1, bss, lo, hi, m_ld, H.W64(0, 4194508), c1)
  +c2 = cs.r(b1, t1, bss, lo, hi, m_ld, H.W64(0, 4194508), H.W64(0, 4194515), {==}, c1)
  +h2 = cs.l(b2, t2, bss, lo, hi, m_ld, H.W64(0, 4194515), c2)
  +c3 = cs.r(b2, t2, bss, lo, hi, m_ld, H.W64(0, 4194515), H.W64(0, 4194519), {==}, c2)
  +h3 = cs.l(b3, t3, bss, lo, hi, m_ld, H.W64(0, 4194519), c3)
  +c4 = cs.r(b3, t3, bss, lo, hi, m_ld, H.W64(0, 4194519), H.W64(0, 4194526), {==}, c3)
  +h4 = cs.l(b4, t4, bss, lo, hi, m_ld, H.W64(0, 4194526), c4)
  +c5 = cs.r(b4, t4, bss, lo, hi, m_ld, H.W64(0, 4194526), H.W64(0, 4194530), {==}, c4)
  +h5 = cs.l(b5, t5, bss, lo, hi, m_ld, H.W64(0, 4194530), c5)
  +c6 = cs.r(b5, t5, bss, lo, hi, m_ld, H.W64(0, 4194530), H.W64(0, 4194537), {==}, c5)
  +h6 = cs.l(b6, t6, bss, lo, hi, m_ld, H.W64(0, 4194537), c6)
  +c7 = cs.r(b6, t6, bss, lo, hi, m_ld, H.W64(0, 4194537), H.W64(0, 4194545), {==}, c6)
  +h7 = cs.l(b7, t7, bss, lo, hi, m_ld, H.W64(0, 4194545), c7)
  +c8 = cs.r(b7, t7, bss, lo, hi, m_ld, H.W64(0, 4194545), H.W64(0, 4194553), {==}, c7)
  +h8 = cs.l(b8, t8, bss, lo, hi, m_ld, H.W64(0, 4194553), c8)
  +h9 = cs.r(b8, t8, bss, lo, hi, m_ld, H.W64(0, 4194553), H.W64(0, 4194561), {==}, c8)
  +s0 = step_vs0.store_reg(bss, lo, hi, m_ld, r0, m1, 10, 80, H.W64(0, nu), H.W64(0, 4194508), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(77), By.Puts([137, 87, 80], Nil{}), 11n, 4n, {==}, {==}, {==}, {==}, {==}, {==}, hbss, cs1, h0, +t => {==})
  +s1 = step_vs0.next(bss, lo, hi, m_ld, r1, m2, r2, m2, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([141, 5, 106, 3, 0, 0], Nil{}), 8n, 7n,
    XS.Instr.lea{0, XS.Ea.rip{H.W64(0, 874)}}, {==}, cs2, h1, +t => {==}, {==})
  +s2 = step_vs0.store_reg(bss, lo, hi, m_ld, r2, m2, 0, 96, St.Grow.va(), H.W64(0, 4194519), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 71, 96], Nil{}), 11n, 4n, {==}, {==}, {==}, {==}, {==}, {==}, hbss, cs2, h2, +t => {==})
  +s3 = step_vs0.next(bss, lo, hi, m_ld, r3, m3, r4, m3, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([141, 5, 204, 3, 0, 0], Nil{}), 8n, 7n,
    XS.Instr.lea{0, XS.Ea.rip{H.W64(0, 972)}}, {==}, cs3, h3, +t => {==}, {==})
  +s4 = step_vs0.store_reg(bss, lo, hi, m_ld, r4, m3, 0, 104, St.FlatGrow.va(), H.W64(0, 4194530), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 71, 104], Nil{}), 11n, 4n, {==}, {==}, {==}, {==}, {==}, {==}, hbss, cs3, h4, +t => {==})
  +s5 = step_vs0.store_imm(bss, lo, hi, m_ld, r5, m4, 0, H.W64(0, 8192), H.W64(0, 4194537), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 7, 0, 32, 0, 0], Nil{}), 8n, 7n, {==}, {==}, {==}, {==}, {==}, hbss, cs4, h5, +t => {==})
  +s6 = step_vs0.store_imm(bss, lo, hi, m_ld, r6, m5, 8, H.W64(0, 1056256), H.W64(0, 4194545), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 8, 0, 30, 16, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs5, h6, +t => {==})
  +s7 = step_vs0.store_imm(bss, lo, hi, m_ld, r7, m6, 16, H.W64(0, 1056768), H.W64(0, 4194553), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 16, 0, 32, 16, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs6, h7, +t => {==})
  +s8 = step_vs0.store_imm(bss, lo, hi, m_ld, r8, m7, 24, H.W64(0, 3153920), H.W64(0, 4194561), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 24, 0, 32, 48, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs7, h8, +t => {==})
  +s9 = step_vs0.store_imm(bss, lo, hi, m_ld, r9, m8, 32, H.W64(0, 1056768), H.W64(0, 4194569), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 32, 0, 32, 16, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs8, h9, +t => {==})
  +q0: XE.State = XE.State{r0, XM.Mem{Vs0(bss, lo, hi), m1, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{r1, XM.Mem{Vs0(bss, lo, hi), m2, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{r2, XM.Mem{Vs0(bss, lo, hi), m2, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{r3, XM.Mem{Vs0(bss, lo, hi), m3, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q4: XE.State = XE.State{r4, XM.Mem{Vs0(bss, lo, hi), m3, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q5: XE.State = XE.State{r5, XM.Mem{Vs0(bss, lo, hi), m4, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q6: XE.State = XE.State{r6, XM.Mem{Vs0(bss, lo, hi), m5, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q7: XE.State = XE.State{r7, XM.Mem{Vs0(bss, lo, hi), m6, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q8: XE.State = XE.State{r8, XM.Mem{Vs0(bss, lo, hi), m7, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q9: XE.State = XE.State{r9, XM.Mem{Vs0(bss, lo, hi), m8, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q10: XE.State = XE.State{r10, XM.Mem{Vs0(bss, lo, hi), m9, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  XSt.steps.trans(1n, 9n, q0, q1, q10, s0,
  XSt.steps.trans(1n, 8n, q1, q2, q10, s1,
  XSt.steps.trans(1n, 7n, q2, q3, q10, s2,
  XSt.steps.trans(1n, 6n, q3, q4, q10, s3,
  XSt.steps.trans(1n, 5n, q4, q5, q10, s4,
  XSt.steps.trans(1n, 4n, q5, q6, q10, s5,
  XSt.steps.trans(1n, 3n, q6, q7, q10, s6,
  XSt.steps.trans(1n, 2n, q7, q8, q10, s7,
  XSt.steps.trans(1n, 1n, q8, q9, q10, s8, s9)))))))))

# Steps 15..24: Stub.pro_b (10 steps: 0x400109 -> 0x400149)
def prologue.part3(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hc_b: Mc.CodeSpan(Stub.pro_b(), bss, lo, hi, m_ld, H.W64(0, 4194569))) ->
  XSt.Steps(10n,
    XE.State{
      XE.Regs{St.FlatGrow.va(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
        XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
        H.W64(0, 4194569), XW.Flags.init()},
      XM.Mem{Vs0(bss, lo, hi),
        St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(
        St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(m_ld,
          H.W64(256, 88), argc), H.W64(256, 80), H.W64(0, nu)), H.W64(256, 96), St.Grow.va()), H.W64(256, 104), St.FlatGrow.va()),
          H.W64(256, 0), H.W64(0, 8192)), H.W64(256, 8), H.W64(0, 1056256)), H.W64(256, 16), H.W64(0, 1056768)),
          H.W64(256, 24), H.W64(0, 3153920)), H.W64(256, 32), H.W64(0, 1056768)),
        XM.Mmap.start()},
      0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Prologue.rs(nu, argc), XM.Mem{Vs0(bss, lo, hi), Prologue.xb(m_ld, nu, argc), XM.Mmap.start()},
      0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +fl = XW.Flags.init()
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +a8: K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})) = ({==}, ({==}, {==}))
  +m9 = St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(
    St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(m_ld,
      H.W64(256, 88), argc), H.W64(256, 80), H.W64(0, nu)), H.W64(256, 96), St.Grow.va()), H.W64(256, 104), St.FlatGrow.va()),
      H.W64(256, 0), H.W64(0, 8192)), H.W64(256, 8), H.W64(0, 1056256)), H.W64(256, 16), H.W64(0, 1056768)),
      H.W64(256, 24), H.W64(0, 3153920)), H.W64(256, 32), H.W64(0, 1056768))
  +m10 = St.Bytes.store64(m9, H.W64(256, 40), H.W64(0, 3153920))
  +m11 = St.Bytes.store64(m10, H.W64(256, 48), H.W64(0, 1114112))
  +m12 = St.Bytes.store64(m11, H.W64(256, 56), H.W64(256, 0))
  +m13 = St.Bytes.store64(m12, H.W64(256, 64), H.W64(0, 17))
  +m14 = St.Bytes.store64(m13, H.W64(256, 72), H.W64(0, 1))
  +cs9 = apply_data.code_same(
    [DW{88, argc}, DW{80, H.W64(0, nu)}, DW{96, St.Grow.va()}, DW{104, St.FlatGrow.va()},
     DW{0, H.W64(0, 8192)}, DW{8, H.W64(0, 1056256)}, DW{16, H.W64(0, 1056768)}, DW{24, H.W64(0, 3153920)}, DW{32, H.W64(0, 1056768)}],
    m_ld, m_ld, St.code_same.refl(m_ld), (a8, (a8, (a8, (a8, (a8, (a8, (a8, (a8, (a8, Unit{}))))))))))
  +cs10 = Iv.code_same.store64.aligned(m9, m_ld, H.W64(256, 40), H.W64(0, 3153920), cs9, a8, {==})
  +cs11 = Iv.code_same.store64.aligned(m10, m_ld, H.W64(256, 48), H.W64(0, 1114112), cs10, a8, {==})
  +cs12 = Iv.code_same.store64.aligned(m11, m_ld, H.W64(256, 56), H.W64(256, 0), cs11, a8, {==})
  +cs13 = Iv.code_same.store64.aligned(m12, m_ld, H.W64(256, 64), H.W64(0, 17), cs12, a8, {==})
  +cs14 = Iv.code_same.store64.aligned(m13, m_ld, H.W64(256, 72), H.W64(0, 1), cs13, a8, {==})
  +r0: XE.Regs = XE.Regs{St.FlatGrow.va(), z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194569), fl}
  +r1 = XE.Regs.set_rip(r0, H.W64(0, 4194577))
  +r2 = XE.Regs.set_rip(r1, H.W64(0, 4194585))
  +r3: XE.Regs = XE.Regs{St.Data.va(), z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, z, St.Data.va(), H.W64(0, 4194595), fl}
  +r4 = XE.Regs.set_rip(r3, H.W64(0, 4194599))
  +r5 = XE.Regs.set_rip(r4, H.W64(0, 4194607))
  +r6 = XE.Regs.set_rip(r5, H.W64(0, 4194615))
  +r7: XE.Regs = XE.Regs{St.Data.va(), z, z, argc, rsp, z, z, z, z, z, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194622), fl}
  +r8: XE.Regs = XE.Regs{St.Data.va(), z, z, argc, rsp, z, St.Slots.va(), z, z, z, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194627), fl}
  +r9: XE.Regs = XE.Regs{St.Data.va(), z, z, argc, rsp, z, St.Slots.va(), z, z, z, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194629), flz}
  +r10 = Prologue.rs(nu, argc)
  +b0 = By.Puts([73, 199, 71, 40, 0, 32, 48, 0], Nil{})
  +b1 = By.Puts([73, 199, 71, 48, 0, 0, 17, 0], Nil{})
  +b2 = By.Puts([72, 184, 0, 0, 0, 0, 0, 1, 0, 0], Nil{})
  +b3 = By.Puts([73, 137, 71, 56], Nil{})
  +b4 = By.Puts([73, 199, 71, 64, 17, 0, 0, 0], Nil{})
  +b5 = By.Puts([73, 199, 71, 72, 1, 0, 0, 0], Nil{})
  +b6 = By.Puts([77, 141, 183, 0, 0, 16, 0], Nil{})
  +b7 = By.Puts([190, 0, 8, 64, 0], Nil{})
  +b8 = By.Puts([49, 255], Nil{})
  +b9 = By.Puts([77, 139, 71, 80], Nil{})
  +t8 = b9
  +t7 = K.app(Word(8n), b8, t8)
  +t6 = K.app(Word(8n), b7, t7)
  +t5 = K.app(Word(8n), b6, t6)
  +t4 = K.app(Word(8n), b5, t5)
  +t3 = K.app(Word(8n), b4, t4)
  +t2 = K.app(Word(8n), b3, t3)
  +t1 = K.app(Word(8n), b2, t2)
  +t0 = K.app(Word(8n), b1, t1)
  +h0 = cs.l(b0, t0, bss, lo, hi, m_ld, H.W64(0, 4194569), hc_b)
  +c1 = cs.r(b0, t0, bss, lo, hi, m_ld, H.W64(0, 4194569), H.W64(0, 4194577), {==}, hc_b)
  +h1 = cs.l(b1, t1, bss, lo, hi, m_ld, H.W64(0, 4194577), c1)
  +c2 = cs.r(b1, t1, bss, lo, hi, m_ld, H.W64(0, 4194577), H.W64(0, 4194585), {==}, c1)
  +h2 = cs.l(b2, t2, bss, lo, hi, m_ld, H.W64(0, 4194585), c2)
  +c3 = cs.r(b2, t2, bss, lo, hi, m_ld, H.W64(0, 4194585), H.W64(0, 4194595), {==}, c2)
  +h3 = cs.l(b3, t3, bss, lo, hi, m_ld, H.W64(0, 4194595), c3)
  +c4 = cs.r(b3, t3, bss, lo, hi, m_ld, H.W64(0, 4194595), H.W64(0, 4194599), {==}, c3)
  +h4 = cs.l(b4, t4, bss, lo, hi, m_ld, H.W64(0, 4194599), c4)
  +c5 = cs.r(b4, t4, bss, lo, hi, m_ld, H.W64(0, 4194599), H.W64(0, 4194607), {==}, c4)
  +h5 = cs.l(b5, t5, bss, lo, hi, m_ld, H.W64(0, 4194607), c5)
  +c6 = cs.r(b5, t5, bss, lo, hi, m_ld, H.W64(0, 4194607), H.W64(0, 4194615), {==}, c5)
  +h6 = cs.l(b6, t6, bss, lo, hi, m_ld, H.W64(0, 4194615), c6)
  +c7 = cs.r(b6, t6, bss, lo, hi, m_ld, H.W64(0, 4194615), H.W64(0, 4194622), {==}, c6)
  +h7 = cs.l(b7, t7, bss, lo, hi, m_ld, H.W64(0, 4194622), c7)
  +c8 = cs.r(b7, t7, bss, lo, hi, m_ld, H.W64(0, 4194622), H.W64(0, 4194627), {==}, c7)
  +h8 = cs.l(b8, t8, bss, lo, hi, m_ld, H.W64(0, 4194627), c8)
  +h9 = cs.r(b8, t8, bss, lo, hi, m_ld, H.W64(0, 4194627), H.W64(0, 4194629), {==}, c8)
  +s0 = step_vs0.store_imm(bss, lo, hi, m_ld, r0, m9, 40, H.W64(0, 3153920), H.W64(0, 4194577), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 40, 0, 32, 48, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs9, h0, +t => {==})
  +s1 = step_vs0.store_imm(bss, lo, hi, m_ld, r1, m10, 48, H.W64(0, 1114112), H.W64(0, 4194585), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 48, 0, 0, 17, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs10, h1, +t => {==})
  +s2 = step_vs0.next(bss, lo, hi, m_ld, r2, m11, r3, m11, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([184, 0, 0, 0, 0, 0, 1, 0, 0], Nil{}), 5n, 10n,
    XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{0}, St.Data.va()}, {==}, cs11, h2, +t => {==}, {==})
  +s3 = step_vs0.store_reg(bss, lo, hi, m_ld, r3, m11, 0, 56, St.Data.va(), H.W64(0, 4194599), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 71, 56], Nil{}), 11n, 4n, {==}, {==}, {==}, {==}, {==}, {==}, hbss, cs11, h3, +t => {==})
  +s4 = step_vs0.store_imm(bss, lo, hi, m_ld, r4, m12, 64, H.W64(0, 17), H.W64(0, 4194607), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 64, 17, 0, 0, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs12, h4, +t => {==})
  +s5 = step_vs0.store_imm(bss, lo, hi, m_ld, r5, m13, 72, H.W64(0, 1), H.W64(0, 4194615), nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 71, 72, 1, 0, 0, 0], Nil{}), 7n, 8n, {==}, {==}, {==}, {==}, {==}, hbss, cs13, h5, +t => {==})
  +s6 = step_vs0.next(bss, lo, hi, m_ld, r6, m14, r7, m14, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(77), By.Puts([141, 183, 0, 0, 16, 0], Nil{}), 8n, 7n,
    XS.Instr.lea{14, XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, 1048576)}}, {==}, cs14, h6, +t => {==}, {==})
  +s7 = step_vs0.next(bss, lo, hi, m_ld, r7, m14, r8, m14, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(190), By.Puts([0, 8, 64, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{6}, St.Slots.va()}, {==}, cs14, h7, +t => {==}, {==})
  +s8 = step_vs0.next(bss, lo, hi, m_ld, r8, m14, r9, m14, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(49), By.Puts([255], Nil{}), 13n, 2n,
    XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs14, h8, +t => {==}, {==})
  +hcan80 = vs0.can.data_slot(bss, lo, hi, 80, True{}, False{}, {==}, {==}, hbss)
  +e80 = glob_rel.get80(m14, InW.Gls.values(Mp.Regs(Md.Regs.start(Rt.Layout.main()))), H.W64(0, 17), H.W64(0, 1), nu, argc, prologue.glob_rel(m_ld, nu, argc))
  +s9 = step_vs0.next(bss, lo, hi, m_ld, r9, m14, r10, m14, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(77), By.Puts([139, 71, 80], Nil{}), 11n, 4n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{8}, XS.Op.mem{XS.Ea.mem{Some{15}, None{}, 1, H.W64(0, 80)}}}, {==}, cs14, h9, +t => {==},
    (%Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, 80), H.W64(0, 8), True{}, False{}, False{}), True{}, hcan80) :
      {XE.Exec.mov.of(XE.State{r9, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(r9, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), m14, nxt}, XS.Width.w64{}, XS.Op.reg{8},
         XM.Mem.load_u64.if(_, m14, H.W64(256, 80))) ==
       XE.Step.next{XE.State{r10, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Word(64n), St.Bytes.load64(m14, H.W64(256, 80)), H.W64(0, nu), e80) :
      {XE.Step.next{XE.State{XE.Regs{St.Data.va(), z, z, argc, rsp, z, St.Slots.va(), z, _, z, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194633), flz},
         XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{r10, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +q0: XE.State = XE.State{r0, XM.Mem{Vs0(bss, lo, hi), m9, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{r1, XM.Mem{Vs0(bss, lo, hi), m10, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{r2, XM.Mem{Vs0(bss, lo, hi), m11, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{r3, XM.Mem{Vs0(bss, lo, hi), m11, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q4: XE.State = XE.State{r4, XM.Mem{Vs0(bss, lo, hi), m12, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q5: XE.State = XE.State{r5, XM.Mem{Vs0(bss, lo, hi), m13, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q6: XE.State = XE.State{r6, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q7: XE.State = XE.State{r7, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q8: XE.State = XE.State{r8, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q9: XE.State = XE.State{r9, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q10: XE.State = XE.State{r10, XM.Mem{Vs0(bss, lo, hi), m14, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  XSt.steps.trans(1n, 9n, q0, q1, q10, s0,
  XSt.steps.trans(1n, 8n, q1, q2, q10, s1,
  XSt.steps.trans(1n, 7n, q2, q3, q10, s2,
  XSt.steps.trans(1n, 6n, q3, q4, q10, s3,
  XSt.steps.trans(1n, 5n, q4, q5, q10, s4,
  XSt.steps.trans(1n, 4n, q5, q6, q10, s5,
  XSt.steps.trans(1n, 3n, q6, q7, q10, s6,
  XSt.steps.trans(1n, 2n, q7, q8, q10, s7,
  XSt.steps.trans(1n, 1n, q8, q9, q10, s8, s9)))))))))

# Full 24-step _start prologue: 0x4000b0 -> 0x400149
def prologue.steps(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hbss: {U32.is_le(1048576, bss) == True{} : Bool},
  +hargc: {St.Bytes.load64(m_ld, XEl.Stack.rsp()) == argc : Word(64n)},
  +hc_pre18: Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m_ld, H.W64(0, 4194480)),
  +hc_mov: Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m_ld, H.W64(0, 4194498)),
  +hc_pro: Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m_ld, H.W64(0, 4194504))) ->
  XSt.Steps(24n,
    XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), XM.Mem{Vs0(bss, lo, hi), m_ld, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Prologue.rs(nu, argc), XM.Mem{Vs0(bss, lo, hi), Prologue.xb(m_ld, nu, argc), XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +hc_ab: Mc.CodeSpan(K.app(Word(8n), Stub.pro_a(), Stub.pro_b()), bss, lo, hi, m_ld, H.W64(0, 4194504)) =
    (%stub_pro.split_eq() : Mc.CodeSpan(_, bss, lo, hi, m_ld, H.W64(0, 4194504)); hc_pro)
  +hc_a = cs.l(Stub.pro_a(), Stub.pro_b(), bss, lo, hi, m_ld, H.W64(0, 4194504), hc_ab)
  +hc_b = cs.r(Stub.pro_a(), Stub.pro_b(), bss, lo, hi, m_ld, H.W64(0, 4194504), H.W64(0, 4194569), {==}, hc_ab)
  +p1 = prologue.part1(nu, argc, bss, lo, hi, m_ld, pages, grows, calls, bits, stdin, stdout, mode, hbss, hargc, hc_pre18, hc_mov)
  +p2 = prologue.part2(nu, argc, bss, lo, hi, m_ld, pages, grows, calls, bits, stdin, stdout, mode, hbss, hc_a)
  +p3 = prologue.part3(nu, argc, bss, lo, hi, m_ld, pages, grows, calls, bits, stdin, stdout, mode, hbss, hc_b)
  +s0: XE.State = XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), XM.Mem{Vs0(bss, lo, hi), m_ld, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s1: XE.State = XE.State{
    XE.Regs{XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
      XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
      H.W64(0, 4194504), XW.Flags.init()},
    XM.Mem{Vs0(bss, lo, hi), St.Bytes.store64(m_ld, H.W64(256, 88), argc), XM.Mmap.start()},
    0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s2: XE.State = XE.State{
    XE.Regs{St.FlatGrow.va(), XW.U64.zero(), XW.U64.zero(), argc, XEl.Stack.rsp(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(),
      XW.U64.zero(), XW.U64.zero(), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.Data.va(),
      H.W64(0, 4194569), XW.Flags.init()},
    XM.Mem{Vs0(bss, lo, hi),
      St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(
      St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(St.Bytes.store64(m_ld,
        H.W64(256, 88), argc), H.W64(256, 80), H.W64(0, nu)), H.W64(256, 96), St.Grow.va()), H.W64(256, 104), St.FlatGrow.va()),
        H.W64(256, 0), H.W64(0, 8192)), H.W64(256, 8), H.W64(0, 1056256)), H.W64(256, 16), H.W64(0, 1056768)),
        H.W64(256, 24), H.W64(0, 3153920)), H.W64(256, 32), H.W64(0, 1056768)),
      XM.Mmap.start()},
    0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s3: XE.State = XE.State{Prologue.rs(nu, argc), XM.Mem{Vs0(bss, lo, hi), Prologue.xb(m_ld, nu, argc), XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  XSt.steps.trans(4n, 20n, s0, s1, s3, p1, XSt.steps.trans(10n, 10n, s1, s2, s3, p2, p3))


# ---------------------------------------------------------------------------
# 4. .Lfn_loop (0x400149..0x400171): populate FnTab & Wd.SlotsAt
# ---------------------------------------------------------------------------

# Reading 4 or 8 bytes from a CodeSpan in Vs0
def bool.and_true_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _: {==}
    case False{} h0: h0

def bool.and_true_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} h0: h0
    case False{} h0: K.ff({b == True{} : Bool}, h0)

def CodeVma.vend(+lo: U32, +hi: U32) -> Word(64n):
  Word.add(64n, El.Code.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Code.va()))

def code_vma.covers_one.hcov(+bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  +h: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}:
  Equal.trans(Bool,
    XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
    XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
    True{},
    Equal.sym(Bool,
      XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
      XM.Vma.covers(El.Code.vma(lo, hi), a, XW.U64.one(), False{}, False{}, True{}),
      XMm.vmas.can.exec(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi, a)), h)

def code_vma.covers_one.ge1(+bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  +h: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XW.U64.ge_u(Word.add(64n, a, XW.U64.one()), a) == True{} : Bool}:
  +hcov = code_vma.covers_one.hcov(bss, lo, hi, a, h)
  bool.and_true_l(XW.U64.ge_u(Word.add(64n, a, XW.U64.one()), a),
    Bool.and(XW.U64.ge_u(a, El.Code.va()), XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi))), hcov)

def code_vma.covers_one.ge_base(+bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  +h: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XW.U64.ge_u(a, El.Code.va()) == True{} : Bool}:
  +hcov = code_vma.covers_one.hcov(bss, lo, hi, a, h)
  +h2 = bool.and_true_r(XW.U64.ge_u(Word.add(64n, a, XW.U64.one()), a),
    Bool.and(XW.U64.ge_u(a, El.Code.va()), XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi))), hcov)
  bool.and_true_l(XW.U64.ge_u(a, El.Code.va()),
    XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi)), h2)

def code_vma.covers_one.le_end(+bss: U32, +lo: U32, +hi: U32, +a: Word(64n),
  +h: {XM.Vmas.can(XMm.Vmas.of(None{}, XW.U64.zero(), XW.U64.zero(), bss, lo, hi), a, XW.U64.one(), False{}, False{}, True{}) == True{} : Bool}) ->
  {XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi)) == True{} : Bool}:
  +hcov = code_vma.covers_one.hcov(bss, lo, hi, a, h)
  +h2 = bool.and_true_r(XW.U64.ge_u(Word.add(64n, a, XW.U64.one()), a),
    Bool.and(XW.U64.ge_u(a, El.Code.va()), XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi))), hcov)
  bool.and_true_r(XW.U64.ge_u(a, El.Code.va()),
    XW.U64.le_u(Word.add(64n, a, XW.U64.one()), CodeVma.vend(lo, hi)), h2)

def u64.ge.to_le(+a: Word(64n), +b: Word(64n), h: {XW.U64.ge_u(a, b) == True{} : Bool}) ->
  {XW.U64.le_u(b, a) == True{} : Bool}:
  Equal.trans(Bool, XW.U64.le_u(b, a), XW.U64.ge_u(a, b), True{},
    Equal.trans(Bool, Cmp.is_le(Word.cmp(64n, b, a)), Cmp.is_ge(XMm.cmp.flip(Word.cmp(64n, b, a))), Cmp.is_ge(Word.cmp(64n, a, b)),
      Equal.sym(Bool, Cmp.is_ge(XMm.cmp.flip(Word.cmp(64n, b, a))), Cmp.is_le(Word.cmp(64n, b, a)), XMm.cmp.is_ge.flip(Word.cmp(64n, b, a))),
      Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), XMm.cmp.flip(Word.cmp(64n, b, a)), Word.cmp(64n, a, b),
        Equal.sym(Cmp, Word.cmp(64n, a, b), XMm.cmp.flip(Word.cmp(64n, b, a)), XMm.cmp.swap(64n, a, b)))), h)

def u64.le.to_ge(+a: Word(64n), +b: Word(64n), h: {XW.U64.le_u(a, b) == True{} : Bool}) ->
  {XW.U64.ge_u(b, a) == True{} : Bool}:
  Equal.trans(Bool, XW.U64.ge_u(b, a), XW.U64.le_u(a, b), True{},
    Equal.trans(Bool, Cmp.is_ge(Word.cmp(64n, b, a)), Cmp.is_ge(XMm.cmp.flip(Word.cmp(64n, a, b))), Cmp.is_le(Word.cmp(64n, a, b)),
      Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, b, a), XMm.cmp.flip(Word.cmp(64n, a, b)), XMm.cmp.swap(64n, b, a)),
      XMm.cmp.is_ge.flip(Word.cmp(64n, a, b))), h)

def u64.add.step(+a: Word(64n), +k: Nat) ->
  {Word.add(64n, Word.add(64n, a, XW.U64.from_nat(k)), XW.U64.one()) == Word.add(64n, a, XW.U64.from_nat(1n+k)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, a, XW.U64.from_nat(k)), XW.U64.one()),
    Word.add(64n, a, Word.add(64n, XW.U64.from_nat(k), XW.U64.one())),
    Word.add(64n, a, XW.U64.from_nat(1n+k)),
    XMm.add64.assoc(a, XW.U64.from_nat(k), XW.U64.one()),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, a, z),
      Word.add(64n, XW.U64.from_nat(k), XW.U64.one()), XW.U64.from_nat(1n+k),
      Equal.trans(Word(64n),
        Word.add(64n, XW.U64.from_nat(k), XW.U64.one()),
        Word.add(64n, XW.U64.one(), XW.U64.from_nat(k)),
        XW.U64.from_nat(1n+k),
        Ca.word.add.comm(64n, XW.U64.from_nat(k), XW.U64.one()),
        N.add(1n, k, 64n))))

def vs0.can.code_read(+bss: U32, +lo: U32, +hi: U32, +a: Word(64n), +sz: Word(64n),
  +hge_end: {XW.U64.ge_u(Word.add(64n, a, sz), a) == True{} : Bool},
  +hge_base: {XW.U64.ge_u(a, El.Code.va()) == True{} : Bool},
  +hle_vend: {XW.U64.le_u(Word.add(64n, a, sz), CodeVma.vend(lo, hi)) == True{} : Bool}) ->
  {XM.Vmas.can(Vs0(bss, lo, hi), a, sz, True{}, False{}, False{}) == True{} : Bool}:
  +hcov: {XM.Vma.covers(El.Code.vma(lo, hi), a, sz, True{}, False{}, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, XW.U64.ge_u(Word.add(64n, a, sz), a), True{}, hge_end) :
      {Bool.and(True{}, Bool.and(_, Bool.and(XW.U64.ge_u(a, El.Code.va()), XW.U64.le_u(Word.add(64n, a, sz), CodeVma.vend(lo, hi))))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(a, El.Code.va()), True{}, hge_base) :
      {Bool.and(True{}, Bool.and(True{}, Bool.and(_, XW.U64.le_u(Word.add(64n, a, sz), CodeVma.vend(lo, hi))))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.le_u(Word.add(64n, a, sz), CodeVma.vend(lo, hi)), True{}, hle_vend) :
      {Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, _))) == True{} : Bool}; {==})
  Xm.vmas.can.tail(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, sz, True{}, False{}, False{},
    Xm.vmas.can.tail(El.Data.vma(bss), [El.Code.vma(lo, hi)], a, sz, True{}, False{}, False{},
      Xm.vmas.can.head(El.Code.vma(lo, hi), Nil{}, a, sz, True{}, False{}, False{}, hcov)))

def code_span.read4(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +xb: XM.Bytes, +a: Word(64n),
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan([b0, b1, b2, b3], bss, lo, hi, m0, a)) ->
  {XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, a) == Some{XW.U64.of_bytes4(b0, b1, b2, b3)} : Maybe<&2, Word(32n)>}:
  (+c0, (+g0, (+h0, (+c1, (+g1, (+h1, (+c2, (+g2, (+h2, (+c3, (+g3, (+h3, _)))))))))))) = hc
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +ge0 = code_vma.covers_one.ge1(bss, lo, hi, a, c0)
  +gb0 = code_vma.covers_one.ge_base(bss, lo, hi, a, c0)
  +ge1 = code_vma.covers_one.ge1(bss, lo, hi, a1, c1)
  +ge2 = code_vma.covers_one.ge1(bss, lo, hi, a2, c2)
  +ge3 = code_vma.covers_one.ge1(bss, lo, hi, a3, c3)
  +le3 = code_vma.covers_one.le_end(bss, lo, hi, a3, c3)
  +le04 = Iv.cmp.trans.le(64n, a, a1, a4, u64.ge.to_le(a1, a, ge0),
            Iv.cmp.trans.le(64n, a1, a2, a4, u64.ge.to_le(a2, a1, ge1),
              Iv.cmp.trans.le(64n, a2, a3, a4, u64.ge.to_le(a3, a2, ge2), u64.ge.to_le(a4, a3, ge3))))
  +ea2: {a2 == Word.add(64n, a, XW.U64.from_nat(2n)) : Word(64n)} = u64.add.step(a, 1n)
  +ea3: {a3 == Word.add(64n, a, XW.U64.from_nat(3n)) : Word(64n)} =
    Equal.trans(Word(64n), a3, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(2n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(3n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a2, Word.add(64n, a, XW.U64.from_nat(2n)), ea2),
      u64.add.step(a, 2n))
  +ea4: {a4 == Word.add(64n, a, H.W64(0, 4)) : Word(64n)} =
    Equal.trans(Word(64n), a4, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(3n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(4n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a3, Word.add(64n, a, XW.U64.from_nat(3n)), ea3),
      u64.add.step(a, 3n))
  +hcan: {XM.Vmas.can(Vs0(bss, lo, hi), a, H.W64(0, 4), True{}, False{}, False{}) == True{} : Bool} =
    vs0.can.code_read(bss, lo, hi, a, H.W64(0, 4),
      u64.le.to_ge(a, Word.add(64n, a, H.W64(0, 4)), (%ea4 : {XW.U64.le_u(a, _) == True{} : Bool}; le04)),
      gb0, (%ea4 : {XW.U64.le_u(_, CodeVma.vend(lo, hi)) == True{} : Bool}; le3))
  +eb0: {XM.Bytes.get(xb, a) == b0 : Word(8n)} = Equal.trans(Word(8n), XM.Bytes.get(xb, a), XM.Bytes.get(m0, a), b0, St.code_same.get(xb, m0, a, cs, h0), g0)
  +eb1: {XM.Bytes.get(xb, a1) == b1 : Word(8n)} = Equal.trans(Word(8n), XM.Bytes.get(xb, a1), XM.Bytes.get(m0, a1), b1, St.code_same.get(xb, m0, a1, cs, h1), g1)
  +eb2: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))) == b2 : Word(8n)} =
    (%ea2 : {XM.Bytes.get(xb, _) == b2 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a2), XM.Bytes.get(m0, a2), b2, St.code_same.get(xb, m0, a2, cs, h2), g2))
  +eb3: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))) == b3 : Word(8n)} =
    (%ea3 : {XM.Bytes.get(xb, _) == b3 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a3), XM.Bytes.get(m0, a3), b3, St.code_same.get(xb, m0, a3, cs, h3), g3))
  Equal.trans(Maybe<&2, Word(32n)>,
    XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, a),
    Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))))},
    Some{XW.U64.of_bytes4(b0, b1, b2, b3)},
    Xm.load_u32.ok(Vs0(bss, lo, hi), xb, XM.Mmap.start(), a, hcan),
    (%Equal.sym(Word(8n), XM.Bytes.get(xb, a), b0, eb0) : {Some{XW.U64.of_bytes4(_, XM.Bytes.get(xb, a1), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))))} == Some{XW.U64.of_bytes4(b0, b1, b2, b3)} : Maybe<&2, Word(32n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, a1), b1, eb1) : {Some{XW.U64.of_bytes4(b0, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))))} == Some{XW.U64.of_bytes4(b0, b1, b2, b3)} : Maybe<&2, Word(32n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), b2, eb2) : {Some{XW.U64.of_bytes4(b0, b1, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))))} == Some{XW.U64.of_bytes4(b0, b1, b2, b3)} : Maybe<&2, Word(32n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))), b3, eb3) : {Some{XW.U64.of_bytes4(b0, b1, b2, _)} == Some{XW.U64.of_bytes4(b0, b1, b2, b3)} : Maybe<&2, Word(32n)>}; {==}))

def code_span.read8(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +xb: XM.Bytes, +a: Word(64n),
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan([b0, b1, b2, b3, b4, b5, b6, b7], bss, lo, hi, m0, a)) ->
  {XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, a) == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>}:
  (+c0, (+g0, (+h0, (+c1, (+g1, (+h1, (+c2, (+g2, (+h2, (+c3, (+g3, (+h3,
  (+c4, (+g4, (+h4, (+c5, (+g5, (+h5, (+c6, (+g6, (+h6, (+c7, (+g7, (+h7, _)))))))))))))))))))))))) = hc
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +a8 = Word.add(64n, a7, XW.U64.one())
  +ge0 = code_vma.covers_one.ge1(bss, lo, hi, a, c0)
  +gb0 = code_vma.covers_one.ge_base(bss, lo, hi, a, c0)
  +ge1 = code_vma.covers_one.ge1(bss, lo, hi, a1, c1)
  +ge2 = code_vma.covers_one.ge1(bss, lo, hi, a2, c2)
  +ge3 = code_vma.covers_one.ge1(bss, lo, hi, a3, c3)
  +ge4 = code_vma.covers_one.ge1(bss, lo, hi, a4, c4)
  +ge5 = code_vma.covers_one.ge1(bss, lo, hi, a5, c5)
  +ge6 = code_vma.covers_one.ge1(bss, lo, hi, a6, c6)
  +ge7 = code_vma.covers_one.ge1(bss, lo, hi, a7, c7)
  +le7 = code_vma.covers_one.le_end(bss, lo, hi, a7, c7)
  +le08 = Iv.cmp.trans.le(64n, a, a1, a8, u64.ge.to_le(a1, a, ge0),
          Iv.cmp.trans.le(64n, a1, a2, a8, u64.ge.to_le(a2, a1, ge1),
          Iv.cmp.trans.le(64n, a2, a3, a8, u64.ge.to_le(a3, a2, ge2),
          Iv.cmp.trans.le(64n, a3, a4, a8, u64.ge.to_le(a4, a3, ge3),
          Iv.cmp.trans.le(64n, a4, a5, a8, u64.ge.to_le(a5, a4, ge4),
          Iv.cmp.trans.le(64n, a5, a6, a8, u64.ge.to_le(a6, a5, ge5),
          Iv.cmp.trans.le(64n, a6, a7, a8, u64.ge.to_le(a7, a6, ge6), u64.ge.to_le(a8, a7, ge7))))))))
  +ea2: {a2 == Word.add(64n, a, XW.U64.from_nat(2n)) : Word(64n)} = u64.add.step(a, 1n)
  +ea3: {a3 == Word.add(64n, a, XW.U64.from_nat(3n)) : Word(64n)} =
    Equal.trans(Word(64n), a3, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(2n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(3n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a2, Word.add(64n, a, XW.U64.from_nat(2n)), ea2), u64.add.step(a, 2n))
  +ea4: {a4 == Word.add(64n, a, XW.U64.from_nat(4n)) : Word(64n)} =
    Equal.trans(Word(64n), a4, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(3n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(4n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a3, Word.add(64n, a, XW.U64.from_nat(3n)), ea3), u64.add.step(a, 3n))
  +ea5: {a5 == Word.add(64n, a, XW.U64.from_nat(5n)) : Word(64n)} =
    Equal.trans(Word(64n), a5, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(4n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(5n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a4, Word.add(64n, a, XW.U64.from_nat(4n)), ea4), u64.add.step(a, 4n))
  +ea6: {a6 == Word.add(64n, a, XW.U64.from_nat(6n)) : Word(64n)} =
    Equal.trans(Word(64n), a6, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(5n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(6n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a5, Word.add(64n, a, XW.U64.from_nat(5n)), ea5), u64.add.step(a, 5n))
  +ea7: {a7 == Word.add(64n, a, XW.U64.from_nat(7n)) : Word(64n)} =
    Equal.trans(Word(64n), a7, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(6n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(7n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a6, Word.add(64n, a, XW.U64.from_nat(6n)), ea6), u64.add.step(a, 6n))
  +ea8: {a8 == Word.add(64n, a, H.W64(0, 8)) : Word(64n)} =
    Equal.trans(Word(64n), a8, Word.add(64n, Word.add(64n, a, XW.U64.from_nat(7n)), XW.U64.one()), Word.add(64n, a, XW.U64.from_nat(8n)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.one()), a7, Word.add(64n, a, XW.U64.from_nat(7n)), ea7), u64.add.step(a, 7n))
  +hcan: {XM.Vmas.can(Vs0(bss, lo, hi), a, H.W64(0, 8), True{}, False{}, False{}) == True{} : Bool} =
    vs0.can.code_read(bss, lo, hi, a, H.W64(0, 8),
      u64.le.to_ge(a, Word.add(64n, a, H.W64(0, 8)), (%ea8 : {XW.U64.le_u(a, _) == True{} : Bool}; le08)),
      gb0, (%ea8 : {XW.U64.le_u(_, CodeVma.vend(lo, hi)) == True{} : Bool}; le7))
  +eb0: {XM.Bytes.get(xb, a) == b0 : Word(8n)} = Equal.trans(Word(8n), XM.Bytes.get(xb, a), XM.Bytes.get(m0, a), b0, St.code_same.get(xb, m0, a, cs, h0), g0)
  +eb1: {XM.Bytes.get(xb, a1) == b1 : Word(8n)} = Equal.trans(Word(8n), XM.Bytes.get(xb, a1), XM.Bytes.get(m0, a1), b1, St.code_same.get(xb, m0, a1, cs, h1), g1)
  +eb2: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))) == b2 : Word(8n)} =
    (%ea2 : {XM.Bytes.get(xb, _) == b2 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a2), XM.Bytes.get(m0, a2), b2, St.code_same.get(xb, m0, a2, cs, h2), g2))
  +eb3: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))) == b3 : Word(8n)} =
    (%ea3 : {XM.Bytes.get(xb, _) == b3 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a3), XM.Bytes.get(m0, a3), b3, St.code_same.get(xb, m0, a3, cs, h3), g3))
  +eb4: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))) == b4 : Word(8n)} =
    (%ea4 : {XM.Bytes.get(xb, _) == b4 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a4), XM.Bytes.get(m0, a4), b4, St.code_same.get(xb, m0, a4, cs, h4), g4))
  +eb5: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))) == b5 : Word(8n)} =
    (%ea5 : {XM.Bytes.get(xb, _) == b5 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a5), XM.Bytes.get(m0, a5), b5, St.code_same.get(xb, m0, a5, cs, h5), g5))
  +eb6: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))) == b6 : Word(8n)} =
    (%ea6 : {XM.Bytes.get(xb, _) == b6 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a6), XM.Bytes.get(m0, a6), b6, St.code_same.get(xb, m0, a6, cs, h6), g6))
  +eb7: {XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))) == b7 : Word(8n)} =
    (%ea7 : {XM.Bytes.get(xb, _) == b7 : Word(8n)}; Equal.trans(Word(8n), XM.Bytes.get(xb, a7), XM.Bytes.get(m0, a7), b7, St.code_same.get(xb, m0, a7, cs, h7), g7))
  Equal.trans(Maybe<&2, Word(64n)>,
    XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, a),
    Some{XW.U64.of_bytes8(XM.Bytes.get(xb, a), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))),
      XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))},
    Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)},
    Xm.load_u64.ok(Vs0(bss, lo, hi), xb, XM.Mmap.start(), a, hcan),
    (%Equal.sym(Word(8n), XM.Bytes.get(xb, a), b0, eb0) : {Some{XW.U64.of_bytes8(_, XM.Bytes.get(xb, a1), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, a1), b1, eb1) : {Some{XW.U64.of_bytes8(b0, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(2n))), b2, eb2) : {Some{XW.U64.of_bytes8(b0, b1, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(3n))), b3, eb3) : {Some{XW.U64.of_bytes8(b0, b1, b2, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(4n))), b4, eb4) : {Some{XW.U64.of_bytes8(b0, b1, b2, b3, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(5n))), b5, eb5) : {Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(6n))), b6, eb6) : {Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, _, XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))))} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>};
     %Equal.sym(Word(8n), XM.Bytes.get(xb, Word.add(64n, a, XW.U64.from_nat(7n))), b7, eb7) : {Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, _)} == Some{XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)} : Maybe<&2, Word(64n)>}; {==}))

# Slot.piece structure (uniform across all 6 Sl.Slot constructors)
def slot_piece.eq(s: Sl.Slot, +n: Nu.Nums) ->
  {Lb.Slot.piece(s, n, Nil{}) ==
   Ob.Four(U32.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))),
     Ob.Four(Md.Nat.hi32(List.length(&2, Word(8n), Wd.Slot.code(s, n))),
       Ob.Four(Lb.Slot.t_out(s), Ob.Four(0, Wd.Slot.code(s, n))))) : Bs()}:
  match s:
    case Sl.Slot.empty{}: {==}
    case Sl.Slot.fun{_}: {==}
    case Sl.Slot.alloc{}: {==}
    case Sl.Slot.run{}: {==}
    case Sl.Slot.save{}: {==}
    case Sl.Slot.load{}: {==}

def slot_piece.len(+s: Sl.Slot, +n: Nu.Nums) ->
  {List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})) == Nat.add(16n, List.length(&2, Word(8n), Wd.Slot.code(s, n))) : Nat}:
  Equal.cong(Bs(), Nat, z => List.length(&2, Word(8n), z),
    Lb.Slot.piece(s, n, Nil{}),
    Ob.Four(U32.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))),
      Ob.Four(Md.Nat.hi32(List.length(&2, Word(8n), Wd.Slot.code(s, n))),
        Ob.Four(Lb.Slot.t_out(s), Ob.Four(0, Wd.Slot.code(s, n))))),
    slot_piece.eq(s, n))

def of_bytes8.two_four.go(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n),
  b4: Word(8n), b5: Word(8n), b6: Word(8n), b7: Word(8n)) ->
  {XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) ==
   W.cat(32n, 32n, XW.U64.of_bytes4(b0, b1, b2, b3), XW.U64.of_bytes4(b4, b5, b6, b7)) : Word(64n)}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def of_bytes8.two_four(+lo: U32, +hi: U32) ->
  {XW.U64.of_bytes8(
    Sd.Byte.from_u32(lo), Sd.Byte.from_u32(U32.shrn(lo, 8n)), Sd.Byte.from_u32(U32.shrn(lo, 16n)), Sd.Byte.from_u32(U32.shrn(lo, 24n)),
    Sd.Byte.from_u32(hi), Sd.Byte.from_u32(U32.shrn(hi, 8n)), Sd.Byte.from_u32(U32.shrn(hi, 16n)), Sd.Byte.from_u32(U32.shrn(hi, 24n))) ==
   H.W64(hi, lo) : Word(64n)}:
  +b_lo = XW.U64.of_bytes4(Sd.Byte.from_u32(lo), Sd.Byte.from_u32(U32.shrn(lo, 8n)), Sd.Byte.from_u32(U32.shrn(lo, 16n)), Sd.Byte.from_u32(U32.shrn(lo, 24n)))
  +b_hi = XW.U64.of_bytes4(Sd.Byte.from_u32(hi), Sd.Byte.from_u32(U32.shrn(hi, 8n)), Sd.Byte.from_u32(U32.shrn(hi, 16n)), Sd.Byte.from_u32(U32.shrn(hi, 24n)))
  Equal.trans(Word(64n),
    XW.U64.of_bytes8(
      Sd.Byte.from_u32(lo), Sd.Byte.from_u32(U32.shrn(lo, 8n)), Sd.Byte.from_u32(U32.shrn(lo, 16n)), Sd.Byte.from_u32(U32.shrn(lo, 24n)),
      Sd.Byte.from_u32(hi), Sd.Byte.from_u32(U32.shrn(hi, 8n)), Sd.Byte.from_u32(U32.shrn(hi, 16n)), Sd.Byte.from_u32(U32.shrn(hi, 24n))),
    W.cat(32n, 32n, b_lo, b_hi), H.W64(hi, lo),
    of_bytes8.two_four.go(
      Sd.Byte.from_u32(lo), Sd.Byte.from_u32(U32.shrn(lo, 8n)), Sd.Byte.from_u32(U32.shrn(lo, 16n)), Sd.Byte.from_u32(U32.shrn(lo, 24n)),
      Sd.Byte.from_u32(hi), Sd.Byte.from_u32(U32.shrn(hi, 8n)), Sd.Byte.from_u32(U32.shrn(hi, 16n)), Sd.Byte.from_u32(U32.shrn(hi, 24n))),
    (%Equal.sym(Word(32n), b_lo, H.bits(lo), Dc.of_bytes4.four(lo)) : {W.cat(32n, 32n, _, b_hi) == H.W64(hi, lo) : Word(64n)};
     Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, H.bits(lo), z), b_hi, H.bits(hi), Dc.of_bytes4.four(hi))))

def code_span.slot_rd8(+s: Sl.Slot, +n: Nu.Nums, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +xb: XM.Bytes, +va: Word(64n),
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Lb.Slot.piece(s, n, Nil{}), bss, lo, hi, m0, va)) ->
  {XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, va) ==
   Some{XW.U64.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n)))} : Maybe<&2, Word(64n)>}:
  +sz = List.length(&2, Word(8n), Wd.Slot.code(s, n))
  +slo = U32.from_nat(sz)
  +shi = Md.Nat.hi32(sz)
  +ty = Lb.Slot.t_out(s)
  +b_sz = Ob.Four(slo, Ob.Four(shi, Nil{}))
  +b_ty = Ob.Four(ty, Nil{})
  +b_z4 = Ob.Four(0, Nil{})
  +hc0: Mc.CodeSpan(K.app(Word(8n), b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n)))), bss, lo, hi, m0, va) =
    (%slot_piece.eq(s, n) : Mc.CodeSpan(_, bss, lo, hi, m0, va); hc)
  +hc_sz = cs.l(b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n))), bss, lo, hi, m0, va, hc0)
  +erd8 = code_span.read8(
    Sd.Byte.from_u32(slo), Sd.Byte.from_u32(U32.shrn(slo, 8n)), Sd.Byte.from_u32(U32.shrn(slo, 16n)), Sd.Byte.from_u32(U32.shrn(slo, 24n)),
    Sd.Byte.from_u32(shi), Sd.Byte.from_u32(U32.shrn(shi, 8n)), Sd.Byte.from_u32(U32.shrn(shi, 16n)), Sd.Byte.from_u32(U32.shrn(shi, 24n)),
    bss, lo, hi, m0, xb, va, cs, hc_sz)
  +e_sz: {XW.U64.of_bytes8(
    Sd.Byte.from_u32(slo), Sd.Byte.from_u32(U32.shrn(slo, 8n)), Sd.Byte.from_u32(U32.shrn(slo, 16n)), Sd.Byte.from_u32(U32.shrn(slo, 24n)),
    Sd.Byte.from_u32(shi), Sd.Byte.from_u32(U32.shrn(shi, 8n)), Sd.Byte.from_u32(U32.shrn(shi, 16n)), Sd.Byte.from_u32(U32.shrn(shi, 24n))) == XW.U64.from_nat(sz) : Word(64n)} =
    Equal.trans(Word(64n),
      XW.U64.of_bytes8(
        Sd.Byte.from_u32(slo), Sd.Byte.from_u32(U32.shrn(slo, 8n)), Sd.Byte.from_u32(U32.shrn(slo, 16n)), Sd.Byte.from_u32(U32.shrn(slo, 24n)),
        Sd.Byte.from_u32(shi), Sd.Byte.from_u32(U32.shrn(shi, 8n)), Sd.Byte.from_u32(U32.shrn(shi, 16n)), Sd.Byte.from_u32(U32.shrn(shi, 24n))),
      H.W64(shi, slo), XW.U64.from_nat(sz),
      of_bytes8.two_four(slo, shi), EN.hi32.cat(sz))
  Equal.trans(Maybe<&2, Word(64n)>,
    XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, va),
    Some{XW.U64.of_bytes8(
      Sd.Byte.from_u32(slo), Sd.Byte.from_u32(U32.shrn(slo, 8n)), Sd.Byte.from_u32(U32.shrn(slo, 16n)), Sd.Byte.from_u32(U32.shrn(slo, 24n)),
      Sd.Byte.from_u32(shi), Sd.Byte.from_u32(U32.shrn(shi, 8n)), Sd.Byte.from_u32(U32.shrn(shi, 16n)), Sd.Byte.from_u32(U32.shrn(shi, 24n)))},
    Some{XW.U64.from_nat(sz)},
    erd8, Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z},
      XW.U64.of_bytes8(
        Sd.Byte.from_u32(slo), Sd.Byte.from_u32(U32.shrn(slo, 8n)), Sd.Byte.from_u32(U32.shrn(slo, 16n)), Sd.Byte.from_u32(U32.shrn(slo, 24n)),
        Sd.Byte.from_u32(shi), Sd.Byte.from_u32(U32.shrn(shi, 8n)), Sd.Byte.from_u32(U32.shrn(shi, 16n)), Sd.Byte.from_u32(U32.shrn(shi, 24n))),
      XW.U64.from_nat(sz), e_sz))

def code_span.slot_rd4(+s: Sl.Slot, +n: Nu.Nums, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +xb: XM.Bytes, +va: Word(64n),
  +cs: St.CodeSame(xb, m0),
  +hc: Mc.CodeSpan(Lb.Slot.piece(s, n, Nil{}), bss, lo, hi, m0, va)) ->
  {XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, Word.add(64n, va, H.W64(0, 8))) ==
   Some{H.bits(Lb.Slot.t_out(s))} : Maybe<&2, Word(32n)>}:
  +sz = List.length(&2, Word(8n), Wd.Slot.code(s, n))
  +slo = U32.from_nat(sz)
  +shi = Md.Nat.hi32(sz)
  +ty = Lb.Slot.t_out(s)
  +b_sz = Ob.Four(slo, Ob.Four(shi, Nil{}))
  +b_ty = Ob.Four(ty, Nil{})
  +b_z4 = Ob.Four(0, Nil{})
  +hc0: Mc.CodeSpan(K.app(Word(8n), b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n)))), bss, lo, hi, m0, va) =
    (%slot_piece.eq(s, n) : Mc.CodeSpan(_, bss, lo, hi, m0, va); hc)
  +hc_r1 = cs.r(b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n))), bss, lo, hi, m0, va, Word.add(64n, va, H.W64(0, 8)), {==}, hc0)
  +hc_ty = cs.l(b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n)), bss, lo, hi, m0, Word.add(64n, va, H.W64(0, 8)), hc_r1)
  +erd4 = code_span.read4(
    Sd.Byte.from_u32(ty), Sd.Byte.from_u32(U32.shrn(ty, 8n)), Sd.Byte.from_u32(U32.shrn(ty, 16n)), Sd.Byte.from_u32(U32.shrn(ty, 24n)),
    bss, lo, hi, m0, xb, Word.add(64n, va, H.W64(0, 8)), cs, hc_ty)
  Equal.trans(Maybe<&2, Word(32n)>,
    XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, Word.add(64n, va, H.W64(0, 8))),
    Some{XW.U64.of_bytes4(Sd.Byte.from_u32(ty), Sd.Byte.from_u32(U32.shrn(ty, 8n)), Sd.Byte.from_u32(U32.shrn(ty, 16n)), Sd.Byte.from_u32(U32.shrn(ty, 24n)))},
    Some{H.bits(ty)},
    erd4, Equal.cong(Word(32n), Maybe<&2, Word(32n)>, z => Some{z},
      XW.U64.of_bytes4(Sd.Byte.from_u32(ty), Sd.Byte.from_u32(U32.shrn(ty, 8n)), Sd.Byte.from_u32(U32.shrn(ty, 16n)), Sd.Byte.from_u32(U32.shrn(ty, 24n))),
      H.bits(ty), Dc.of_bytes4.four(ty)))

def code_span.slot_code(+s: Sl.Slot, +n: Nu.Nums, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +va: Word(64n),
  +hc: Mc.CodeSpan(Lb.Slot.piece(s, n, Nil{}), bss, lo, hi, m0, va)) ->
  Mc.CodeSpan(Wd.Slot.code(s, n), bss, lo, hi, m0, Word.add(64n, va, XW.U64.from_nat(16n))):
  +sz = List.length(&2, Word(8n), Wd.Slot.code(s, n))
  +b_sz = Ob.Four(U32.from_nat(sz), Ob.Four(Md.Nat.hi32(sz), Nil{}))
  +b_ty = Ob.Four(Lb.Slot.t_out(s), Nil{})
  +b_z4 = Ob.Four(0, Nil{})
  +hc0: Mc.CodeSpan(K.app(Word(8n), b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n)))), bss, lo, hi, m0, va) =
    (%slot_piece.eq(s, n) : Mc.CodeSpan(_, bss, lo, hi, m0, va); hc)
  +hc_r1 = cs.r(b_sz, K.app(Word(8n), b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n))), bss, lo, hi, m0, va, Word.add(64n, va, H.W64(0, 8)), {==}, hc0)
  +hc_r2 = cs.r(b_ty, K.app(Word(8n), b_z4, Wd.Slot.code(s, n)), bss, lo, hi, m0, Word.add(64n, va, H.W64(0, 8)), Word.add(64n, va, H.W64(0, 12)),
    Equal.trans(Word(64n), Word.add(64n, Word.add(64n, va, H.W64(0, 8)), H.W64(0, 4)), Word.add(64n, va, Word.add(64n, H.W64(0, 8), H.W64(0, 4))), Word.add(64n, va, H.W64(0, 12)),
      XMm.add64.assoc(va, H.W64(0, 8), H.W64(0, 4)), {==}), hc_r1)
  cs.r(b_z4, Wd.Slot.code(s, n), bss, lo, hi, m0, Word.add(64n, va, H.W64(0, 12)), Word.add(64n, va, XW.U64.from_nat(16n)),
    Equal.trans(Word(64n), Word.add(64n, Word.add(64n, va, H.W64(0, 12)), H.W64(0, 4)), Word.add(64n, va, Word.add(64n, H.W64(0, 12), H.W64(0, 4))), Word.add(64n, va, XW.U64.from_nat(16n)),
      XMm.add64.assoc(va, H.W64(0, 12), H.W64(0, 4)), {==}), hc_r2)

# Trace of aligned-8 FnTab writes at Data + off with off >= min_off
type FnWriteTrace<-x0: XM.Bytes, -min_off: U32> is Data:
  FnWriteTrace.refl{}
  FnWriteTrace.put{off: U32, w: Word(64n), ha: St.Aligned8(H.W64(256, off)),
    hge: {U32.is_le(min_off, off) == True{} : Bool}, prev: FnWriteTrace<x0, min_off>}

def FnWriteTrace.m(+x0: XM.Bytes, -min_off: U32, t: FnWriteTrace<x0, min_off>) -> XM.Bytes:
  match t:
    case FnWriteTrace.refl{}: x0
    case FnWriteTrace.put{off, w, _, _, prev}:
      St.Bytes.store64(FnWriteTrace.m(x0, min_off, prev), H.W64(256, off), w)

def FnWriteEq(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32) -> Data:
  Sigma<&2, &2, FnWriteTrace<x0, min_off>, t => {FnWriteTrace.m(x0, min_off, t) == x1 : XM.Bytes}>

def fn_write.refl(+x0: XM.Bytes, +min_off: U32) -> FnWriteEq(x0, x0, min_off):
  (FnWriteTrace.refl{}, {==})

def fn_write.put(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, +off: U32, +w: Word(64n),
  hw: FnWriteEq(x0, x1, min_off), ha: St.Aligned8(H.W64(256, off)),
  hge: {U32.is_le(min_off, off) == True{} : Bool}) ->
  FnWriteEq(x0, St.Bytes.store64(x1, H.W64(256, off), w), min_off):
  (t, e) = hw
  (FnWriteTrace.put{off, w, ha, hge, t},
   Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, H.W64(256, off), w), FnWriteTrace.m(x0, min_off, t), x1, e))

def fn_write.widen.go(+x0: XM.Bytes, +m1: U32, +m2: U32,
  +h12: {U32.is_le(m1, m2) == True{} : Bool}, t: FnWriteTrace<x0, m2>) ->
  FnWriteEq(x0, FnWriteTrace.m(x0, m2, t), m1):
  match t:
    case FnWriteTrace.refl{}: fn_write.refl(x0, m1)
    case FnWriteTrace.put{+off, +w, ha, hge, +prev}:
      fn_write.put(x0, FnWriteTrace.m(x0, m2, prev), m1, off, w,
        fn_write.widen.go(x0, m1, m2, h12, prev), ha, Op.u32.le.trans(m1, m2, off, h12, hge))

def fn_write.widen(+x0: XM.Bytes, +x1: XM.Bytes, +m1: U32, +m2: U32,
  +h12: {U32.is_le(m1, m2) == True{} : Bool}, hw: FnWriteEq(x0, x1, m2)) -> FnWriteEq(x0, x1, m1):
  (+t, e) = hw
  %e : FnWriteEq(x0, _, m1)
  fn_write.widen.go(x0, m1, m2, h12, t)

def fn_write.trans.go(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32,
  hw1: FnWriteEq(x0, x1, min_off), t2: FnWriteTrace<x1, min_off>) ->
  FnWriteEq(x0, FnWriteTrace.m(x1, min_off, t2), min_off):
  match t2:
    case FnWriteTrace.refl{}: hw1
    case FnWriteTrace.put{+off, +w, ha, hge, +prev}:
      fn_write.put(x0, FnWriteTrace.m(x1, min_off, prev), min_off, off, w,
        fn_write.trans.go(x0, x1, min_off, hw1, prev), ha, hge)

def fn_write.trans(+x0: XM.Bytes, +x1: XM.Bytes, +x2: XM.Bytes, +min_off: U32,
  hw1: FnWriteEq(x0, x1, min_off), hw2: FnWriteEq(x1, x2, min_off)) -> FnWriteEq(x0, x2, min_off):
  (+t2, e2) = hw2
  %e2 : FnWriteEq(x0, _, min_off)
  fn_write.trans.go(x0, x1, min_off, hw1, t2)

def fn_write.code_same.go(+x0: XM.Bytes, +m0: XM.Bytes, +min_off: U32,
  +cs: St.CodeSame(x0, m0), t: FnWriteTrace<x0, min_off>) ->
  St.CodeSame(FnWriteTrace.m(x0, min_off, t), m0):
  match t:
    case FnWriteTrace.refl{}: cs
    case FnWriteTrace.put{+off, +w, ha, _, +prev}:
      Iv.code_same.store64.aligned(FnWriteTrace.m(x0, min_off, prev), m0, H.W64(256, off), w,
        fn_write.code_same.go(x0, m0, min_off, cs, prev), ha,
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_le(256, _) == True{} : Bool}; {==}))

def fn_write.code_same(+x0: XM.Bytes, +x1: XM.Bytes, +m0: XM.Bytes, +min_off: U32,
  cs: St.CodeSame(x0, m0), hw: FnWriteEq(x0, x1, min_off)) -> St.CodeSame(x1, m0):
  (+t, e) = hw
  %e : St.CodeSame(_, m0)
  fn_write.code_same.go(x0, m0, min_off, cs, t)

def fn_write.mem_bytes.go(+x0: XM.Bytes, +hb: U32, +wb: WmM.Wasm.Bytes, +min_off: U32,
  +hne: {U32.is_eq(256, hb) == False{} : Bool},
  +mb: St.MemBytes(x0, hb, wb), t: FnWriteTrace<x0, min_off>) ->
  St.MemBytes(FnWriteTrace.m(x0, min_off, t), hb, wb):
  match t:
    case FnWriteTrace.refl{}: mb
    case FnWriteTrace.put{+off, +w, ha, _, +prev}:
      Iv.mem_bytes.store64.aligned_other(FnWriteTrace.m(x0, min_off, prev), hb, wb, H.W64(256, off), w,
        fn_write.mem_bytes.go(x0, hb, wb, min_off, hne, mb, prev), ha,
        (%Equal.sym(U32, St.Hi(H.W64(256, off)), 256, H.hi.of(256, off)) : {U32.is_eq(_, hb) == False{} : Bool}; hne))

def fn_write.mem_bytes(+x0: XM.Bytes, +x1: XM.Bytes, +hb: U32, +wb: WmM.Wasm.Bytes, +min_off: U32,
  +hne: {U32.is_eq(256, hb) == False{} : Bool},
  mb: St.MemBytes(x0, hb, wb), hw: FnWriteEq(x0, x1, min_off)) -> St.MemBytes(x1, hb, wb):
  (+t, e) = hw
  %e : St.MemBytes(_, hb, wb)
  fn_write.mem_bytes.go(x0, hb, wb, min_off, hne, mb, t)

def u64.ne.of_lo_lt(+hi: U32, +a: U32, +b: U32, hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {H.W64(hi, a) != H.W64(hi, b) : Word(64n)}:
  e =>
    +eq_lo: {a == b : U32} =
      Equal.trans(U32, a, St.Lo(H.W64(hi, a)), b,
        Equal.sym(U32, St.Lo(H.W64(hi, a)), a, H.lo.of(hi, a)),
        Equal.trans(U32, St.Lo(H.W64(hi, a)), St.Lo(H.W64(hi, b)), b,
          Equal.cong(Word(64n), U32, z => St.Lo(z), H.W64(hi, a), H.W64(hi, b), e), H.lo.of(hi, b)))
    +heq_f: {U32.is_eq(a, b) == False{} : Bool} = u32.eq.false_of_lt(a, b, hlt)
    +heq_t: {U32.is_eq(a, b) == True{} : Bool} = Wd.u32.eq.true_of_eq(a, b, eq_lo)
    K.ff(Empty, Equal.sym(Bool, True{}, False{},
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{}, Equal.sym(Bool, U32.is_eq(a, b), True{}, heq_t), heq_f)))

def u64.eq_false.of_ne.go(c: Cmp, +a: Word(64n), +b: Word(64n), ec: {Word.cmp(64n, a, b) == c : Cmp},
  hne: {a != b : Word(64n)}) -> {XW.U64.eq(a, b) == False{} : Bool}:
  match c ec:
    case LT{} ec0: Equal.cong(Cmp, Bool, q => Cmp.is_eq(q), Word.cmp(64n, a, b), LT{}, ec0)
    case GT{} ec0: Equal.cong(Cmp, Bool, q => Cmp.is_eq(q), Word.cmp(64n, a, b), GT{}, ec0)
    case EQ{} ec0: Empty.absurd({XW.U64.eq(a, b) == False{} : Bool}, hne(X.cmp.eq(64n, a, b, ec0)))

def u64.eq_false.of_ne(+a: Word(64n), +b: Word(64n), hne: {a != b : Word(64n)}) -> {XW.U64.eq(a, b) == False{} : Bool}:
  u64.eq_false.of_ne.go(Word.cmp(64n, a, b), a, b, {==}, hne)

def u64.lt.of_lo(+hi: U32, a: U32, b: U32, hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {XW.U64.lt_u(H.W64(hi, a), H.W64(hi, b)) == True{} : Bool}:
  match a b hlt:
    case U32{+wa} U32{+wb} h0:
      +ecmp: {Word.cmp(64n, H.W64(hi, U32{wa}), H.W64(hi, U32{wb})) == Word.cmp(32n, wa, wb) : Cmp} =
        Equal.trans(Cmp,
          Word.cmp(64n, W.cat(32n, 32n, wa, H.bits(hi)), W.cat(32n, 32n, wb, H.bits(hi))),
          W.seq(Word.cmp(32n, H.bits(hi), H.bits(hi)), Word.cmp(32n, wa, wb)),
          Word.cmp(32n, wa, wb),
          W.cmp.cat(32n, 32n, wa, wb, H.bits(hi), H.bits(hi)),
          Equal.cong(Cmp, Cmp, z => W.seq(z, Word.cmp(32n, wa, wb)), Word.cmp(32n, H.bits(hi), H.bits(hi)), EQ{}, X.cmp.refl(32n, H.bits(hi))))
      %Equal.sym(Cmp, Word.cmp(64n, H.W64(hi, U32{wa}), H.W64(hi, U32{wb})), Word.cmp(32n, wa, wb), ecmp) : {Cmp.is_lt(_) == True{} : Bool}
      h0

def fn_write.load64_lt.go(+x0: XM.Bytes, +min_off: U32, +target: U32,
  +ha_t: St.Aligned8(H.W64(256, target)), +hlt: {U32.is_lt(target, min_off) == True{} : Bool},
  t: FnWriteTrace<x0, min_off>) ->
  {St.Bytes.load64(FnWriteTrace.m(x0, min_off, t), H.W64(256, target)) == St.Bytes.load64(x0, H.W64(256, target)) : Word(64n)}:
  match t:
    case FnWriteTrace.refl{}: {==}
    case FnWriteTrace.put{+off, +w, +ha, +hge, +prev}:
      +hlt_o: {U32.is_lt(target, off) == True{} : Bool} = Op.u32.lt_le_lt(target, min_off, off, hlt, hge)
      Equal.trans(Word(64n),
        St.Bytes.load64(St.Bytes.store64(FnWriteTrace.m(x0, min_off, prev), H.W64(256, off), w), H.W64(256, target)),
        St.Bytes.load64(FnWriteTrace.m(x0, min_off, prev), H.W64(256, target)),
        St.Bytes.load64(x0, H.W64(256, target)),
        St.load64.store64.ne_aligned(FnWriteTrace.m(x0, min_off, prev), H.W64(256, off), H.W64(256, target), w, ha, ha_t,
          u64.eq_false.of_ne(H.W64(256, off), H.W64(256, target),
            e => u64.ne.of_lo_lt(256, target, off, hlt_o)(Equal.sym(Word(64n), H.W64(256, off), H.W64(256, target), e)))),
        fn_write.load64_lt.go(x0, min_off, target, ha_t, hlt, prev))

def fn_write.load64_lt(+x0: XM.Bytes, +x1: XM.Bytes, +min_off: U32, +target: U32,
  +ha_t: St.Aligned8(H.W64(256, target)), +hlt: {U32.is_lt(target, min_off) == True{} : Bool},
  hw: FnWriteEq(x0, x1, min_off)) ->
  {St.Bytes.load64(x1, H.W64(256, target)) == St.Bytes.load64(x0, H.W64(256, target)) : Word(64n)}:
  (+t, e) = hw
  %e : {St.Bytes.load64(_, H.W64(256, target)) == St.Bytes.load64(x0, H.W64(256, target)) : Word(64n)}
  fn_write.load64_lt.go(x0, min_off, target, ha_t, hlt, t)

def fn_write.glob_rel(+x0: XM.Bytes, +x1: XM.Bytes, +gs: List<&2, Sx.Wasm.Value>,
  +p0: Word(64n), +p1: Word(64n), +nu: U32, +argc: Word(64n),
  hg: Iv.GlobRel(x0, gs, p0, p1, nu, argc), +hw: FnWriteEq(x0, x1, 1048576)) ->
  Iv.GlobRel(x1, gs, p0, p1, nu, argc):
  (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (gp0, (gp1, (gnu, (garg, (gg0, gg1))))))))))))) = hg
  +a: K.P2({False{} == False{} : Bool}, K.P2({False{} == False{} : Bool}, {False{} == False{} : Bool})) = ({==}, ({==}, {==}))
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 0)),   St.Bytes.load64(x0, H.W64(256, 0)),   Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 0)), fn_write.load64_lt(x0, x1, 1048576, 0,   a, {==}, hw), g0),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 8)),   St.Bytes.load64(x0, H.W64(256, 8)),   Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 1)), fn_write.load64_lt(x0, x1, 1048576, 8,   a, {==}, hw), g1),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 16)),  St.Bytes.load64(x0, H.W64(256, 16)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 2)), fn_write.load64_lt(x0, x1, 1048576, 16,  a, {==}, hw), g2),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 24)),  St.Bytes.load64(x0, H.W64(256, 24)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 3)), fn_write.load64_lt(x0, x1, 1048576, 24,  a, {==}, hw), g3),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 32)),  St.Bytes.load64(x0, H.W64(256, 32)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 4)), fn_write.load64_lt(x0, x1, 1048576, 32,  a, {==}, hw), g4),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 40)),  St.Bytes.load64(x0, H.W64(256, 40)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 5)), fn_write.load64_lt(x0, x1, 1048576, 40,  a, {==}, hw), g5),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 48)),  St.Bytes.load64(x0, H.W64(256, 48)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 6)), fn_write.load64_lt(x0, x1, 1048576, 48,  a, {==}, hw), g6),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 56)),  St.Bytes.load64(x0, H.W64(256, 56)),  Iv.Val64.opt(Ex.Wasm.at(Sx.Wasm.Value, gs, 7)), fn_write.load64_lt(x0, x1, 1048576, 56,  a, {==}, hw), g7),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 64)),  St.Bytes.load64(x0, H.W64(256, 64)),  p0,              fn_write.load64_lt(x0, x1, 1048576, 64,  a, {==}, hw), gp0),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 72)),  St.Bytes.load64(x0, H.W64(256, 72)),  p1,              fn_write.load64_lt(x0, x1, 1048576, 72,  a, {==}, hw), gp1),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 80)),  St.Bytes.load64(x0, H.W64(256, 80)),  H.W64(0, nu),    fn_write.load64_lt(x0, x1, 1048576, 80,  a, {==}, hw), gnu),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 88)),  St.Bytes.load64(x0, H.W64(256, 88)),  argc,            fn_write.load64_lt(x0, x1, 1048576, 88,  a, {==}, hw), garg),
  (Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 96)),  St.Bytes.load64(x0, H.W64(256, 96)),  St.Grow.va(),    fn_write.load64_lt(x0, x1, 1048576, 96,  a, {==}, hw), gg0),
   Equal.trans(Word(64n), St.Bytes.load64(x1, H.W64(256, 104)), St.Bytes.load64(x0, H.W64(256, 104)), St.FlatGrow.va(), fn_write.load64_lt(x0, x1, 1048576, 104, a, {==}, hw), gg1))))))))))))))

# Arithmetic helpers for FnTab offsets in .Lfn_loop
def u32.shln1.eq_add(a: U32) -> {U32.shln(a, 1n) == U32.add(a, a) : U32}:
  match a:
    case U32{+wa}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.shl(32n, wa), Word.adc(32n, wa, wa, False{}, False{}),
        Equal.trans(Word(32n), Word.shl(32n, wa), Word.shl.put(32n, False{}, wa), Word.adc(32n, wa, wa, False{}, False{}),
          Q.shl.put(32n, wa), Q.same.add(32n, wa, False{})))

def u32.shln1.add(+a: U32, +b: U32) -> {U32.shln(U32.add(a, b), 1n) == U32.add(U32.shln(a, 1n), U32.shln(b, 1n)) : U32}:
  +e1: {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(U32.add(a, a), U32.add(b, b)) : U32} =
    Equal.trans(U32,
      U32.add(U32.add(a, b), U32.add(a, b)),
      U32.add(a, U32.add(b, U32.add(a, b))),
      U32.add(U32.add(a, a), U32.add(b, b)),
      Sm.u32.add.assoc(a, b, U32.add(a, b)),
      Equal.trans(U32,
        U32.add(a, U32.add(b, U32.add(a, b))),
        U32.add(a, U32.add(a, U32.add(b, b))),
        U32.add(U32.add(a, a), U32.add(b, b)),
        Equal.cong(U32, U32, z => U32.add(a, z), U32.add(b, U32.add(a, b)), U32.add(a, U32.add(b, b)),
          Equal.trans(U32,
            U32.add(b, U32.add(a, b)),
            U32.add(U32.add(b, a), b),
            U32.add(a, U32.add(b, b)),
            Equal.sym(U32, U32.add(U32.add(b, a), b), U32.add(b, U32.add(a, b)), Sm.u32.add.assoc(b, a, b)),
            Equal.trans(U32,
              U32.add(U32.add(b, a), b),
              U32.add(U32.add(a, b), b),
              U32.add(a, U32.add(b, b)),
              Equal.cong(U32, U32, z => U32.add(z, b), U32.add(b, a), U32.add(a, b), Sm.u32.add.comm(b, a)),
              Sm.u32.add.assoc(a, b, b)))),
        Equal.sym(U32, U32.add(U32.add(a, a), U32.add(b, b)), U32.add(a, U32.add(a, U32.add(b, b))),
          Sm.u32.add.assoc(a, a, U32.add(b, b)))))
  Equal.trans(U32,
    U32.shln(U32.add(a, b), 1n),
    U32.add(U32.add(a, b), U32.add(a, b)),
    U32.add(U32.shln(a, 1n), U32.shln(b, 1n)),
    u32.shln1.eq_add(U32.add(a, b)),
    Equal.trans(U32,
      U32.add(U32.add(a, b), U32.add(a, b)),
      U32.add(U32.add(a, a), U32.add(b, b)),
      U32.add(U32.shln(a, 1n), U32.shln(b, 1n)),
      e1,
      (%u32.shln1.eq_add(a) : {U32.add(_, U32.add(b, b)) == U32.add(U32.shln(a, 1n), U32.shln(b, 1n)) : U32};
       Equal.cong(U32, U32, z => U32.add(U32.shln(a, 1n), z), U32.add(b, b), U32.shln(b, 1n),
         Equal.sym(U32, U32.shln(b, 1n), U32.add(b, b), u32.shln1.eq_add(b))))))

def shl4.inc(+idx: U32) -> {U32.shln(U32.inc(idx), 4n) == U32.add(U32.add(U32.shln(idx, 4n), 8), 8) : U32}:
  +e0: {U32.inc(idx) == U32.add(idx, 1) : U32} = Equal.sym(U32, U32.add(idx, 1), U32.inc(idx), Sm.u32.add1_eq_inc(idx))
  +e1: {U32.shln(U32.inc(idx), 4n) == U32.add(U32.shln(idx, 4n), 16) : U32} =
    Equal.trans(U32,
      U32.shln(U32.inc(idx), 4n),
      U32.shln(U32.add(idx, 1), 4n),
      U32.add(U32.shln(idx, 4n), 16),
      Equal.cong(U32, U32, z => U32.shln(z, 4n), U32.inc(idx), U32.add(idx, 1), e0),
      Equal.trans(U32,
        U32.shln(U32.shln(U32.add(idx, 1), 3n), 1n),
        U32.shln(U32.add(U32.shln(idx, 3n), U32.shln(1, 3n)), 1n),
        U32.add(U32.shln(idx, 4n), 16),
        Equal.cong(U32, U32, z => U32.shln(z, 1n), U32.shln(U32.add(idx, 1), 3n), U32.add(U32.shln(idx, 3n), U32.shln(1, 3n)),
          Sm.u32.shln3.add(idx, 1)),
        u32.shln1.add(U32.shln(idx, 3n), U32.shln(1, 3n))))
  Equal.trans(U32,
    U32.shln(U32.inc(idx), 4n),
    U32.add(U32.shln(idx, 4n), U32.add(8, 8)),
    U32.add(U32.add(U32.shln(idx, 4n), 8), 8),
    e1,
    Equal.sym(U32, U32.add(U32.add(U32.shln(idx, 4n), 8), 8), U32.add(U32.shln(idx, 4n), U32.add(8, 8)),
      Sm.u32.add.assoc(U32.shln(idx, 4n), 8, 8)))

def bit3(x: U32) -> Bool:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{b3, _}}}}}: b3

def bit3.add8.go(b0: Bool, b1: Bool, b2: Bool, b3: Bool, r: Word(28n)) ->
  {bit3(U32.add(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, r}}}}}, 8)) == Bool.not(b3) : Bool}:
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{}:  {==}
    case False{} False{} True{}  False{}: {==}
    case False{} False{} True{}  True{}:  {==}
    case False{} True{}  False{} False{}: {==}
    case False{} True{}  False{} True{}:  {==}
    case False{} True{}  True{}  False{}: {==}
    case False{} True{}  True{}  True{}:  {==}
    case True{}  False{} False{} False{}: {==}
    case True{}  False{} False{} True{}:  {==}
    case True{}  False{} True{}  False{}: {==}
    case True{}  False{} True{}  True{}:  {==}
    case True{}  True{}  False{} False{}: {==}
    case True{}  True{}  False{} True{}:  {==}
    case True{}  True{}  True{}  False{}: {==}
    case True{}  True{}  True{}  True{}:  {==}

def bit3.add8(x: U32) -> {bit3(U32.add(x, 8)) == Bool.not(bit3(x)) : Bool}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, r}}}}}: bit3.add8.go(b0, b1, b2, b3, r)

def bit.ne_not(b: Bool, e: {b == Bool.not(b) : Bool}) -> Empty:
  match b e:
    case False{} e0: K.ff(Empty, e0)
    case True{}  e0: K.ff(Empty, Equal.sym(Bool, True{}, False{}, e0))

def u32.add8_lt.go(c: Cmp, a: U32, ec: {U32.cmp(a, U32.add(a, 8)) == c : Cmp},
  hle: {U32.is_le(a, U32.add(a, 8)) == True{} : Bool}) -> {U32.is_lt(a, U32.add(a, 8)) == True{} : Bool}:
  match c a ec hle:
    case LT{} U32{+wa} ec0 _:
      Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), U32.cmp(U32{wa}, U32.add(U32{wa}, 8)), LT{}, ec0)
    case EQ{} U32{+wa} ec0 _:
      +eqa: {U32{wa} == U32.add(U32{wa}, 8) : U32} =
        Equal.cong(Word(32n), U32, z => U32{z}, wa, H.bits(U32.add(U32{wa}, 8)),
          X.cmp.eq(32n, wa, H.bits(U32.add(U32{wa}, 8)), ec0))
      +eb3: {bit3(U32{wa}) == Bool.not(bit3(U32{wa})) : Bool} =
        Equal.trans(Bool, bit3(U32{wa}), bit3(U32.add(U32{wa}, 8)), Bool.not(bit3(U32{wa})),
          Equal.cong(U32, Bool, z => bit3(z), U32{wa}, U32.add(U32{wa}, 8), eqa), bit3.add8(U32{wa}))
      Empty.absurd({U32.is_lt(U32{wa}, U32.add(U32{wa}, 8)) == True{} : Bool}, bit.ne_not(bit3(U32{wa}), eb3))
    case GT{} U32{+wa} ec0 hle0:
      +hgt: {U32.is_le(U32{wa}, U32.add(U32{wa}, 8)) == False{} : Bool} =
        Equal.cong(Cmp, Bool, q => Cmp.is_le(q), U32.cmp(U32{wa}, U32.add(U32{wa}, 8)), GT{}, ec0)
      K.ff({U32.is_lt(U32{wa}, U32.add(U32{wa}, 8)) == True{} : Bool},
        Equal.trans(Bool, False{}, U32.is_le(U32{wa}, U32.add(U32{wa}, 8)), True{},
          Equal.sym(Bool, U32.is_le(U32{wa}, U32.add(U32{wa}, 8)), False{}, hgt), hle0))

def u32.add8_lt(+a: U32, +hnc: {H.carry(a, 8) == False{} : Bool}) -> {U32.is_lt(a, U32.add(a, 8)) == True{} : Bool}:
  +hle: {U32.is_le(a, U32.add(a, 8)) == True{} : Bool} = Op.u32.ge.to_le(U32.add(a, 8), a, XMm.u32.add.ge_l(a, 8, hnc))
  u32.add8_lt.go(U32.cmp(a, U32.add(a, 8)), a, {==}, hle)

def FnLoop.rs(+nu: U32, +argc: Word(64n), +va: Word(64n), +idx: U32,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags, +rip: Word(64n)) -> XE.Regs:
  +z = XW.U64.zero()
  XE.Regs{r0, r1, r2, argc, XEl.Stack.rsp(), z, va, H.W64(0, idx), H.W64(0, nu), r9, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), rip, fl}

def u64.inc_lo(+idx: U32, +hnc: {H.carry(idx, 1) == False{} : Bool}) ->
  {Word.add(64n, H.W64(0, idx), XW.U64.one()) == H.W64(0, U32.inc(idx)) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, H.W64(0, idx), H.W64(0, 1)),
    H.W64(H.plus(0, 0, H.carry(idx, 1)), U32.add(idx, 1)),
    H.W64(0, U32.inc(idx)),
    H.add(0, idx, 0, 1),
    Equal.trans(Word(64n),
      H.W64(H.plus(0, 0, H.carry(idx, 1)), U32.add(idx, 1)),
      H.W64(0, U32.add(idx, 1)),
      H.W64(0, U32.inc(idx)),
      (%Equal.sym(Bool, H.carry(idx, 1), False{}, hnc) : {H.W64(H.plus(0, 0, _), U32.add(idx, 1)) == H.W64(0, U32.add(idx, 1)) : Word(64n)}; {==}),
      Equal.cong(U32, Word(64n), z => H.W64(0, z), U32.add(idx, 1), U32.inc(idx), Sm.u32.add1_eq_inc(idx))))

def u64.ea.lea_next(+va: Word(64n), +sz: Nat) ->
  {Word.add(64n, Word.add(64n, va, XW.U64.from_nat(sz)), XW.U64.from_nat(16n)) ==
   Word.add(64n, va, XW.U64.from_nat(Nat.add(16n, sz))) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, va, XW.U64.from_nat(sz)), XW.U64.from_nat(16n)),
    Word.add(64n, va, Word.add(64n, XW.U64.from_nat(sz), XW.U64.from_nat(16n))),
    Word.add(64n, va, XW.U64.from_nat(Nat.add(16n, sz))),
    XMm.add64.assoc(va, XW.U64.from_nat(sz), XW.U64.from_nat(16n)),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, va, z),
      Word.add(64n, XW.U64.from_nat(sz), XW.U64.from_nat(16n)), XW.U64.from_nat(Nat.add(16n, sz)),
      Equal.trans(Word(64n),
        Word.add(64n, XW.U64.from_nat(sz), XW.U64.from_nat(16n)),
        Word.add(64n, XW.U64.from_nat(16n), XW.U64.from_nat(sz)),
        XW.U64.from_nat(Nat.add(16n, sz)),
        Ca.word.add.comm(64n, XW.U64.from_nat(sz), XW.U64.from_nat(16n)),
        N.add(16n, sz, 64n))))

# Single iteration of .Lfn_loop (12 steps: 0x400149 -> 0x400149, idx -> idx+1, va -> next_va)
def fn_loop.iter.go(+s: Sl.Slot, +n: Nu.Nums, +nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va: Word(64n), +idx: U32,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +fl_shl: XW.Flags, +bits1: List<&2, Bool>,
  +efb: {XW.Bits.flags(bits) == (fl_shl, bits1) : XW.Flags & List<&2, Bool>},
  +hlt_nu: {U32.is_lt(idx, nu) == True{} : Bool},
  +hlt28: {U32.is_lt(idx, 268435456) == True{} : Bool},
  +hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  +hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  +hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  +hle_bss8: {U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), bss) == True{} : Bool},
  +hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), bss) == True{} : Bool},
  +hnc_inc: {H.carry(idx, 1) == False{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_loop: Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m_ld, H.W64(0, 4194633)),
  +hc_piece: Mc.CodeSpan(Lb.Slot.piece(s, n, Nil{}), bss, lo, hi, m_ld, va)) ->
  XSt.Steps(12n,
    XE.State{FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{FnLoop.rs(nu, argc, Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})))), U32.inc(idx),
      XW.U64.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))), Word.add(64n, va, XW.U64.from_nat(16n)), H.W64(0, Lb.Slot.t_out(s)), H.W64(0, U32.shln(idx, 4n)),
      XW.Flags.inc(64n, H.W64(0, idx), Word.add(64n, H.W64(0, idx), XW.U64.one()), XE.Flags.cf(fl_shl)), H.W64(0, 4194633)),
      XM.Mem{Vs0(bss, lo, hi),
        St.Bytes.store64(St.Bytes.store64(xb, H.W64(256, U32.add(1048576, U32.shln(idx, 4n))), Word.add(64n, va, XW.U64.from_nat(16n))),
          H.W64(256, U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8)), H.W64(0, Lb.Slot.t_out(s))),
        XM.Mmap.start()},
      0n, pages, grows, calls, bits1, stdin, stdout, mode}):
  +nxt = XM.Mmap.start()
  +sz = List.length(&2, Word(8n), Wd.Slot.code(s, n))
  +sz64 = XW.U64.from_nat(sz)
  +ty = Lb.Slot.t_out(s)
  +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
  +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{}))))
  +off = U32.shln(idx, 4n)
  +a1_lo = U32.add(1048576, off)
  +a2_lo = U32.add(a1_lo, 8)
  +xb1 = St.Bytes.store64(xb, H.W64(256, a1_lo), code_va)
  +xb2 = St.Bytes.store64(xb1, H.W64(256, a2_lo), H.W64(0, ty))
  +ha1 = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(idx))
  +ha2 = Op.u32.aligned8.add(a1_lo, 8, ha1, ({==}, ({==}, {==})))
  +cs1 = Iv.code_same.store64.aligned(xb, m_ld, H.W64(256, a1_lo), code_va, cs, ha1,
    (%Equal.sym(U32, St.Hi(H.W64(256, a1_lo)), 256, H.hi.of(256, a1_lo)) : {U32.is_le(256, _) == True{} : Bool}; {==}))
  +cs2 = Iv.code_same.store64.aligned(xb1, m_ld, H.W64(256, a2_lo), H.W64(0, ty), cs1, ha2,
    (%Equal.sym(U32, St.Hi(H.W64(256, a2_lo)), 256, H.hi.of(256, a2_lo)) : {U32.is_le(256, _) == True{} : Bool}; {==}))
  +erd8 = code_span.slot_rd8(s, n, bss, lo, hi, m_ld, xb, va, cs, hc_piece)
  +erd4 = code_span.slot_rd4(s, n, bss, lo, hi, m_ld, xb, va, cs, hc_piece)
  +i0 = By.Puts([76, 57, 199], Nil{})
  +i1 = By.Puts([115, 36], Nil{})
  +i2 = By.Puts([72, 139, 6], Nil{})
  +i3 = By.Puts([139, 86, 8], Nil{})
  +i4 = By.Puts([72, 141, 78, 16], Nil{})
  +i5 = By.Puts([73, 137, 249], Nil{})
  +i6 = By.Puts([73, 193, 225, 4], Nil{})
  +i7 = By.Puts([75, 137, 12, 14], Nil{})
  +i8 = By.Puts([75, 137, 84, 14, 8], Nil{})
  +i9 = By.Puts([72, 141, 116, 6, 16], Nil{})
  +i10 = By.Puts([72, 255, 199], Nil{})
  +i11 = By.Puts([235, 215], Nil{})
  +t10 = i11
  +t9  = K.app(Word(8n), i10, t10)
  +t8  = K.app(Word(8n), i9, t9)
  +t7  = K.app(Word(8n), i8, t8)
  +t6  = K.app(Word(8n), i7, t7)
  +t5  = K.app(Word(8n), i6, t6)
  +t4  = K.app(Word(8n), i5, t5)
  +t3  = K.app(Word(8n), i4, t4)
  +t2  = K.app(Word(8n), i3, t3)
  +t1  = K.app(Word(8n), i2, t2)
  +t0  = K.app(Word(8n), i1, t1)
  +h0  = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194633), hc_loop)
  +c1  = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194633), H.W64(0, 4194636), {==}, hc_loop)
  +h1  = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194636), c1)
  +c2  = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194636), H.W64(0, 4194638), {==}, c1)
  +h2  = cs.l(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194638), c2)
  +c3  = cs.r(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194638), H.W64(0, 4194641), {==}, c2)
  +h3  = cs.l(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194641), c3)
  +c4  = cs.r(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194641), H.W64(0, 4194644), {==}, c3)
  +h4  = cs.l(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194644), c4)
  +c5  = cs.r(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194644), H.W64(0, 4194648), {==}, c4)
  +h5  = cs.l(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194648), c5)
  +c6  = cs.r(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194648), H.W64(0, 4194651), {==}, c5)
  +h6  = cs.l(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4194651), c6)
  +c7  = cs.r(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4194651), H.W64(0, 4194655), {==}, c6)
  +h7  = cs.l(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194655), c7)
  +c8  = cs.r(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194655), H.W64(0, 4194659), {==}, c7)
  +h8  = cs.l(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194659), c8)
  +c9  = cs.r(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194659), H.W64(0, 4194664), {==}, c8)
  +h9  = cs.l(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194664), c9)
  +c10 = cs.r(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194664), H.W64(0, 4194669), {==}, c9)
  +h10 = cs.l(i10, t10, bss, lo, hi, m_ld, H.W64(0, 4194669), c10)
  +h11 = cs.r(i10, t10, bss, lo, hi, m_ld, H.W64(0, 4194669), H.W64(0, 4194672), {==}, c10)
  +fl1 = XW.Flags.sub(64n, H.W64(0, idx), H.W64(0, nu), Word.sub(64n, H.W64(0, idx), H.W64(0, nu)))
  +fl11 = XW.Flags.inc(64n, H.W64(0, idx), Word.add(64n, H.W64(0, idx), XW.U64.one()), XE.Flags.cf(fl_shl))
  +rs0  = FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633))
  +rs1  = FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl1, H.W64(0, 4194636))
  +rs2  = FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl1, H.W64(0, 4194638))
  +rs3  = FnLoop.rs(nu, argc, va, idx, sz64, r1, r2, r9, fl1, H.W64(0, 4194641))
  +rs4  = FnLoop.rs(nu, argc, va, idx, sz64, r1, H.W64(0, ty), r9, fl1, H.W64(0, 4194644))
  +rs5  = FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), r9, fl1, H.W64(0, 4194648))
  +rs6  = FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), H.W64(0, idx), fl1, H.W64(0, 4194651))
  +rs7  = FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), H.W64(0, off), fl_shl, H.W64(0, 4194655))
  +rs8  = FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), H.W64(0, off), fl_shl, H.W64(0, 4194659))
  +rs9  = FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), H.W64(0, off), fl_shl, H.W64(0, 4194664))
  +rs10 = FnLoop.rs(nu, argc, next_va, idx, sz64, code_va, H.W64(0, ty), H.W64(0, off), fl_shl, H.W64(0, 4194669))
  +rs11 = FnLoop.rs(nu, argc, next_va, U32.inc(idx), sz64, code_va, H.W64(0, ty), H.W64(0, off), fl11, H.W64(0, 4194672))
  +rs12 = FnLoop.rs(nu, argc, next_va, U32.inc(idx), sz64, code_va, H.W64(0, ty), H.W64(0, off), fl11, H.W64(0, 4194633))
  +s0 = step_vs0.next(bss, lo, hi, m_ld, rs0, xb, rs1, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(76), By.Puts([57, 199], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{7}, XS.Op.reg{8}}, {==}, cs, h0, +t => {==}, {==})
  +hlt64: {XW.U64.lt_u(H.W64(0, idx), H.W64(0, nu)) == True{} : Bool} = u64.lt.of_lo(0, idx, nu, hlt_nu)
  +s1 = step_vs0.next(bss, lo, hi, m_ld, rs1, xb, rs2, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(115), By.Puts([36], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 36)}, {==}, cs, h1, +t => {==},
    (%Equal.sym(Bool, XW.U64.lt_u(H.W64(0, idx), H.W64(0, nu)), True{}, hlt64) :
      {XE.Exec.jcc.if(Bool.not(_), XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}, rs2, H.W64(0, 36)) ==
       XE.Step.next{XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +eva0: {Word.add(64n, va, XW.U64.zero()) == va : Word(64n)} = X.adc.zero(64n, va)
  +eva00: {Word.add(64n, Word.add(64n, va, XW.U64.zero()), XW.U64.zero()) == va : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, Word.add(64n, va, XW.U64.zero()), XW.U64.zero()), Word.add(64n, va, XW.U64.zero()), va,
      X.adc.zero(64n, Word.add(64n, va, XW.U64.zero())), eva0)
  +s2 = step_vs0.next(bss, lo, hi, m_ld, rs2, xb, rs3, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([139, 6], Nil{}), 12n, 3n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{0}, XS.Op.mem{XS.Ea.mem{Some{6}, None{}, 1, XW.U64.zero()}}}, {==}, cs, h2, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, Word.add(64n, va, XW.U64.zero()), XW.U64.zero()), va, eva00) :
      {XE.Exec.mov.of(XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs2, H.W64(0, 4194641)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, XS.Width.w64{}, XS.Op.reg{0},
         XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, nxt}, _)) ==
       XE.Step.next{XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(XM.Mem{Vs0(bss, lo, hi), xb, nxt}, va), Some{sz64}, erd8) :
      {XE.Exec.mov.of(XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs2, H.W64(0, 4194641)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, XS.Width.w64{}, XS.Op.reg{0}, _) ==
       XE.Step.next{XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +ezext_ty: {XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(ty))) == H.W64(0, ty) : Word(64n)} = Mc.pad32.w64(ty)
  +s3 = step_vs0.next(bss, lo, hi, m_ld, rs3, xb, rs4, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(139), By.Puts([86, 8], Nil{}), 12n, 3n,
    XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{2}, XS.Op.mem{XS.Ea.mem{Some{6}, None{}, 1, H.W64(0, 8)}}}, {==}, cs, h3, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, va, XW.U64.zero()), va, eva0) :
      {XE.Exec.mov.of(XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs3, H.W64(0, 4194644)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, XS.Width.w32{}, XS.Op.reg{2},
         Maybe.map(&2, Word(32n), Word(64n), x => Sd.Word.pad(32n, 32n, x), XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, nxt}, Word.add(64n, _, H.W64(0, 8))))) ==
       XE.Step.next{XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Maybe<&2, Word(32n)>, XM.Mem.load_u32(XM.Mem{Vs0(bss, lo, hi), xb, nxt}, Word.add(64n, va, H.W64(0, 8))), Some{H.bits(ty)}, erd4) :
      {XE.Exec.mov.of(XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs3, H.W64(0, 4194644)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, XS.Width.w32{}, XS.Op.reg{2},
         Maybe.map(&2, Word(32n), Word(64n), x => Sd.Word.pad(32n, 32n, x), _)) ==
       XE.Step.next{XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Word(64n), XW.U64.zext32(Sd.Word.pad(32n, 32n, H.bits(ty))), H.W64(0, ty), ezext_ty) :
      {XE.Step.next{XE.State{FnLoop.rs(nu, argc, va, idx, sz64, r1, _, r9, fl1, H.W64(0, 4194644)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +s4 = step_vs0.next(bss, lo, hi, m_ld, rs4, xb, rs5, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([141, 78, 16], Nil{}), 11n, 4n,
    XS.Instr.lea{1, XS.Ea.mem{Some{6}, None{}, 1, H.W64(0, 16)}}, {==}, cs, h4, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, va, XW.U64.zero()), va, eva0) :
      {XE.Step.next{XE.State{FnLoop.rs(nu, argc, va, idx, sz64, Word.add(64n, _, H.W64(0, 16)), H.W64(0, ty), r9, fl1, H.W64(0, 4194648)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs5, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +s5 = step_vs0.next(bss, lo, hi, m_ld, rs5, xb, rs6, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 249], Nil{}), 12n, 3n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{9}, XS.Op.reg{7}}, {==}, cs, h5, +t => {==}, {==})
  +eshl = Ca.shl4.w64_zero(idx, hlt28)
  +q6: XE.State = XE.State{rs6, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q7: XE.State = XE.State{rs7, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  +s6 = XSt.steps.one(q6, q7,
    Equal.trans(XE.Step,
      XE.Exec.step(q6),
      XE.Exec.instr(XS.Instr.shift_imm{XS.Width.w64{}, XS.ShiftOp.shl{}, XS.Op.reg{9}, 4}, q6, XE.Regs.set_rip(rs6, H.W64(0, 4194655)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, bits),
      XE.Step.next{q7},
      step.raw(VK.vs0{}, bss, lo, hi, m_ld, rs6, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(73), By.Puts([193, 225, 4], Nil{}), 11n, 4n,
        XS.Instr.shift_imm{XS.Width.w64{}, XS.ShiftOp.shl{}, XS.Op.reg{9}, 4}, {==}, cs, h6, +t => {==}),
      (%Equal.sym(XW.Flags & List<&2, Bool>, XW.Bits.flags(bits), (fl_shl, bits1), efb) :
        {XE.Exec.shift.fb(q6, XE.Regs.set_rip(rs6, H.W64(0, 4194655)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, XS.Width.w64{}, XS.Op.reg{9}, XW.U64.shl6(H.W64(0, idx), H.W64(0, 4)), _) == XE.Step.next{q7} : XE.Step};
       %Equal.sym(Word(64n), XW.U64.shl6(H.W64(0, idx), H.W64(0, 4)), H.W64(0, off), eshl) :
        {XE.Step.next{XE.State{FnLoop.rs(nu, argc, va, idx, sz64, code_va, H.W64(0, ty), _, fl_shl, H.W64(0, 4194655)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} == XE.Step.next{q7} : XE.Step}; {==})))
  +emul_off: {Word.mul(64n, H.W64(0, off), XW.U64.one()) == H.W64(0, off) : Word(64n)} = Mc.mul.one(64n, H.W64(0, off))
  +ea_fntab: {Word.add(64n, St.FnTab.va(), H.W64(0, off)) == H.W64(256, a1_lo) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, H.W64(256, 1048576), H.W64(0, off)), H.W64(H.plus(256, 0, H.carry(1048576, off)), a1_lo), H.W64(256, a1_lo),
      H.add(256, 1048576, 0, off), (%Equal.sym(Bool, H.carry(1048576, off), False{}, hnc) : {H.W64(H.plus(256, 0, _), a1_lo) == H.W64(256, a1_lo) : Word(64n)}; {==}))
  +ea_s7: {Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), XW.U64.zero()) == H.W64(256, a1_lo) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), XW.U64.zero()),
      Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())),
      H.W64(256, a1_lo),
      X.adc.zero(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one()))),
      Equal.trans(Word(64n), Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), Word.add(64n, St.FnTab.va(), H.W64(0, off)), H.W64(256, a1_lo),
        Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.FnTab.va(), z), Word.mul(64n, H.W64(0, off), XW.U64.one()), H.W64(0, off), emul_off),
        ea_fntab))
  +hcan7 = vs0.can.data(bss, lo, hi, a1_lo, 8, False{}, True{}, hnc8, hle_bss8)
  +s7 = step_vs0.next(bss, lo, hi, m_ld, rs7, xb, rs8, xb1, nxt, 0n, pages, grows, calls, bits1, stdin, stdout, mode,
    Sd.Byte.from_u32(75), By.Puts([137, 12, 14], Nil{}), 11n, 4n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{14}, Some{9}, 1, XW.U64.zero()}}, XS.Op.reg{1}}, {==}, cs, h7, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), XW.U64.zero()), H.W64(256, a1_lo), ea_s7) :
      {XE.Step.of_write(q7, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs8, m},
         XM.Mem.store_bytes.if(XM.Vmas.can(Vs0(bss, lo, hi), _, H.W64(0, 8), False{}, True{}, False{}), Vs0(bss, lo, hi), xb, nxt, _, XW.U64.to_bytes8(code_va)))) ==
       XE.Step.next{XE.State{rs8, XM.Mem{Vs0(bss, lo, hi), xb1, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, a1_lo), H.W64(0, 8), False{}, True{}, False{}), True{}, hcan7) :
      {XE.Step.of_write(q7, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs8, m},
         XM.Mem.store_bytes.if(_, Vs0(bss, lo, hi), xb, nxt, H.W64(256, a1_lo), XW.U64.to_bytes8(code_va)))) ==
       XE.Step.next{XE.State{rs8, XM.Mem{Vs0(bss, lo, hi), xb1, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step}; {==}))
  +ea_s8: {Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), H.W64(0, 8)) == H.W64(256, a2_lo) : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), H.W64(0, 8)),
      Word.add(64n, H.W64(256, a1_lo), H.W64(0, 8)),
      H.W64(256, a2_lo),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, H.W64(0, 8)),
        Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), H.W64(256, a1_lo),
        Equal.trans(Word(64n), Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), Word.add(64n, St.FnTab.va(), H.W64(0, off)), H.W64(256, a1_lo),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, St.FnTab.va(), z), Word.mul(64n, H.W64(0, off), XW.U64.one()), H.W64(0, off), emul_off),
          ea_fntab)),
      Equal.trans(Word(64n), Word.add(64n, H.W64(256, a1_lo), H.W64(0, 8)), H.W64(H.plus(256, 0, H.carry(a1_lo, 8)), a2_lo), H.W64(256, a2_lo),
        H.add(256, a1_lo, 0, 8), (%Equal.sym(Bool, H.carry(a1_lo, 8), False{}, hnc8) : {H.W64(H.plus(256, 0, _), a2_lo) == H.W64(256, a2_lo) : Word(64n)}; {==})))
  +hcan8 = vs0.can.data(bss, lo, hi, a2_lo, 8, False{}, True{}, hnc16, hle_bss16)
  +q8: XE.State = XE.State{rs8, XM.Mem{Vs0(bss, lo, hi), xb1, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  +s8 = step_vs0.next(bss, lo, hi, m_ld, rs8, xb1, rs9, xb2, nxt, 0n, pages, grows, calls, bits1, stdin, stdout, mode,
    Sd.Byte.from_u32(75), By.Puts([137, 84, 14, 8], Nil{}), 10n, 5n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.mem{XS.Ea.mem{Some{14}, Some{9}, 1, H.W64(0, 8)}}, XS.Op.reg{2}}, {==}, cs1, h8, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, Word.add(64n, St.FnTab.va(), Word.mul(64n, H.W64(0, off), XW.U64.one())), H.W64(0, 8)), H.W64(256, a2_lo), ea_s8) :
      {XE.Step.of_write(q8, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs9, m},
         XM.Mem.store_bytes.if(XM.Vmas.can(Vs0(bss, lo, hi), _, H.W64(0, 8), False{}, True{}, False{}), Vs0(bss, lo, hi), xb1, nxt, _, XW.U64.to_bytes8(H.W64(0, ty))))) ==
       XE.Step.next{XE.State{rs9, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step};
     %Equal.sym(Bool, XM.Vmas.can(Vs0(bss, lo, hi), H.W64(256, a2_lo), H.W64(0, 8), False{}, True{}, False{}), True{}, hcan8) :
      {XE.Step.of_write(q8, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{rs9, m},
         XM.Mem.store_bytes.if(_, Vs0(bss, lo, hi), xb1, nxt, H.W64(256, a2_lo), XW.U64.to_bytes8(H.W64(0, ty))))) ==
       XE.Step.next{XE.State{rs9, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step}; {==}))
  +enext: {Word.add(64n, Word.add(64n, va, Word.mul(64n, sz64, XW.U64.one())), H.W64(0, 16)) == next_va : Word(64n)} =
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, va, Word.mul(64n, sz64, XW.U64.one())), H.W64(0, 16)),
      Word.add(64n, Word.add(64n, va, sz64), XW.U64.from_nat(16n)),
      next_va,
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, Word.add(64n, va, z), H.W64(0, 16)),
        Word.mul(64n, sz64, XW.U64.one()), sz64, Mc.mul.one(64n, sz64)),
      Equal.trans(Word(64n),
        Word.add(64n, Word.add(64n, va, sz64), XW.U64.from_nat(16n)),
        Word.add(64n, va, XW.U64.from_nat(Nat.add(16n, sz))),
        next_va,
        u64.ea.lea_next(va, sz),
        Equal.cong(Nat, Word(64n), z => Word.add(64n, va, XW.U64.from_nat(z)),
          Nat.add(16n, sz), List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})),
          Equal.sym(Nat, List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{})), Nat.add(16n, sz), slot_piece.len(s, n)))))
  +s9 = step_vs0.next(bss, lo, hi, m_ld, rs9, xb2, rs10, xb2, nxt, 0n, pages, grows, calls, bits1, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([141, 116, 6, 16], Nil{}), 10n, 5n,
    XS.Instr.lea{6, XS.Ea.mem{Some{6}, Some{0}, 1, H.W64(0, 16)}}, {==}, cs2, h9, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, Word.add(64n, va, Word.mul(64n, sz64, XW.U64.one())), H.W64(0, 16)), next_va, enext) :
      {XE.Step.next{XE.State{FnLoop.rs(nu, argc, _, idx, sz64, code_va, H.W64(0, ty), H.W64(0, off), fl_shl, H.W64(0, 4194669)), XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs10, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step}; {==}))
  +einc = u64.inc_lo(idx, hnc_inc)
  +s10 = step_vs0.next(bss, lo, hi, m_ld, rs10, xb2, rs11, xb2, nxt, 0n, pages, grows, calls, bits1, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([255, 199], Nil{}), 12n, 3n,
    XS.Instr.inc{XS.Op.reg{7}}, {==}, cs2, h10, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, H.W64(0, idx), XW.U64.one()), H.W64(0, U32.inc(idx)), einc) :
      {XE.Step.next{XE.State{XE.Regs{sz64, code_va, H.W64(0, ty), argc, XEl.Stack.rsp(), XW.U64.zero(), next_va, _, H.W64(0, nu), H.W64(0, off), H.W64(0, nu), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.FnTab.va(), St.Data.va(), H.W64(0, 4194672), fl11}, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs11, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}} : XE.Step};
     {==}))
  +s11 = step_vs0.next(bss, lo, hi, m_ld, rs11, xb2, rs12, xb2, nxt, 0n, pages, grows, calls, bits1, stdin, stdout, mode,
    Sd.Byte.from_u32(235), By.Puts([215], Nil{}), 13n, 2n,
    XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(215))}, {==}, cs2, h11, +t => {==}, {==})
  +q0:  XE.State = XE.State{rs0,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q1:  XE.State = XE.State{rs1,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q2:  XE.State = XE.State{rs2,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q3:  XE.State = XE.State{rs3,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q4:  XE.State = XE.State{rs4,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q5:  XE.State = XE.State{rs5,  XM.Mem{Vs0(bss, lo, hi), xb,  nxt}, 0n, pages, grows, calls, bits,  stdin, stdout, mode}
  +q9:  XE.State = XE.State{rs9,  XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  +q10: XE.State = XE.State{rs10, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  +q11: XE.State = XE.State{rs11, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  +q12: XE.State = XE.State{rs12, XM.Mem{Vs0(bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls, bits1, stdin, stdout, mode}
  XSt.steps.trans(1n, 11n, q0, q1, q12, s0,
  XSt.steps.trans(1n, 10n, q1, q2, q12, s1,
  XSt.steps.trans(1n, 9n,  q2, q3, q12, s2,
  XSt.steps.trans(1n, 8n,  q3, q4, q12, s3,
  XSt.steps.trans(1n, 7n,  q4, q5, q12, s4,
  XSt.steps.trans(1n, 6n,  q5, q6, q12, s5,
  XSt.steps.trans(1n, 5n,  q6, q7, q12, s6,
  XSt.steps.trans(1n, 4n,  q7, q8, q12, s7,
  XSt.steps.trans(1n, 3n,  q8, q9, q12, s8,
  XSt.steps.trans(1n, 2n,  q9, q10, q12, s9,
  XSt.steps.trans(1n, 1n,  q10, q11, q12, s10, s11)))))))))))

# Base case of .Lfn_loop (2 steps: 0x400149 -> 0x400172 when idx == nu)
def fn_loop.exit(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va: Word(64n),
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +cs: St.CodeSame(xb, m_ld),
  +hc_loop: Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m_ld, H.W64(0, 4194633))) ->
  XSt.Steps(2n,
    XE.State{FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9,
      XW.Flags.sub(64n, H.W64(0, nu), H.W64(0, nu), Word.sub(64n, H.W64(0, nu), H.W64(0, nu))), H.W64(0, 4194674)),
      XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +nxt = XM.Mmap.start()
  +i0 = By.Puts([76, 57, 199], Nil{})
  +i1 = By.Puts([115, 36], Nil{})
  +t1 = By.Puts([72, 139, 6, 139, 86, 8, 72, 141, 78, 16, 73, 137, 249, 73, 193, 225, 4,
    75, 137, 12, 14, 75, 137, 84, 14, 8, 72, 141, 116, 6, 16, 72, 255, 199, 235, 215], Nil{})
  +t0 = K.app(Word(8n), i1, t1)
  +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194633), hc_loop)
  +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194633), H.W64(0, 4194636), {==}, hc_loop)
  +h1 = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194636), c1)
  +fl1 = XW.Flags.sub(64n, H.W64(0, nu), H.W64(0, nu), Word.sub(64n, H.W64(0, nu), H.W64(0, nu)))
  +rs0 = FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9, fl, H.W64(0, 4194633))
  +rs1 = FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9, fl1, H.W64(0, 4194636))
  +rs2 = FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9, fl1, H.W64(0, 4194674))
  +s0 = step_vs0.next(bss, lo, hi, m_ld, rs0, xb, rs1, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(76), By.Puts([57, 199], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{7}, XS.Op.reg{8}}, {==}, cs, h0, +t => {==}, {==})
  +hlt_f: {XW.U64.lt_u(H.W64(0, nu), H.W64(0, nu)) == False{} : Bool} =
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(64n, H.W64(0, nu), H.W64(0, nu)), EQ{}, W.cmp.same(64n, H.W64(0, nu)))
  +s1 = step_vs0.next(bss, lo, hi, m_ld, rs1, xb, rs2, xb, nxt, 0n, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(115), By.Puts([36], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 36)}, {==}, cs, h1, +t => {==},
    (%Equal.sym(Bool, XW.U64.lt_u(H.W64(0, nu), H.W64(0, nu)), False{}, hlt_f) :
      {XE.Exec.jcc.if(Bool.not(_), XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs1, H.W64(0, 4194638)), H.W64(0, 36)) ==
       XE.Step.next{XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  XSt.steps.trans(1n, 1n,
    XE.State{rs0, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    s0, s1)

# Helper for u32 carry(idx, 1) == False when idx < 2^28
def out_zero4(c: Bool) -> {W.out(4n, Word.zero(4n), Word.zero(4n), False{}, c) == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}: {==}

def u32.carry1.of_lt28(idx: U32, h: {U32.is_lt(idx, 268435456) == True{} : Bool}) ->
  {H.carry(idx, 1) == False{} : Bool}:
  match idx h:
    case U32{+w} h0:
      +l28 = Sd.Word.low(28n, 4n, w)
      +eh4 = Mc.lt28.hi4(w, h0)
      +ew: {w == W.cat(28n, 4n, l28, Word.zero(4n)) : Word(32n)} =
        Equal.trans(Word(32n), w, W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), W.cat(28n, 4n, l28, Word.zero(4n)),
          Equal.sym(Word(32n), W.cat(28n, 4n, l28, Sd.Word.high(28n, 4n, w)), w, W.cat.eta(28n, 4n, w)),
          Equal.cong(Word(4n), Word(32n), z => W.cat(28n, 4n, l28, z), Sd.Word.high(28n, 4n, w), Word.zero(4n), eh4))
      +e1: {H.bits(1) == W.cat(28n, 4n, Sd.Word.from_nat(28n, 1n), Word.zero(4n)) : Word(32n)} = {==}
      %Equal.sym(Word(32n), w, W.cat(28n, 4n, l28, Word.zero(4n)), ew) : {W.out(32n, _, H.bits(1), False{}, False{}) == False{} : Bool}
      %Equal.sym(Word(32n), H.bits(1), W.cat(28n, 4n, Sd.Word.from_nat(28n, 1n), Word.zero(4n)), e1) :
        {W.out(32n, W.cat(28n, 4n, l28, Word.zero(4n)), _, False{}, False{}) == False{} : Bool}
      Equal.trans(Bool,
        W.out(32n, W.cat(28n, 4n, l28, Word.zero(4n)), W.cat(28n, 4n, Sd.Word.from_nat(28n, 1n), Word.zero(4n)), False{}, False{}),
        W.out(4n, Word.zero(4n), Word.zero(4n), False{}, W.out(28n, l28, Sd.Word.from_nat(28n, 1n), False{}, False{})),
        False{},
        El.out.cat(28n, 4n, l28, Sd.Word.from_nat(28n, 1n), Word.zero(4n), Word.zero(4n), False{}, False{}),
        out_zero4(W.out(28n, l28, Sd.Word.from_nat(28n, 1n), False{}, False{})))

# CPS unpack helpers & full induction on ss for .Lfn_loop
def fn_loop.bits_split(fb: XW.Flags & List<&2, Bool>, -R: Type,
  k: @+fl: XW.Flags -> @+bs: List<&2, Bool> -> {fb == (fl, bs) : XW.Flags & List<&2, Bool>} -> R) -> R:
  match fb:
    case (+fl, +bs): k(fl, bs, {==})

def IdxBounds(+idx: U32, +bss: U32) -> Data:
  K.P2({U32.is_lt(idx, 268435456) == True{} : Bool},
  K.P2({H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool},
  K.P2({H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool},
  K.P2({H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool},
  K.P2({U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), bss) == True{} : Bool},
       {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), bss) == True{} : Bool})))))

def unpack_idx_bounds(+idx: U32, +bss: U32, -R: Type,
  p: IdxBounds(idx, bss),
  k: @+hlt28: {U32.is_lt(idx, 268435456) == True{} : Bool} ->
     @+hnc: {H.carry(1048576, U32.shln(idx, 4n)) == False{} : Bool} ->
     @+hnc8: {H.carry(U32.add(1048576, U32.shln(idx, 4n)), 8) == False{} : Bool} ->
     @+hnc16: {H.carry(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8) == False{} : Bool} ->
     @+hle_bss8: {U32.is_le(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), bss) == True{} : Bool} ->
     @hle_bss16: {U32.is_le(U32.add(U32.add(U32.add(1048576, U32.shln(idx, 4n)), 8), 8), bss) == True{} : Bool} -> R) -> R:
  (+hlt28, (+hnc, (+hnc8, (+hnc16, (+hle_bss8, hle_bss16))))) = p
  k(hlt28, hnc, hnc8, hnc16, hle_bss8, hle_bss16)

def FnLoopRes(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +nf: Nat, +argc: Word(64n), +e: Mc.Env,
  +xb: XM.Bytes, +va: Word(64n), +idx: U32,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode) -> Data:
  Sigma<&2, &2, XM.Bytes, xb_e =>
  Sigma<&2, &2, Word(64n), va_e =>
  Sigma<&2, &2, Word(64n), r0_e =>
  Sigma<&2, &2, Word(64n), r1_e =>
  Sigma<&2, &2, Word(64n), r2_e =>
  Sigma<&2, &2, Word(64n), r9_e =>
  Sigma<&2, &2, XW.Flags, fl_e =>
  Sigma<&2, &2, List<&2, Bool>, bits_e =>
    K.P2(
      XSt.Steps(Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, ss))),
        XE.State{FnLoop.rs(U32.from_nat(nf), argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)),
          XM.Mem{Vs0(Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e)), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
        XE.State{FnLoop.rs(U32.from_nat(nf), argc, va_e, U32.from_nat(nf), r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)),
          XM.Mem{Vs0(Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e)), xb_e, XM.Mmap.start()}, 0n, pages, grows, calls, bits_e, stdin, stdout, mode}),
    K.P2(
      FnWriteEq(xb, xb_e, U32.add(1048576, U32.shln(idx, 4n))),
      Wd.SlotsAt(e, xb_e, ss, n, va, idx)))>>>>>>>>

def unpack_fn_loop(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +nf: Nat, +argc: Word(64n), +e: Mc.Env,
  +xb: XM.Bytes, +va: Word(64n), +idx: U32,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode, -R: Type,
  res: FnLoopRes(ss, n, nf, argc, e, xb, va, idx, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode),
  k: @+xb_e: XM.Bytes -> @+va_e: Word(64n) -> @+r0_e: Word(64n) -> @+r1_e: Word(64n) -> @+r2_e: Word(64n) -> @+r9_e: Word(64n) ->
     @+fl_e: XW.Flags -> @+bits_e: List<&2, Bool> ->
     @+hst: XSt.Steps(Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, ss))),
       XE.State{FnLoop.rs(U32.from_nat(nf), argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)),
         XM.Mem{Vs0(Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e)), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
       XE.State{FnLoop.rs(U32.from_nat(nf), argc, va_e, U32.from_nat(nf), r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)),
         XM.Mem{Vs0(Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e)), xb_e, XM.Mmap.start()}, 0n, pages, grows, calls, bits_e, stdin, stdout, mode}) ->
     @+hw: FnWriteEq(xb, xb_e, U32.add(1048576, U32.shln(idx, 4n))) ->
     Wd.SlotsAt(e, xb_e, ss, n, va, idx) -> R) -> R:
  (+xb_e, (+va_e, (+r0_e, (+r1_e, (+r2_e, (+r9_e, (+fl_e, (+bits_e, (+hst, (+hw, hsat)))))))))) = res
  k(xb_e, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, bits_e, hst, hw, hsat)

def fn_loop.go(ss: List<&2, Sl.Slot>, +n: Nu.Nums, +nf: Nat, +argc: Word(64n), +e: Mc.Env,
  +xb: XM.Bytes, +va: Word(64n), +idx: U32,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r9: Word(64n), +fl: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hnf: {N.fits(27n, nf) == True{} : Bool},
  +esum: {Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, ss)) == nf : Nat},
  +hbss: {U32.is_le(Md.Bss.memsz(U32.from_nat(nf)), Mc.Env.bss(e)) == True{} : Bool},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hc_loop: Mc.CodeSpan(Stub.fn_loop(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4194633)),
  +hc_slots: Mc.CodeSpan(Lb.Slots.bytes(ss, n, Nil{}), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), va)) ->
  FnLoopRes(ss, n, nf, argc, e, xb, va, idx, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode):
  match ss esum hc_slots:
    case Nil{} es0 _:
      +nu = U32.from_nat(nf)
      +bss = Mc.Env.bss(e)
      +lo = Mc.Env.lo(e)
      +hi = Mc.Env.hi(e)
      +m_ld = Mc.Env.m0(e)
      +eidx_nat: {U32.to_nat(idx) == nf : Nat} =
        Equal.trans(Nat, U32.to_nat(idx), Nat.add(U32.to_nat(idx), 0n), nf,
          Equal.sym(Nat, Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx), K.add.zero(U32.to_nat(idx))), es0)
      +eidx_nu: {idx == nu : U32} =
        Equal.trans(U32, idx, U32.from_nat(U32.to_nat(idx)), nu,
          Equal.sym(U32, U32.from_nat(U32.to_nat(idx)), idx, Op.u32.from_to_nat(idx)),
          Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(idx), nf, eidx_nat))
      +fl_e = XW.Flags.sub(64n, H.W64(0, nu), H.W64(0, nu), Word.sub(64n, H.W64(0, nu), H.W64(0, nu)))
      +hst = fn_loop.exit(nu, argc, bss, lo, hi, m_ld, xb, va, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode, cs, hc_loop)
      (xb, (va, (r0, (r1, (r2, (r9, (fl_e, (bits,
        ((%Equal.sym(U32, idx, nu, eidx_nu) :
            XSt.Steps(2n,
              XE.State{FnLoop.rs(nu, argc, va, _, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
              XE.State{FnLoop.rs(nu, argc, va, nu, r0, r1, r2, r9, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}); hst),
         (fn_write.refl(xb, U32.add(1048576, U32.shln(idx, 4n))), Unit{}))))))))))
    case Con{+s, +rest} es0 hcs0:
      +nu = U32.from_nat(nf)
      +bss = Mc.Env.bss(e)
      +lo = Mc.Env.lo(e)
      +hi = Mc.Env.hi(e)
      +m_ld = Mc.Env.m0(e)
      +hnf32: {N.fits(32n, nf) == True{} : Bool} = N.fits.more(27n, 5n, nf, hnf)
      +enf_nat: {U32.to_nat(nu) == nf : Nat} = I.to.from(nf, hnf32)
      +hinc_le: {Nat.is_le(1n+U32.to_nat(idx), nf) == True{} : Bool} =
        (%es0 : {Nat.is_le(1n+U32.to_nat(idx), _) == True{} : Bool};
         %Equal.sym(Nat, Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sl.Slot, rest)), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)), K.add.succ(U32.to_nat(idx), List.length(&2, Sl.Slot, rest))) :
          {Nat.is_le(1n+U32.to_nat(idx), _) == True{} : Bool};
         K.le.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)))
      +hlt_nat: {Nat.is_lt(U32.to_nat(idx), nf) == True{} : Bool} = K.le.lt(U32.to_nat(idx), nf, hinc_le)
      +hlt_nu: {U32.is_lt(idx, nu) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(idx, nu), Nat.is_lt(U32.to_nat(idx), U32.to_nat(nu)), Wd.u32.lt.to_nat_eq(idx, nu)) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(nu), nf, enf_nat) : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool}; hlt_nat)
      +hfit_inc: {N.fits(32n, 1n+U32.to_nat(idx)) == True{} : Bool} = N.fits.le(32n, 1n+U32.to_nat(idx), nf, hinc_le, hnf32)
      +einc_nat: {U32.to_nat(U32.inc(idx)) == 1n+U32.to_nat(idx) : Nat} = Wd.u32.inc.to_nat_of_fits(idx, hfit_inc)
      +esum_next: {Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sl.Slot, rest)) == nf : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Sl.Slot, rest)),
          1n+Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)), nf,
          Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Sl.Slot, rest)), U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc_nat),
          Equal.trans(Nat, 1n+Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)),
            Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sl.Slot, rest)), nf,
            Equal.sym(Nat, Nat.add(U32.to_nat(idx), 1n+List.length(&2, Sl.Slot, rest)), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Sl.Slot, rest)), K.add.succ(U32.to_nat(idx), List.length(&2, Sl.Slot, rest))),
            es0))
      +hcs_app: Mc.CodeSpan(K.app(Word(8n), Lb.Slot.piece(s, n, Nil{}), Lb.Slots.bytes(rest, n, Nil{})), bss, lo, hi, m_ld, va) =
        (%Lb.slot.piece.app(s, n, Lb.Slots.bytes(rest, n, Nil{})) : Mc.CodeSpan(_, bss, lo, hi, m_ld, va); hcs0)
      +next_va = Word.add(64n, va, XW.U64.from_nat(List.length(&2, Word(8n), Lb.Slot.piece(s, n, Nil{}))))
      +hc_piece = cs.l(Lb.Slot.piece(s, n, Nil{}), Lb.Slots.bytes(rest, n, Nil{}), bss, lo, hi, m_ld, va, hcs_app)
      +hc_rest = cs.r(Lb.Slot.piece(s, n, Nil{}), Lb.Slots.bytes(rest, n, Nil{}), bss, lo, hi, m_ld, va, next_va, {==}, hcs_app)
      +hc_code = code_span.slot_code(s, n, bss, lo, hi, m_ld, va, hc_piece)
      +off = U32.shln(idx, 4n)
      +a1_lo = U32.add(1048576, off)
      +a2_lo = U32.add(a1_lo, 8)
      +a2_lo_alt = U32.add(1048576, U32.add(off, 8))
      +ea2_eq: {a2_lo == a2_lo_alt : U32} = Sm.u32.add.assoc(1048576, off, 8)
      +next_off = U32.add(1048576, U32.shln(U32.inc(idx), 4n))
      +enext_off: {next_off == U32.add(a2_lo, 8) : U32} =
        Equal.trans(U32,
          U32.add(1048576, U32.shln(U32.inc(idx), 4n)),
          U32.add(1048576, U32.add(U32.add(off, 8), 8)),
          U32.add(a2_lo, 8),
          Equal.cong(U32, U32, z => U32.add(1048576, z), U32.shln(U32.inc(idx), 4n), U32.add(U32.add(off, 8), 8), shl4.inc(idx)),
          Equal.trans(U32,
            U32.add(1048576, U32.add(U32.add(off, 8), 8)),
            U32.add(U32.add(1048576, U32.add(off, 8)), 8),
            U32.add(a2_lo, 8),
            Equal.sym(U32, U32.add(U32.add(1048576, U32.add(off, 8)), 8), U32.add(1048576, U32.add(U32.add(off, 8), 8)), Sm.u32.add.assoc(1048576, U32.add(off, 8), 8)),
            Equal.cong(U32, U32, z => U32.add(z, 8), a2_lo_alt, a2_lo, Equal.sym(U32, a2_lo, a2_lo_alt, ea2_eq))))
      +code_va = Word.add(64n, va, XW.U64.from_nat(16n))
      +ty = Lb.Slot.t_out(s)
      +xb1 = St.Bytes.store64(xb, H.W64(256, a1_lo), code_va)
      +xb2 = St.Bytes.store64(xb1, H.W64(256, a2_lo), H.W64(0, ty))
      +ha1 = Op.u32.aligned8.add(1048576, off, ({==}, ({==}, {==})), Op.u32.aligned8.shl4(idx))
      +ha2 = Op.u32.aligned8.add(a1_lo, 8, ha1, ({==}, ({==}, {==})))
      unpack_idx_bounds(idx, bss,
        FnLoopRes(Con{s, rest}, n, nf, argc, e, xb, va, idx, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode),
        Sm.fntab.idx_bounds(idx, nf, bss, hnf, hlt_nu, hbss),
        +hlt28 => +hnc => +hnc8 => +hnc16 => +hle_bss8 => hle_bss16 =>
          +hnc_inc = u32.carry1.of_lt28(idx, hlt28)
          +hlt_a1_a2: {U32.is_lt(a1_lo, a2_lo) == True{} : Bool} = u32.add8_lt(a1_lo, hnc8)
          +hlt_a2_nx: {U32.is_lt(a2_lo, next_off) == True{} : Bool} =
            (%Equal.sym(U32, next_off, U32.add(a2_lo, 8), enext_off) : {U32.is_lt(a2_lo, _) == True{} : Bool};
             u32.add8_lt(a2_lo, hnc16))
          +hlt_a1_nx: {U32.is_lt(a1_lo, next_off) == True{} : Bool} =
            Op.u32.lt_le_lt(a1_lo, a2_lo, next_off, hlt_a1_a2, u32.lt_to_le(a2_lo, next_off, hlt_a2_nx))
          +hw12: FnWriteEq(xb, xb2, a1_lo) =
            fn_write.put(xb, xb1, a1_lo, a2_lo, H.W64(0, ty),
              fn_write.put(xb, xb, a1_lo, a1_lo, code_va, fn_write.refl(xb, a1_lo), ha1, Op.u32.le.refl(a1_lo)),
              ha2, u32.lt_to_le(a1_lo, a2_lo, hlt_a1_a2))
          +cs2 = fn_write.code_same(xb, xb2, m_ld, a1_lo, cs, hw12)
          fn_loop.bits_split(XW.Bits.flags(bits),
            FnLoopRes(Con{s, rest}, n, nf, argc, e, xb, va, idx, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode),
            +fl_shl => +bits1 => +efb =>
              +fl_it = XW.Flags.inc(64n, H.W64(0, idx), Word.add(64n, H.W64(0, idx), XW.U64.one()), XE.Flags.cf(fl_shl))
              +hst_it = fn_loop.iter.go(s, n, nu, argc, bss, lo, hi, m_ld, xb, va, idx, r0, r1, r2, r9, fl,
                pages, grows, calls, bits, stdin, stdout, mode, fl_shl, bits1, efb,
                hlt_nu, hlt28, hnc, hnc8, hnc16, hle_bss8, hle_bss16, hnc_inc, cs, hc_loop, hc_piece)
              +rec = fn_loop.go(rest, n, nf, argc, e, xb2, next_va, U32.inc(idx),
                XW.U64.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))), code_va, H.W64(0, ty), H.W64(0, off), fl_it,
                pages, grows, calls, bits1, stdin, stdout, mode, hnf, esum_next, hbss, cs2, hc_loop, hc_rest)
              unpack_fn_loop(rest, n, nf, argc, e, xb2, next_va, U32.inc(idx),
                XW.U64.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))), code_va, H.W64(0, ty), H.W64(0, off), fl_it,
                pages, grows, calls, bits1, stdin, stdout, mode,
                FnLoopRes(Con{s, rest}, n, nf, argc, e, xb, va, idx, r0, r1, r2, r9, fl, pages, grows, calls, bits, stdin, stdout, mode),
                rec,
                +xb_e => +va_e => +r0_e => +r1_e => +r2_e => +r9_e => +fl_e => +bits_e => +hst_r => +hw_r => hsat_r =>
                  +e_steps: {Nat.add(12n, Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))) == Nat.add(2n, Nat.mul(12n, 1n+List.length(&2, Sl.Slot, rest))) : Nat} =
                    Equal.trans(Nat,
                      Nat.add(12n, Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                      Nat.add(2n, Nat.add(12n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                      Nat.add(2n, Nat.mul(12n, 1n+List.length(&2, Sl.Slot, rest))),
                      Equal.trans(Nat,
                        Nat.add(12n, Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                        Nat.add(Nat.add(12n, 2n), Nat.mul(12n, List.length(&2, Sl.Slot, rest))),
                        Nat.add(2n, Nat.add(12n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                        Equal.sym(Nat, Nat.add(Nat.add(12n, 2n), Nat.mul(12n, List.length(&2, Sl.Slot, rest))), Nat.add(12n, Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))), K.add.assoc(12n, 2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                        K.add.assoc(2n, 12n, Nat.mul(12n, List.length(&2, Sl.Slot, rest)))),
                      Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(12n, Nat.mul(12n, List.length(&2, Sl.Slot, rest))), Nat.mul(12n, 1n+List.length(&2, Sl.Slot, rest)),
                        Equal.sym(Nat, Nat.mul(12n, 1n+List.length(&2, Sl.Slot, rest)), Nat.add(12n, Nat.mul(12n, List.length(&2, Sl.Slot, rest))), Ca.nat.mul.succ_r(12n, List.length(&2, Sl.Slot, rest)))))
                  +hst_all: XSt.Steps(Nat.add(2n, Nat.mul(12n, 1n+List.length(&2, Sl.Slot, rest))),
                    XE.State{FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
                    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb_e, XM.Mmap.start()}, 0n, pages, grows, calls, bits_e, stdin, stdout, mode}) =
                    (%e_steps : XSt.Steps(_,
                      XE.State{FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
                      XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb_e, XM.Mmap.start()}, 0n, pages, grows, calls, bits_e, stdin, stdout, mode});
                     XSt.steps.trans(12n, Nat.add(2n, Nat.mul(12n, List.length(&2, Sl.Slot, rest))),
                       XE.State{FnLoop.rs(nu, argc, va, idx, r0, r1, r2, r9, fl, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
                       XE.State{FnLoop.rs(nu, argc, next_va, U32.inc(idx), XW.U64.from_nat(List.length(&2, Word(8n), Wd.Slot.code(s, n))), code_va, H.W64(0, ty), H.W64(0, off), fl_it, H.W64(0, 4194633)), XM.Mem{Vs0(bss, lo, hi), xb2, XM.Mmap.start()}, 0n, pages, grows, calls, bits1, stdin, stdout, mode},
                       XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb_e, XM.Mmap.start()}, 0n, pages, grows, calls, bits_e, stdin, stdout, mode},
                       hst_it, hst_r))
                  +efn1_2: {St.Bytes.load64(xb2, H.W64(256, a1_lo)) == code_va : Word(64n)} =
                    Equal.trans(Word(64n), St.Bytes.load64(xb2, H.W64(256, a1_lo)), St.Bytes.load64(xb1, H.W64(256, a1_lo)), code_va,
                      St.load64.store64.ne_aligned(xb1, H.W64(256, a2_lo), H.W64(256, a1_lo), H.W64(0, ty), ha2, ha1,
                        u64.eq_false.of_ne(H.W64(256, a2_lo), H.W64(256, a1_lo),
                          e => u64.ne.of_lo_lt(256, a1_lo, a2_lo, hlt_a1_a2)(Equal.sym(Word(64n), H.W64(256, a2_lo), H.W64(256, a1_lo), e)))),
                      St.load64.store64.eq(xb, H.W64(256, a1_lo), code_va))
                  +efn2_2: {St.Bytes.load64(xb2, H.W64(256, a2_lo)) == H.W64(0, ty) : Word(64n)} =
                    St.load64.store64.eq(xb1, H.W64(256, a2_lo), H.W64(0, ty))
                  +efn1: {St.Bytes.load64(xb_e, H.W64(256, a1_lo)) == code_va : Word(64n)} =
                    Equal.trans(Word(64n), St.Bytes.load64(xb_e, H.W64(256, a1_lo)), St.Bytes.load64(xb2, H.W64(256, a1_lo)), code_va,
                      fn_write.load64_lt(xb2, xb_e, next_off, a1_lo, ha1, hlt_a1_nx, hw_r), efn1_2)
                  +efn2: {St.Bytes.load64(xb_e, H.W64(256, a2_lo_alt)) == H.W64(0, ty) : Word(64n)} =
                    (%ea2_eq : {St.Bytes.load64(xb_e, H.W64(256, _)) == H.W64(0, ty) : Word(64n)};
                     Equal.trans(Word(64n), St.Bytes.load64(xb_e, H.W64(256, a2_lo)), St.Bytes.load64(xb2, H.W64(256, a2_lo)), H.W64(0, ty),
                       fn_write.load64_lt(xb2, xb_e, next_off, a2_lo, ha2, hlt_a2_nx, hw_r), efn2_2))
                  +hw_all = fn_write.trans(xb, xb2, xb_e, a1_lo, hw12,
                    fn_write.widen(xb2, xb_e, a1_lo, next_off, u32.lt_to_le(a1_lo, next_off, hlt_a1_nx), hw_r))
                  (xb_e, (va_e, (r0_e, (r1_e, (r2_e, (r9_e, (fl_e, (bits_e,
                    (hst_all, (hw_all, ((efn1, efn2), (hc_code, hsat_r)))))))))))))))

# ---------------------------------------------------------------------------
# 5. Initial mmap(17) + mmap(1) (0x400172..0x4001d5) & start.to_branch
# ---------------------------------------------------------------------------

def step_vk.next(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +rs1: XE.Regs, +xb1: XM.Bytes, +nxt1: Word(64n), +depth1: Nat,
  +rs2: XE.Regs, +xb2: XM.Bytes, +nxt2: Word(64n), +depth2: Nat, +vk2: VmaKind,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat, +ins: XS.Instr,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  +cs: St.CodeSame(xb1, m0),
  +hc: Mc.CodeSpan(Con{b0, rest}, bss, lo, hi, m0, XE.Regs.rip(rs1)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) == Some{XD.Decoded{len, ins}} : Maybe<&2, XD.Decoded>},
  hexec: {XE.Exec.instr(ins,
      XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb1, nxt1}, depth1, pages, grows, calls, bits, stdin, stdout, mode},
      XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len))),
      XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb1, nxt1}, bits) ==
    XE.Step.next{XE.State{rs2, XM.Mem{VmaKind.vs(vk2, bss, lo, hi), xb2, nxt2}, depth2, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}) ->
  XSt.Steps(1n,
    XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb1, nxt1}, depth1, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{rs2, XM.Mem{VmaKind.vs(vk2, bss, lo, hi), xb2, nxt2}, depth2, pages, grows, calls, bits, stdin, stdout, mode}):
  +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb1, nxt1}, depth1, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{rs2, XM.Mem{VmaKind.vs(vk2, bss, lo, hi), xb2, nxt2}, depth2, pages, grows, calls, bits, stdin, stdout, mode}
  XSt.steps.one(q1, q2,
    Equal.trans(XE.Step,
      XE.Exec.step(q1),
      XE.Exec.instr(ins, q1, XE.Regs.set_rip(rs1, Word.add(64n, XE.Regs.rip(rs1), XW.U64.from_nat(len))),
        XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb1, nxt1}, bits),
      XE.Step.next{q2},
      step.raw(vk, bss, lo, hi, m0, rs1, xb1, nxt1, depth1, pages, grows, calls, bits, stdin, stdout, mode,
        b0, rest, r, len, ins, e15, cs, hc, hdec),
      hexec))

def xor32_self(+x: Word(64n)) -> {Word.xor(32n, XW.U64.lo32(XW.U64.zext32(x)), XW.U64.lo32(XW.U64.zext32(x))) == Word.zero(32n) : Word(32n)}:
  Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(x)))

def limit_le_pages(+n: U32, +pages: Word(64n), hn: {U32.is_le(n, 65536) == True{} : Bool}) ->
  {XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XE.Sys.limit_bytes(pages)) == U32.is_le(n, Ex.Wasm.limit32(pages, None{})) : Bool}:
  Equal.trans(Bool,
    XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XE.Sys.limit_bytes(pages)),
    XW.U64.le_u(XMm.Shl16(H.W64(0, n)), XMm.Shl16(H.W64(0, Ex.Wasm.limit32(pages, None{})))),
    U32.is_le(n, Ex.Wasm.limit32(pages, None{})),
    Equal.cong(Word(64n), Bool, z => XW.U64.le_u(XMm.Shl16(H.W64(0, n)), z),
      XE.Sys.limit_bytes(pages), XMm.Shl16(H.W64(0, Ex.Wasm.limit32(pages, None{}))), Ct.limit_bytes.eq(pages)),
    Ct.shl16.le_u.u32(n, Ex.Wasm.limit32(pages, None{}), hn, Ct.wasm_limit32.le_65536(pages)))

# Concrete register state entering Stub.branch (0x4001d6) after both initial mmaps succeed
def Branch.rs(+argc: Word(64n)) -> XE.Regs:
  +fl = XW.Flags.sub(64n, St.Flat.va(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, St.Flat.va(), XW.U64.sext32(H.bits(4294963201))))
  XE.Regs{
    St.Flat.va(), H.W64(0, 4194759), H.W64(0, 3), argc, XEl.Stack.rsp(), XW.U64.zero(),
    H.W64(0, 65536), XW.U64.zero(), XW.U64.sext32(H.bits(4294967295)), XW.U64.zero(),
    H.W64(0, 34), XW.U64.zero(), St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(),
    H.W64(0, 4194774), fl
  }

def branch.pinned(+argc: Word(64n)) -> Iv.PinnedRegs(Branch.rs(argc), XEl.Stack.rsp(), XW.U64.zero()):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# Prefix of mmap1 (7 steps: 0x400172 -> 0x400193, ready for syscall 9 with len = 0x110000)
def Mmaps.rs1_pre(+argc: Word(64n), +r1_e: Word(64n)) -> XE.Regs:
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  XE.Regs{
    H.W64(0, 9), r1_e, H.W64(0, 3), argc, XEl.Stack.rsp(), XW.U64.zero(),
    H.W64(0, 1114112), XW.U64.zero(), XW.U64.sext32(H.bits(4294967295)), XW.U64.zero(),
    H.W64(0, 34), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.FnTab.va(), St.Data.va(),
    H.W64(0, 4194707), flz
  }

def mmaps.pre1(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va_e: Word(64n), +r0_e: Word(64n), +r1_e: Word(64n), +r2_e: Word(64n), +r9_e: Word(64n), +fl_e: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +cs: St.CodeSame(xb, m_ld),
  +hc_mm: Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m_ld, H.W64(0, 4194674))) ->
  XSt.Steps(7n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Mmaps.rs1_pre(argc, r1_e), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  +m1 = XW.U64.sext32(H.bits(4294967295))
  +i0 = By.Puts([49, 255], Nil{})
  +i1 = By.Puts([190, 0, 0, 17, 0], Nil{})
  +i2 = By.Puts([186, 3, 0, 0, 0], Nil{})
  +i3 = By.Puts([65, 186, 34, 0, 0, 0], Nil{})
  +i4 = By.Puts([73, 199, 192, 255, 255, 255, 255], Nil{})
  +i5 = By.Puts([69, 49, 201], Nil{})
  +i6 = By.Puts([184, 9, 0, 0, 0], Nil{})
  +tail = By.Puts([
    15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 97, 2, 0, 0, 73, 137, 196,
    49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197
  ], Nil{})
  +t6 = tail
  +t5 = K.app(Word(8n), i6, t6)
  +t4 = K.app(Word(8n), i5, t5)
  +t3 = K.app(Word(8n), i4, t4)
  +t2 = K.app(Word(8n), i3, t3)
  +t1 = K.app(Word(8n), i2, t2)
  +t0 = K.app(Word(8n), i1, t1)
  +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194674), hc_mm)
  +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194674), H.W64(0, 4194676), {==}, hc_mm)
  +h1 = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194676), c1)
  +c2 = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194676), H.W64(0, 4194681), {==}, c1)
  +h2 = cs.l(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194681), c2)
  +c3 = cs.r(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194681), H.W64(0, 4194686), {==}, c2)
  +h3 = cs.l(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194686), c3)
  +c4 = cs.r(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194686), H.W64(0, 4194692), {==}, c3)
  +h4 = cs.l(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194692), c4)
  +c5 = cs.r(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194692), H.W64(0, 4194699), {==}, c4)
  +h5 = cs.l(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194699), c5)
  +c6 = cs.r(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194699), H.W64(0, 4194702), {==}, c5)
  +h6 = cs.l(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4194702), c6)
  +rs0 = FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674))
  +rs1: XE.Regs = XE.Regs{r0_e, r1_e, r2_e, argc, rsp, z, va_e, z, H.W64(0, nu), r9_e, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194676), flz}
  +rs2: XE.Regs = XE.Regs{r0_e, r1_e, r2_e, argc, rsp, z, H.W64(0, 1114112), z, H.W64(0, nu), r9_e, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194681), flz}
  +rs3: XE.Regs = XE.Regs{r0_e, r1_e, H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, H.W64(0, nu), r9_e, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194686), flz}
  +rs4: XE.Regs = XE.Regs{r0_e, r1_e, H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, H.W64(0, nu), r9_e, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194692), flz}
  +rs5: XE.Regs = XE.Regs{r0_e, r1_e, H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, r9_e, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194699), flz}
  +rs6: XE.Regs = XE.Regs{r0_e, r1_e, H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194702), flz}
  +rs7 = Mmaps.rs1_pre(argc, r1_e)
  +s0 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(49), By.Puts([255], Nil{}), 13n, 2n,
    XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs, h0, +t => {==},
    (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(H.W64(0, nu))), XW.U64.lo32(XW.U64.zext32(H.W64(0, nu)))), Word.zero(32n), xor32_self(H.W64(0, nu))) :
      {XE.Step.next{XE.State{XE.Regs{r0_e, r1_e, r2_e, argc, rsp, z, va_e, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), H.W64(0, nu), r9_e, H.W64(0, nu), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194676), XW.Flags.logic(32n, _)}, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +s1 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(190), By.Puts([0, 0, 17, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{6}, H.W64(0, 1114112)}, {==}, cs, h1, +t => {==}, {==})
  +s2 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(186), By.Puts([3, 0, 0, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{2}, H.W64(0, 3)}, {==}, cs, h2, +t => {==}, {==})
  +s3 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(65), By.Puts([186, 34, 0, 0, 0], Nil{}), 9n, 6n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, H.W64(0, 34)}, {==}, cs, h3, +t => {==}, {==})
  +s4 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs4, xb, nxt, 0n, rs5, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([199, 192, 255, 255, 255, 255], Nil{}), 8n, 7n,
    XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{8}, m1}, {==}, cs, h4, +t => {==}, {==})
  +s5 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs5, xb, nxt, 0n, rs6, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(69), By.Puts([49, 201], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{9}, XS.Op.reg{9}}, {==}, cs, h5, +t => {==},
    (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r9_e)), XW.U64.lo32(XW.U64.zext32(r9_e))), Word.zero(32n), xor32_self(r9_e)) :
      {XE.Step.next{XE.State{XE.Regs{r0_e, r1_e, H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194702), XW.Flags.logic(32n, _)}, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{XE.State{rs6, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}} : XE.Step}; {==}))
  +s6 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs6, xb, nxt, 0n, rs7, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(184), By.Puts([9, 0, 0, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, H.W64(0, 9)}, {==}, cs, h6, +t => {==}, {==})
  +q0: XE.State = XE.State{rs0, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{rs1, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{rs2, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{rs3, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q4: XE.State = XE.State{rs4, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q5: XE.State = XE.State{rs5, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q6: XE.State = XE.State{rs6, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q7: XE.State = XE.State{rs7, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  XSt.steps.trans(1n, 6n, q0, q1, q7, s0,
  XSt.steps.trans(1n, 5n, q1, q2, q7, s1,
  XSt.steps.trans(1n, 4n, q2, q3, q7, s2,
  XSt.steps.trans(1n, 3n, q3, q4, q7, s3,
  XSt.steps.trans(1n, 2n, q4, q5, q7, s4,
  XSt.steps.trans(1n, 1n, q5, q6, q7, s5, s6))))))

# Case 1: pages < 17 -> mmap1 returns -ENOMEM and jae jumps to .Lexit1 (0x400402) in 10 steps total
def Mmaps.rs_oom(+argc: Word(64n)) -> XE.Regs:
  +fl = XW.Flags.sub(64n, XE.Err.enomem(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, XE.Err.enomem(), XW.U64.sext32(H.bits(4294963201))))
  XE.Regs{
    XE.Err.enomem(), H.W64(0, 4194709), H.W64(0, 3), argc, XEl.Stack.rsp(), XW.U64.zero(),
    H.W64(0, 1114112), XW.U64.zero(), XW.U64.sext32(H.bits(4294967295)), XW.U64.zero(),
    H.W64(0, 34), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), St.FnTab.va(), St.Data.va(),
    H.W64(0, 4195330), fl
  }

def mmaps.oom(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va_e: Word(64n), +r0_e: Word(64n), +r1_e: Word(64n), +r2_e: Word(64n), +r9_e: Word(64n), +fl_e: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hoom: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == False{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_mm: Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m_ld, H.W64(0, 4194674))) ->
  XSt.Steps(10n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Mmaps.rs_oom(argc), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  +m1 = XW.U64.sext32(H.bits(4294967295))
  +pre = By.Puts([
    49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0
  ], Nil{})
  +i7 = By.Puts([15, 5], Nil{})
  +i8 = By.Puts([72, 61, 1, 240, 255, 255], Nil{})
  +i9 = By.Puts([15, 131, 97, 2, 0, 0], Nil{})
  +tail = By.Puts([
    73, 137, 196,
    49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197
  ], Nil{})
  +t9 = tail
  +t8 = K.app(Word(8n), i9, t9)
  +t7 = K.app(Word(8n), i8, t8)
  +c7 = cs.r(pre, K.app(Word(8n), i7, t7), bss, lo, hi, m_ld, H.W64(0, 4194674), H.W64(0, 4194707), {==}, hc_mm)
  +h7 = cs.l(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194707), c7)
  +c8 = cs.r(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194707), H.W64(0, 4194709), {==}, c7)
  +h8 = cs.l(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194709), c8)
  +c9 = cs.r(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194709), H.W64(0, 4194715), {==}, c8)
  +h9 = cs.l(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194715), c9)
  +rs7 = Mmaps.rs1_pre(argc, r1_e)
  +rs8: XE.Regs = XE.Regs{XE.Err.enomem(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194709), flz}
  +fl9 = XW.Flags.sub(64n, XE.Err.enomem(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, XE.Err.enomem(), XW.U64.sext32(H.bits(4294963201))))
  +rs9: XE.Regs = XE.Regs{XE.Err.enomem(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194715), fl9}
  +rs10 = Mmaps.rs_oom(argc)
  +hfit_f: {XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)) == False{} : Bool} =
    Equal.trans(Bool, XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)), U32.is_le(17, Ex.Wasm.limit32(pages, None{})), False{},
      limit_le_pages(17, pages, {==}), hoom)
  +q7: XE.State = XE.State{rs7, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q8: XE.State = XE.State{rs8, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q9: XE.State = XE.State{rs9, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q10: XE.State = XE.State{rs10, XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s_pre = mmaps.pre1(nu, argc, bss, lo, hi, m_ld, xb, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, pages, grows, calls, bits, stdin, stdout, mode, cs, hc_mm)
  +s7 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs7, xb, nxt, 0n, rs8, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs, h7, +t => {==},
    (%Equal.sym(Bool, XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)), False{}, hfit_f) :
      {XE.Sys.mmap.fit(_, XE.State{XE.Regs.set_rip(rs7, H.W64(0, 4194709)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs7, H.W64(0, 4194709)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, H.W64(0, 1114112)) == XE.Step.next{q8} : XE.Step}; {==}))
  +s8 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs8, xb, nxt, 0n, rs9, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([61, 1, 240, 255, 255], Nil{}), 9n, 6n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext32(H.bits(4294963201))}, {==}, cs, h8, +t => {==}, {==})
  +s9 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs9, xb, nxt, 0n, rs10, xb, nxt, 0n, VK.vs0{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([131, 97, 2, 0, 0], Nil{}), 9n, 6n,
    XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 609)}, {==}, cs, h9, +t => {==}, {==})
  XSt.steps.trans(7n, 3n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    q7, q10, s_pre,
    XSt.steps.trans(1n, 2n, q7, q8, q10, s7, XSt.steps.trans(1n, 1n, q8, q9, q10, s8, s9)))

# Case 2: pages >= 17 -> both mmap(17) and mmap(1) succeed, reaching Branch.rs at 0x4001d6 in 22 steps
def Mmaps.rs2_start(+argc: Word(64n)) -> XE.Regs:
  +fl = XW.Flags.sub(64n, St.Heap.va(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, St.Heap.va(), XW.U64.sext32(H.bits(4294963201))))
  XE.Regs{
    St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, XEl.Stack.rsp(), XW.U64.zero(),
    H.W64(0, 1114112), XW.U64.zero(), XW.U64.sext32(H.bits(4294967295)), XW.U64.zero(),
    H.W64(0, 34), XW.U64.zero(), St.Heap.va(), XW.U64.zero(), St.FnTab.va(), St.Data.va(),
    H.W64(0, 4194724), fl
  }

def mmaps.ok_part1(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va_e: Word(64n), +r0_e: Word(64n), +r1_e: Word(64n), +r2_e: Word(64n), +r9_e: Word(64n), +fl_e: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hok17: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == True{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_mm: Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m_ld, H.W64(0, 4194674))) ->
  XSt.Steps(11n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Mmaps.rs2_start(argc), XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +rsp = XEl.Stack.rsp()
  +nxt = XM.Mmap.start()
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  +m1 = XW.U64.sext32(H.bits(4294967295))
  +pre = By.Puts([
    49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0
  ], Nil{})
  +i7  = By.Puts([15, 5], Nil{})
  +i8  = By.Puts([72, 61, 1, 240, 255, 255], Nil{})
  +i9  = By.Puts([15, 131, 97, 2, 0, 0], Nil{})
  +i10 = By.Puts([73, 137, 196], Nil{})
  +tail = By.Puts([
    49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197
  ], Nil{})
  +t10 = tail
  +t9 = K.app(Word(8n), i10, t10)
  +t8 = K.app(Word(8n), i9, t9)
  +t7 = K.app(Word(8n), i8, t8)
  +c7 = cs.r(pre, K.app(Word(8n), i7, t7), bss, lo, hi, m_ld, H.W64(0, 4194674), H.W64(0, 4194707), {==}, hc_mm)
  +h7  = cs.l(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194707), c7)
  +c8  = cs.r(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194707), H.W64(0, 4194709), {==}, c7)
  +h8  = cs.l(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194709), c8)
  +c9  = cs.r(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194709), H.W64(0, 4194715), {==}, c8)
  +h9  = cs.l(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194715), c9)
  +c10 = cs.r(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194715), H.W64(0, 4194721), {==}, c9)
  +h10 = cs.l(i10, t10, bss, lo, hi, m_ld, H.W64(0, 4194721), c10)
  +rs7 = Mmaps.rs1_pre(argc, r1_e)
  +rs8: XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194709), flz}
  +fl9 = XW.Flags.sub(64n, St.Heap.va(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, St.Heap.va(), XW.U64.sext32(H.bits(4294963201))))
  +rs9: XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194715), fl9}
  +rs10: XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, z, z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194721), fl9}
  +rs11 = Mmaps.rs2_start(argc)
  +hfit_t: {XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)) == True{} : Bool} =
    Equal.trans(Bool, XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)), U32.is_le(17, Ex.Wasm.limit32(pages, None{})), True{},
      limit_le_pages(17, pages, {==}), hok17)
  +q7:  XE.State = XE.State{rs7,  XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q8:  XE.State = XE.State{rs8,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q9:  XE.State = XE.State{rs9,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q10: XE.State = XE.State{rs10, XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q11: XE.State = XE.State{rs11, XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s_pre = mmaps.pre1(nu, argc, bss, lo, hi, m_ld, xb, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, pages, grows, calls, bits, stdin, stdout, mode, cs, hc_mm)
  +s7 = step_vk.next(VK.vs0{}, bss, lo, hi, m_ld, rs7, xb, nxt, 0n, rs8, xb, St.Flat.va(), 0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs, h7, +t => {==},
    (%Equal.sym(Bool, XW.U64.le_u(H.W64(0, 1114112), XE.Sys.limit_bytes(pages)), True{}, hfit_t) :
      {XE.Sys.mmap.fit(_, XE.State{XE.Regs.set_rip(rs7, H.W64(0, 4194709)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs7, H.W64(0, 4194709)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, H.W64(0, 1114112)) == XE.Step.next{q8} : XE.Step}; {==}))
  +s8 = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs8, xb, St.Flat.va(), 0n, rs9, xb, St.Flat.va(), 0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([61, 1, 240, 255, 255], Nil{}), 9n, 6n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext32(H.bits(4294963201))}, {==}, cs, h8, +t => {==}, {==})
  +s9 = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs9, xb, St.Flat.va(), 0n, rs10, xb, St.Flat.va(), 0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(15), By.Puts([131, 97, 2, 0, 0], Nil{}), 9n, 6n,
    XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 609)}, {==}, cs, h9, +t => {==}, {==})
  +s10 = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs10, xb, St.Flat.va(), 0n, rs11, xb, St.Flat.va(), 0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(73), By.Puts([137, 196], Nil{}), 12n, 3n,
    XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{12}, XS.Op.reg{0}}, {==}, cs, h10, +t => {==}, {==})
  XSt.steps.trans(7n, 4n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    q7, q11, s_pre,
    XSt.steps.trans(1n, 3n, q7, q8, q11, s7, XSt.steps.trans(1n, 2n, q8, q9, q11, s8, XSt.steps.trans(1n, 1n, q9, q10, q11, s9, s10))))

def mmaps.ok_part2(+argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes, +xb: XM.Bytes,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hok17: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == True{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_mm: Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m_ld, H.W64(0, 4194674))) ->
  XSt.Steps(11n,
    XE.State{Mmaps.rs2_start(argc), XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Branch.rs(argc), XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +rsp = XEl.Stack.rsp()
  +flz = XW.Flags.logic(32n, Word.zero(32n))
  +m1 = XW.U64.sext32(H.bits(4294967295))
  +p1 = By.Puts([
    49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255,
    69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 97, 2, 0, 0, 73, 137, 196
  ], Nil{})
  +i0  = By.Puts([49, 255], Nil{})
  +i1  = By.Puts([190, 0, 0, 1, 0], Nil{})
  +i2  = By.Puts([186, 3, 0, 0, 0], Nil{})
  +i3  = By.Puts([65, 186, 34, 0, 0, 0], Nil{})
  +i4  = By.Puts([73, 199, 192, 255, 255, 255, 255], Nil{})
  +i5  = By.Puts([69, 49, 201], Nil{})
  +i6  = By.Puts([184, 9, 0, 0, 0], Nil{})
  +i7  = By.Puts([15, 5], Nil{})
  +i8  = By.Puts([72, 61, 1, 240, 255, 255], Nil{})
  +i9  = By.Puts([15, 131, 47, 2, 0, 0], Nil{})
  +i10 = By.Puts([73, 137, 197], Nil{})
  +t9 = i10
  +t8 = K.app(Word(8n), i9, t9)
  +t7 = K.app(Word(8n), i8, t8)
  +t6 = K.app(Word(8n), i7, t7)
  +t5 = K.app(Word(8n), i6, t6)
  +t4 = K.app(Word(8n), i5, t5)
  +t3 = K.app(Word(8n), i4, t4)
  +t2 = K.app(Word(8n), i3, t3)
  +t1 = K.app(Word(8n), i2, t2)
  +t0 = K.app(Word(8n), i1, t1)
  +c0 = cs.r(p1, K.app(Word(8n), i0, t0), bss, lo, hi, m_ld, H.W64(0, 4194674), H.W64(0, 4194724), {==}, hc_mm)
  +h0  = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194724), c0)
  +c1  = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4194724), H.W64(0, 4194726), {==}, c0)
  +h1  = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194726), c1)
  +c2  = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4194726), H.W64(0, 4194731), {==}, c1)
  +h2  = cs.l(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194731), c2)
  +c3  = cs.r(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4194731), H.W64(0, 4194736), {==}, c2)
  +h3  = cs.l(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194736), c3)
  +c4  = cs.r(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4194736), H.W64(0, 4194742), {==}, c3)
  +h4  = cs.l(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194742), c4)
  +c5  = cs.r(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4194742), H.W64(0, 4194749), {==}, c4)
  +h5  = cs.l(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194749), c5)
  +c6  = cs.r(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4194749), H.W64(0, 4194752), {==}, c5)
  +h6  = cs.l(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4194752), c6)
  +c7  = cs.r(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4194752), H.W64(0, 4194757), {==}, c6)
  +h7  = cs.l(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194757), c7)
  +c8  = cs.r(i7, t7, bss, lo, hi, m_ld, H.W64(0, 4194757), H.W64(0, 4194759), {==}, c7)
  +h8  = cs.l(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194759), c8)
  +c9  = cs.r(i8, t8, bss, lo, hi, m_ld, H.W64(0, 4194759), H.W64(0, 4194765), {==}, c8)
  +h9  = cs.l(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194765), c9)
  +h10 = cs.r(i9, t9, bss, lo, hi, m_ld, H.W64(0, 4194765), H.W64(0, 4194771), {==}, c9)
  +vk2: VmaKind = VK.vmas{None{}, H.W64(0, 17), H.W64(0, 1)}
  +rs0 = Mmaps.rs2_start(argc)
  +rs1:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 1114112), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194726), flz}
  +rs2:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194731), flz}
  +rs3:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194736), flz}
  +rs4:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194742), flz}
  +rs5:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194749), flz}
  +rs6:  XE.Regs = XE.Regs{St.Heap.va(), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194752), flz}
  +rs7:  XE.Regs = XE.Regs{H.W64(0, 9), H.W64(0, 4194709), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194757), flz}
  +rs8:  XE.Regs = XE.Regs{St.Flat.va(), H.W64(0, 4194759), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194759), flz}
  +fl9 = XW.Flags.sub(64n, St.Flat.va(), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, St.Flat.va(), XW.U64.sext32(H.bits(4294963201))))
  +rs9:  XE.Regs = XE.Regs{St.Flat.va(), H.W64(0, 4194759), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194765), fl9}
  +rs10: XE.Regs = XE.Regs{St.Flat.va(), H.W64(0, 4194759), H.W64(0, 3), argc, rsp, z, H.W64(0, 65536), z, m1, z, H.W64(0, 34), z, St.Heap.va(), z, St.FnTab.va(), St.Data.va(), H.W64(0, 4194771), fl9}
  +rs11 = Branch.rs(argc)
  +hok1: {U32.is_le(1, Ex.Wasm.limit32(pages, None{})) == True{} : Bool} = Op.u32.le.trans(1, 17, Ex.Wasm.limit32(pages, None{}), {==}, hok17)
  +hfit1: {XW.U64.le_u(H.W64(0, 65536), XE.Sys.limit_bytes(pages)) == True{} : Bool} =
    Equal.trans(Bool, XW.U64.le_u(H.W64(0, 65536), XE.Sys.limit_bytes(pages)), U32.is_le(1, Ex.Wasm.limit32(pages, None{})), True{},
      limit_le_pages(1, pages, {==}), hok1)
  +q0:  XE.State = XE.State{rs0,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q1:  XE.State = XE.State{rs1,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q2:  XE.State = XE.State{rs2,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q3:  XE.State = XE.State{rs3,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q4:  XE.State = XE.State{rs4,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q5:  XE.State = XE.State{rs5,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q6:  XE.State = XE.State{rs6,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q7:  XE.State = XE.State{rs7,  XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q8:  XE.State = XE.State{rs8,  XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q9:  XE.State = XE.State{rs9,  XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q10: XE.State = XE.State{rs10, XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +q11: XE.State = XE.State{rs11, XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +s0  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs0,  xb, St.Flat.va(),  0n, rs1,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(49),  By.Puts([255], Nil{}), 13n, 2n, XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs, h0, +t => {==}, {==})
  +s1  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs1,  xb, St.Flat.va(),  0n, rs2,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(190), By.Puts([0, 0, 1, 0], Nil{}), 10n, 5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{6}, H.W64(0, 65536)}, {==}, cs, h1, +t => {==}, {==})
  +s2  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs2,  xb, St.Flat.va(),  0n, rs3,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(186), By.Puts([3, 0, 0, 0], Nil{}), 10n, 5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{2}, H.W64(0, 3)}, {==}, cs, h2, +t => {==}, {==})
  +s3  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs3,  xb, St.Flat.va(),  0n, rs4,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(65),  By.Puts([186, 34, 0, 0, 0], Nil{}), 9n, 6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{10}, H.W64(0, 34)}, {==}, cs, h3, +t => {==}, {==})
  +s4  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs4,  xb, St.Flat.va(),  0n, rs5,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(73),  By.Puts([199, 192, 255, 255, 255, 255], Nil{}), 8n, 7n, XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{8}, m1}, {==}, cs, h4, +t => {==}, {==})
  +s5  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs5,  xb, St.Flat.va(),  0n, rs6,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(69),  By.Puts([49, 201], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{9}, XS.Op.reg{9}}, {==}, cs, h5, +t => {==}, {==})
  +s6  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs6,  xb, St.Flat.va(),  0n, rs7,  xb, St.Flat.va(),  0n, VK.vs1{}, pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(184), By.Puts([9, 0, 0, 0], Nil{}), 10n, 5n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, H.W64(0, 9)}, {==}, cs, h6, +t => {==}, {==})
  +s7  = step_vk.next(VK.vs1{}, bss, lo, hi, m_ld, rs7,  xb, St.Flat.va(),  0n, rs8,  xb, St.Batch.va(), 0n, vk2,      pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(15),  By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs, h7, +t => {==},
    (%Equal.sym(Bool, XW.U64.le_u(H.W64(0, 65536), XE.Sys.limit_bytes(pages)), True{}, hfit1) :
      {XE.Sys.mmap.fit(_, XE.State{XE.Regs.set_rip(rs7, H.W64(0, 4194759)), XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
         XE.Regs.set_rip(rs7, H.W64(0, 4194759)), XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, H.W64(0, 65536)) == XE.Step.next{q8} : XE.Step}; {==}))
  +s8  = step_vk.next(vk2,      bss, lo, hi, m_ld, rs8,  xb, St.Batch.va(), 0n, rs9,  xb, St.Batch.va(), 0n, vk2,      pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(72),  By.Puts([61, 1, 240, 255, 255], Nil{}), 9n, 6n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext32(H.bits(4294963201))}, {==}, cs, h8, +t => {==}, {==})
  +s9  = step_vk.next(vk2,      bss, lo, hi, m_ld, rs9,  xb, St.Batch.va(), 0n, rs10, xb, St.Batch.va(), 0n, vk2,      pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(15),  By.Puts([131, 47, 2, 0, 0], Nil{}), 9n, 6n, XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 559)}, {==}, cs, h9, +t => {==}, {==})
  +s10 = step_vk.next(vk2,      bss, lo, hi, m_ld, rs10, xb, St.Batch.va(), 0n, rs11, xb, St.Batch.va(), 0n, vk2,      pages, grows, calls, bits, stdin, stdout, mode, Sd.Byte.from_u32(73),  By.Puts([137, 197], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{13}, XS.Op.reg{0}}, {==}, cs, h10, +t => {==}, {==})
  XSt.steps.trans(1n, 10n, q0, q1, q11, s0,
  XSt.steps.trans(1n, 9n,  q1, q2, q11, s1,
  XSt.steps.trans(1n, 8n,  q2, q3, q11, s2,
  XSt.steps.trans(1n, 7n,  q3, q4, q11, s3,
  XSt.steps.trans(1n, 6n,  q4, q5, q11, s4,
  XSt.steps.trans(1n, 5n,  q5, q6, q11, s5,
  XSt.steps.trans(1n, 4n,  q6, q7, q11, s6,
  XSt.steps.trans(1n, 3n,  q7, q8, q11, s7,
  XSt.steps.trans(1n, 2n,  q8, q9, q11, s8,
  XSt.steps.trans(1n, 1n,  q9, q10, q11, s9, s10))))))))))

def mmaps.ok(+nu: U32, +argc: Word(64n), +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +xb: XM.Bytes, +va_e: Word(64n), +r0_e: Word(64n), +r1_e: Word(64n), +r2_e: Word(64n), +r9_e: Word(64n), +fl_e: XW.Flags,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hok17: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == True{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_mm: Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m_ld, H.W64(0, 4194674))) ->
  XSt.Steps(22n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Branch.rs(argc), XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}):
  XSt.steps.trans(11n, 11n,
    XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Mmaps.rs2_start(argc), XM.Mem{Vs1(bss, lo, hi), xb, St.Flat.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{Branch.rs(argc), XM.Mem{XMm.Vmas.of(None{}, H.W64(0, 17), H.W64(0, 1), bss, lo, hi), xb, St.Batch.va()}, 0n, pages, grows, calls, bits, stdin, stdout, mode},
    mmaps.ok_part1(nu, argc, bss, lo, hi, m_ld, xb, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, pages, grows, calls, bits, stdin, stdout, mode, hok17, cs, hc_mm),
    mmaps.ok_part2(argc, bss, lo, hi, m_ld, xb, pages, grows, calls, bits, stdin, stdout, mode, hok17, cs, hc_mm))

# ---------------------------------------------------------------------------
# 6. Exit paths (0x4003fe..0x400417) and __write_all (0x400418..0x40043c)
# ---------------------------------------------------------------------------

def ExitRes(+n: Nat, +q0: XE.State, +code: Word(64n), +stdout: Bs(), +mode: XE.Mode) -> Data:
  Sigma<&2, &2, XE.State, q1 =>
    K.P2(XSt.Steps(n, q0, q1), {XE.Exec.step(q1) == XE.Step.exit{code, stdout, mode} : XE.Step})>

def unpack_exit(+n: Nat, +q0: XE.State, +code: Word(64n), +stdout: Bs(), +mode: XE.Mode, -R: Type,
  r: ExitRes(n, q0, code, stdout, mode),
  k: @+q1: XE.State -> @+hs: XSt.Steps(n, q0, q1) -> {XE.Exec.step(q1) == XE.Step.exit{code, stdout, mode} : XE.Step} -> R) -> R:
  (+q1, (+hs, he)) = r
  k(q1, hs, he)

def exit_rdi(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195345) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_ex: Mc.CodeSpan(Stub.exit(), bss, lo, hi, m_ld, H.W64(0, 4195326))) ->
  ExitRes(1n, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.Regs.get(rs, 7), stdout, mode):
  match rs erip:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} +erip0:
      +pre = By.Puts([49, 255, 235, 15, 191, 1, 0, 0, 0, 235, 8, 72, 137, 223, 235, 3, 72, 137, 199], Nil{})
      +i0 = By.Puts([184, 231, 0, 0, 0], Nil{})
      +i1 = By.Puts([15, 5], Nil{})
      +c0 = cs.r(pre, K.app(Word(8n), i0, i1), bss, lo, hi, m_ld, H.W64(0, 4195326), H.W64(0, 4195345), {==}, hc_ex)
      +h0 = cs.l(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4195345), c0)
      +h1 = cs.r(i0, i1, bss, lo, hi, m_ld, H.W64(0, 4195345), H.W64(0, 4195350), {==}, c0)
      +rs0: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}
      +rs1: XE.Regs = XE.Regs{H.W64(0, 231), r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195350), fl}
      +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +h0r: Mc.CodeSpan(i0, bss, lo, hi, m_ld, rip) =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195345), erip0) : Mc.CodeSpan(i0, bss, lo, hi, m_ld, _); h0)
      +eadd0: {Word.add(64n, rip, H.W64(0, 5)) == H.W64(0, 4195350) : Word(64n)} =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195345), erip0) : {Word.add(64n, _, H.W64(0, 5)) == H.W64(0, 4195350) : Word(64n)}; {==})
      +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(184), By.Puts([231, 0, 0, 0], Nil{}), 10n, 5n,
        XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, H.W64(0, 231)}, {==}, cs, h0r, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, rip, H.W64(0, 5)), H.W64(0, 4195350), eadd0) :
          {XE.Step.next{XE.State{XE.Regs{H.W64(0, 231), r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, _, fl}, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} == XE.Step.next{q1} : XE.Step}; {==}))
      +s1: {XE.Exec.step(q1) == XE.Step.exit{r7, stdout, mode} : XE.Step} =
        step.raw(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode,
          Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs, h1, +t => {==})
      (q1, (s0, s1))

def exit_0(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195326) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_ex: Mc.CodeSpan(Stub.exit(), bss, lo, hi, m_ld, H.W64(0, 4195326))) ->
  ExitRes(3n, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XW.U64.zero(), stdout, mode):
  match rs erip:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} +erip0:
      +i0 = By.Puts([49, 255], Nil{})
      +i1 = By.Puts([235, 15], Nil{})
      +tail = By.Puts([191, 1, 0, 0, 0, 235, 8, 72, 137, 223, 235, 3, 72, 137, 199, 184, 231, 0, 0, 0, 15, 5], Nil{})
      +t0 = K.app(Word(8n), i1, tail)
      +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195326), hc_ex)
      +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195326), H.W64(0, 4195328), {==}, hc_ex)
      +h1 = cs.l(i1, tail, bss, lo, hi, m_ld, H.W64(0, 4195328), c1)
      +flz = XW.Flags.logic(32n, Word.zero(32n))
      +rs0: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}
      +rs1: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.zero(), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195328), flz}
      +rs2: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.zero(), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195345), flz}
      +h0r: Mc.CodeSpan(i0, bss, lo, hi, m_ld, rip) =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195326), erip0) : Mc.CodeSpan(i0, bss, lo, hi, m_ld, _); h0)
      +eadd0: {Word.add(64n, rip, H.W64(0, 2)) == H.W64(0, 4195328) : Word(64n)} =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195326), erip0) : {Word.add(64n, _, H.W64(0, 2)) == H.W64(0, 4195328) : Word(64n)}; {==})
      +q0: XE.State = XE.State{rs0, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q2: XE.State = XE.State{rs2, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(49), By.Puts([255], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs, h0r, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, rip, H.W64(0, 2)), H.W64(0, 4195328), eadd0) :
          {XE.Exec.alu2.of(q0, XE.Regs.set_rip(rs0, _), XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7},
             Some{XW.U64.zext32(r7)}, Some{XW.U64.zext32(r7)}) == XE.Step.next{q1} : XE.Step};
         %Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r7)), XW.U64.lo32(XW.U64.zext32(r7))), Word.zero(32n), xor32_self(r7)) :
          {XE.Step.next{XE.State{XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195328), XW.Flags.logic(32n, _)}, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
           XE.Step.next{q1} : XE.Step}; {==}))
      +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(235), By.Puts([15], Nil{}), 13n, 2n,
        XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(15))}, {==}, cs, h1, +t => {==}, {==})
      unpack_exit(1n, q2, XW.U64.zero(), stdout, mode, ExitRes(3n, q0, XW.U64.zero(), stdout, mode),
        exit_rdi(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, {==}, cs, hc_ex),
        +q3 => +s2 => es3 => (q3, (XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2)), es3)))

def exit_1(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195330) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_ex: Mc.CodeSpan(Stub.exit(), bss, lo, hi, m_ld, H.W64(0, 4195326))) ->
  ExitRes(3n, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XW.U64.one(), stdout, mode):
  match rs erip:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} +erip0:
      +pre = By.Puts([49, 255, 235, 15], Nil{})
      +i0 = By.Puts([191, 1, 0, 0, 0], Nil{})
      +i1 = By.Puts([235, 8], Nil{})
      +tail = By.Puts([72, 137, 223, 235, 3, 72, 137, 199, 184, 231, 0, 0, 0, 15, 5], Nil{})
      +t0 = K.app(Word(8n), i1, tail)
      +c0 = cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m_ld, H.W64(0, 4195326), H.W64(0, 4195330), {==}, hc_ex)
      +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195330), c0)
      +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195330), H.W64(0, 4195335), {==}, c0)
      +h1 = cs.l(i1, tail, bss, lo, hi, m_ld, H.W64(0, 4195335), c1)
      +rs0: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}
      +rs1: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.one(), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195335), fl}
      +rs2: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.one(), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195345), fl}
      +h0r: Mc.CodeSpan(i0, bss, lo, hi, m_ld, rip) =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195330), erip0) : Mc.CodeSpan(i0, bss, lo, hi, m_ld, _); h0)
      +eadd0: {Word.add(64n, rip, H.W64(0, 5)) == H.W64(0, 4195335) : Word(64n)} =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195330), erip0) : {Word.add(64n, _, H.W64(0, 5)) == H.W64(0, 4195335) : Word(64n)}; {==})
      +q0: XE.State = XE.State{rs0, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q2: XE.State = XE.State{rs2, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(191), By.Puts([1, 0, 0, 0], Nil{}), 10n, 5n,
        XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{7}, XW.U64.one()}, {==}, cs, h0r, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, rip, H.W64(0, 5)), H.W64(0, 4195335), eadd0) :
          {XE.Step.next{XE.State{XE.Regs{r0, r1, r2, r3, r4, r5, r6, XW.U64.one(), r8, r9, r10, r11, r12, r13, r14, r15, _, fl}, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
           XE.Step.next{q1} : XE.Step}; {==}))
      +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(235), By.Puts([8], Nil{}), 13n, 2n,
        XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(8))}, {==}, cs, h1, +t => {==}, {==})
      unpack_exit(1n, q2, XW.U64.one(), stdout, mode, ExitRes(3n, q0, XW.U64.one(), stdout, mode),
        exit_rdi(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, {==}, cs, hc_ex),
        +q3 => +s2 => es3 => (q3, (XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2)), es3)))

def exit_rbx(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195337) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_ex: Mc.CodeSpan(Stub.exit(), bss, lo, hi, m_ld, H.W64(0, 4195326))) ->
  ExitRes(3n, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.Regs.get(rs, 3), stdout, mode):
  match rs erip:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} +erip0:
      +pre = By.Puts([49, 255, 235, 15, 191, 1, 0, 0, 0, 235, 8], Nil{})
      +i0 = By.Puts([72, 137, 223], Nil{})
      +i1 = By.Puts([235, 3], Nil{})
      +tail = By.Puts([72, 137, 199, 184, 231, 0, 0, 0, 15, 5], Nil{})
      +t0 = K.app(Word(8n), i1, tail)
      +c0 = cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m_ld, H.W64(0, 4195326), H.W64(0, 4195337), {==}, hc_ex)
      +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195337), c0)
      +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195337), H.W64(0, 4195340), {==}, c0)
      +h1 = cs.l(i1, tail, bss, lo, hi, m_ld, H.W64(0, 4195340), c1)
      +rs0: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}
      +rs1: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r3, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195340), fl}
      +rs2: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r3, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195345), fl}
      +h0r: Mc.CodeSpan(i0, bss, lo, hi, m_ld, rip) =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195337), erip0) : Mc.CodeSpan(i0, bss, lo, hi, m_ld, _); h0)
      +eadd0: {Word.add(64n, rip, H.W64(0, 3)) == H.W64(0, 4195340) : Word(64n)} =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195337), erip0) : {Word.add(64n, _, H.W64(0, 3)) == H.W64(0, 4195340) : Word(64n)}; {==})
      +q0: XE.State = XE.State{rs0, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q2: XE.State = XE.State{rs2, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 223], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{7}, XS.Op.reg{3}}, {==}, cs, h0r, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, rip, H.W64(0, 3)), H.W64(0, 4195340), eadd0) :
          {XE.Step.next{XE.State{XE.Regs{r0, r1, r2, r3, r4, r5, r6, r3, r8, r9, r10, r11, r12, r13, r14, r15, _, fl}, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
           XE.Step.next{q1} : XE.Step}; {==}))
      +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(235), By.Puts([3], Nil{}), 13n, 2n,
        XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(3))}, {==}, cs, h1, +t => {==}, {==})
      unpack_exit(1n, q2, r3, stdout, mode, ExitRes(3n, q0, r3, stdout, mode),
        exit_rdi(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, {==}, cs, hc_ex),
        +q3 => +s2 => es3 => (q3, (XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2)), es3)))

def exit_rax(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195342) : Word(64n)},
  +cs: St.CodeSame(xb, m_ld),
  +hc_ex: Mc.CodeSpan(Stub.exit(), bss, lo, hi, m_ld, H.W64(0, 4195326))) ->
  ExitRes(2n, XE.State{rs, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.Regs.get(rs, 0), stdout, mode):
  match rs erip:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} +erip0:
      +pre = By.Puts([49, 255, 235, 15, 191, 1, 0, 0, 0, 235, 8, 72, 137, 223, 235, 3], Nil{})
      +i0 = By.Puts([72, 137, 199], Nil{})
      +tail = By.Puts([184, 231, 0, 0, 0, 15, 5], Nil{})
      +c0 = cs.r(pre, K.app(Word(8n), i0, tail), bss, lo, hi, m_ld, H.W64(0, 4195326), H.W64(0, 4195342), {==}, hc_ex)
      +h0 = cs.l(i0, tail, bss, lo, hi, m_ld, H.W64(0, 4195342), c0)
      +rs0: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}
      +rs1: XE.Regs = XE.Regs{r0, r1, r2, r3, r4, r5, r6, r0, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195345), fl}
      +h0r: Mc.CodeSpan(i0, bss, lo, hi, m_ld, rip) =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195342), erip0) : Mc.CodeSpan(i0, bss, lo, hi, m_ld, _); h0)
      +eadd0: {Word.add(64n, rip, H.W64(0, 3)) == H.W64(0, 4195345) : Word(64n)} =
        (%Equal.sym(Word(64n), rip, H.W64(0, 4195342), erip0) : {Word.add(64n, _, H.W64(0, 3)) == H.W64(0, 4195345) : Word(64n)}; {==})
      +q0: XE.State = XE.State{rs0, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
      +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 199], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{7}, XS.Op.reg{0}}, {==}, cs, h0r, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, rip, H.W64(0, 3)), H.W64(0, 4195345), eadd0) :
          {XE.Step.next{XE.State{XE.Regs{r0, r1, r2, r3, r4, r5, r6, r0, r8, r9, r10, r11, r12, r13, r14, r15, _, fl}, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
           XE.Step.next{q1} : XE.Step}; {==}))
      unpack_exit(1n, q1, r0, stdout, mode, ExitRes(2n, q0, r0, stdout, mode),
        exit_rdi(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode, {==}, cs, hc_ex),
        +q2 => +s1 => es2 => (q2, (XSt.steps.trans(1n, 1n, q0, q1, q2, s0, s1), es2)))

# __write_all helpers (0x400418..0x40043c)
def word.sub.self(n: Nat, a: Word(n)) -> {Word.sub(n, a, a) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, ta}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.sub(p, ta, ta), Word.zero(p), word.sub.self(p, ta))
    case 1n++p WCon{True{}, ta}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.sub(p, ta, ta), Word.zero(p), word.sub.self(p, ta))

def word.sub.zero(n: Nat, a: Word(n)) -> {Word.sub(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, ta}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.sub(p, ta, Word.zero(p)), ta, word.sub.zero(p, ta))
    case 1n++p WCon{True{}, ta}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.sub(p, ta, Word.zero(p)), ta, word.sub.zero(p, ta))

def is_zero.zero64() -> {Sd.Word.is_zero(64n, Word.zero(64n)) == True{} : Bool}:
  {==}

def is_zero.w64_lo(+n: U32, hne: {U32.is_eq(n, 0) == False{} : Bool}) ->
  {Sd.Word.is_zero(64n, H.W64(0, n)) == False{} : Bool}:
  +ez_eq: {Sd.Word.is_zero(64n, H.W64(0, n)) == XW.U64.eq(H.W64(0, n), XW.U64.zero()) : Bool} =
    Equal.trans(Bool,
      Sd.Word.is_zero(64n, H.W64(0, n)),
      Sd.Word.is_zero(64n, Word.sub(64n, H.W64(0, n), XW.U64.zero())),
      XW.U64.eq(H.W64(0, n), XW.U64.zero()),
      Equal.cong(Word(64n), Bool, z => Sd.Word.is_zero(64n, z), H.W64(0, n), Word.sub(64n, H.W64(0, n), XW.U64.zero()),
        Equal.sym(Word(64n), Word.sub(64n, H.W64(0, n), XW.U64.zero()), H.W64(0, n), word.sub.zero(64n, H.W64(0, n)))),
      Op.cmp.eq(64n, H.W64(0, n), XW.U64.zero()))
  +eeq_f: {XW.U64.eq(H.W64(0, n), H.W64(0, 0)) == False{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(64n, H.W64(0, n), H.W64(0, 0)), W.seq(EQ{}, U32.cmp(n, 0)), H.cmp(0, n, 0, 0)) :
      {Cmp.is_eq(_) == False{} : Bool}; hne)
  Equal.trans(Bool, Sd.Word.is_zero(64n, H.W64(0, n)), XW.U64.eq(H.W64(0, n), XW.U64.zero()), False{}, ez_eq, eeq_f)

def msb.cat.go(p: Nat, +m: Nat, b: Bool, t: Word(p), +hi: Word(1n+m)) ->
  {Sd.Word.msb.go(Nat.add(p, 1n+m), b, W.cat(p, 1n+m, t, hi)) == Sd.Word.msb(1n+m, hi) : Bool}:
  match p t:
    case 0n WNil{}:
      match hi:
        case WCon{_, _}: {==}
    case 1n+q WCon{c, u}:
      msb.cat.go(q, m, c, u, hi)

def msb.cat(n: Nat, +m: Nat, lo: Word(n), +hi: Word(1n+m)) ->
  {Sd.Word.msb(Nat.add(n, 1n+m), W.cat(n, 1n+m, lo, hi)) == Sd.Word.msb(1n+m, hi) : Bool}:
  match n lo:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, t}:
      msb.cat.go(p, m, b, t, hi)

def msb.w64_zero_hi(n: U32) -> {Sd.Word.msb(64n, H.W64(0, n)) == False{} : Bool}:
  match n:
    case U32{w}:
      Equal.trans(Bool, Sd.Word.msb(64n, W.cat(32n, 32n, w, Word.zero(32n))), Sd.Word.msb(32n, Word.zero(32n)), False{},
        msb.cat(32n, 31n, w, Word.zero(32n)), {==})

def sub_neg4_nz(+n: U32) -> {Sd.Word.is_zero(64n, Word.sub(64n, H.W64(0, n), XW.U64.sext8(Sd.Byte.from_u32(252)))) == False{} : Bool}:
  +neg4 = XW.U64.sext8(Sd.Byte.from_u32(252))
  Equal.trans(Bool,
    Sd.Word.is_zero(64n, Word.sub(64n, H.W64(0, n), neg4)),
    XW.U64.eq(H.W64(0, n), neg4),
    False{},
    Op.cmp.eq(64n, H.W64(0, n), neg4),
    (%Equal.sym(Cmp, Word.cmp(64n, H.W64(0, n), H.W64(4294967295, 4294967292)), W.seq(U32.cmp(0, 4294967295), U32.cmp(n, 4294967292)), H.cmp(0, n, 4294967295, 4294967292)) :
      {Cmp.is_eq(_) == False{} : Bool}; {==}))

# Concrete register record for __write_all (0x400418..0x40043c)
def WriteAll.rs(+r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r3: Word(64n),
  +rsp: Word(64n), +r5: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n),
  +r12: Word(64n), +r13: Word(64n), +r14: Word(64n), +r15: Word(64n),
  +rip: Word(64n), +fl: XW.Flags) -> XE.Regs:
  XE.Regs{r0, r1, r2, r3, rsp, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl}

# __write_all when r2 == 0: 3 steps (test, je, ret) returning to ret_va with rsp+8 and depth-1
def write_all.zero(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +r3: Word(64n), +rsp: Word(64n), +r5: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +r12: Word(64n), +r13: Word(64n), +r14: Word(64n), +r15: Word(64n),
  +fl: XW.Flags, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode, +ret_va: Word(64n),
  +hret: {XM.Mem.load_u64(XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, rsp) == Some{ret_va} : Maybe<&2, Word(64n)>},
  +cs: St.CodeSame(xb, m_ld),
  +hc_wa: Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m_ld, H.W64(0, 4195352))) ->
  XSt.Steps(3n,
    XE.State{WriteAll.rs(r0, r1, XW.U64.zero(), r3, rsp, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195352), fl),
      XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{WriteAll.rs(r0, r1, XW.U64.zero(), r3, Word.add(64n, rsp, H.W64(0, 8)), r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ret_va, XW.Flags.logic(64n, XW.U64.zero())),
      XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, Nat.sub(depth, 1n), pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +flz = XW.Flags.logic(64n, z)
  +i0 = By.Puts([72, 133, 210], Nil{})
  +i1 = By.Puts([116, 31], Nil{})
  +mid = By.Puts([
    191, 1, 0, 0, 0, 184, 1, 0, 0, 0, 15, 5, 72, 131, 248, 252, 116, 238,
    72, 133, 192, 126, 206, 72, 1, 198, 72, 41, 194, 117, 225
  ], Nil{})
  +i_ret = By.Puts([195], Nil{})
  +t1 = K.app(Word(8n), mid, i_ret)
  +t0 = K.app(Word(8n), i1, t1)
  +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195352), hc_wa)
  +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195352), H.W64(0, 4195355), {==}, hc_wa)
  +h1 = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195355), c1)
  +c2 = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195355), H.W64(0, 4195357), {==}, c1)
  +h_ret = cs.r(mid, i_ret, bss, lo, hi, m_ld, H.W64(0, 4195357), H.W64(0, 4195388), {==}, c2)
  +rs0 = WriteAll.rs(r0, r1, z, r3, rsp, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195352), fl)
  +rs1 = WriteAll.rs(r0, r1, z, r3, rsp, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195355), flz)
  +rs2 = WriteAll.rs(r0, r1, z, r3, rsp, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195388), flz)
  +rs3 = WriteAll.rs(r0, r1, z, r3, Word.add(64n, rsp, H.W64(0, 8)), r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ret_va, flz)
  +q0: XE.State = XE.State{rs0, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{rs1, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{rs2, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{rs3, XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, Nat.sub(depth, 1n), pages, grows, calls, bits, stdin, stdout, mode}
  +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([133, 210], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{2}}, {==}, cs, h0, +t => {==}, {==})
  +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(116), By.Puts([31], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 31)}, {==}, cs, h1, +t => {==}, {==})
  +s2 = step_vk.next(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, rs3, xb, nxt, Nat.sub(depth, 1n), vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(195), Nil{}, 14n, 1n, XS.Instr.ret{}, {==}, cs, h_ret, +t => {==},
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, rsp), Some{ret_va}, hret) :
      {XE.Exec.ret.of(_, q2, XE.Regs.set_rip(rs2, H.W64(0, 4195389)), XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, Word.add(64n, rsp, H.W64(0, 8))) == XE.Step.next{q3} : XE.Step}; {==}))
  XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2))

# __write_all when r2 == H.W64(0, n) with n != 0:
# Phase A: 4 steps from 0x400418 to 0x400427 (ready for write syscall) + step 5 syscall equality
def write_all.to_syscall(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +n: U32, +r3: Word(64n), +rsp: Word(64n), +r5: Word(64n), +buf: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +r12: Word(64n), +r13: Word(64n), +r14: Word(64n), +r15: Word(64n),
  +fl: XW.Flags, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hne: {U32.is_eq(n, 0) == False{} : Bool},
  +cs: St.CodeSame(xb, m_ld),
  +hc_wa: Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m_ld, H.W64(0, 4195352))) ->
  K.P2(
    XSt.Steps(4n,
      XE.State{WriteAll.rs(r0, r1, H.W64(0, n), r3, rsp, r5, buf, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195352), fl),
        XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
      XE.State{WriteAll.rs(H.W64(0, 1), r1, H.W64(0, n), r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195367), XW.Flags.logic(64n, H.W64(0, n))),
        XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}),
    {XE.Exec.step(XE.State{WriteAll.rs(H.W64(0, 1), r1, H.W64(0, n), r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195367), XW.Flags.logic(64n, H.W64(0, n))),
       XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}) ==
     XE.Sys.write.done(XM.Mem.read_bytes(XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, buf, Word.to_nat(64n, H.W64(0, n))),
       XE.State{WriteAll.rs(H.W64(0, 1), r1, H.W64(0, n), r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, n))),
         XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
       WriteAll.rs(H.W64(0, 1), r1, H.W64(0, n), r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, n))),
       XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}) : XE.Step}):
  +wn = H.W64(0, n)
  +fln = XW.Flags.logic(64n, wn)
  +i0 = By.Puts([72, 133, 210], Nil{})
  +i1 = By.Puts([116, 31], Nil{})
  +i2 = By.Puts([191, 1, 0, 0, 0], Nil{})
  +i3 = By.Puts([184, 1, 0, 0, 0], Nil{})
  +i4 = By.Puts([15, 5], Nil{})
  +tail = By.Puts([72, 131, 248, 252, 116, 238, 72, 133, 192, 126, 206, 72, 1, 198, 72, 41, 194, 117, 225, 195], Nil{})
  +t4 = tail
  +t3 = K.app(Word(8n), i4, t4)
  +t2 = K.app(Word(8n), i3, t3)
  +t1 = K.app(Word(8n), i2, t2)
  +t0 = K.app(Word(8n), i1, t1)
  +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195352), hc_wa)
  +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195352), H.W64(0, 4195355), {==}, hc_wa)
  +h1 = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195355), c1)
  +c2 = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195355), H.W64(0, 4195357), {==}, c1)
  +h2 = cs.l(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4195357), c2)
  +c3 = cs.r(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4195357), H.W64(0, 4195362), {==}, c2)
  +h3 = cs.l(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4195362), c3)
  +c4 = cs.r(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4195362), H.W64(0, 4195367), {==}, c3)
  +h4 = cs.l(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4195367), c4)
  +mem: XM.Mem = XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +rs0 = WriteAll.rs(r0, r1, wn, r3, rsp, r5, buf, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195352), fl)
  +rs1 = WriteAll.rs(r0, r1, wn, r3, rsp, r5, buf, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195355), fln)
  +rs2 = WriteAll.rs(r0, r1, wn, r3, rsp, r5, buf, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195357), fln)
  +rs3 = WriteAll.rs(r0, r1, wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195362), fln)
  +rs4 = WriteAll.rs(H.W64(0, 1), r1, wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195367), fln)
  +q0: XE.State = XE.State{rs0, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{rs1, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{rs2, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{rs3, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q4: XE.State = XE.State{rs4, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([133, 210], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{2}}, {==}, cs, h0, +t => {==},
    (%Equal.sym(Word(64n), Word.and(64n, wn, wn), wn, X.and.self(64n, wn)) :
      {XE.Step.next{XE.State{WriteAll.rs(r0, r1, wn, r3, rsp, r5, buf, r7, r8, r9, r10, r11, r12, r13, r14, r15, H.W64(0, 4195355), XW.Flags.logic(64n, _)), mem, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{q1} : XE.Step}; {==}))
  +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(116), By.Puts([31], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 31)}, {==}, cs, h1, +t => {==},
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, wn), False{}, is_zero.w64_lo(n, hne)) :
      {XE.Exec.jcc.if(_, q1, rs2, H.W64(0, 31)) == XE.Step.next{q2} : XE.Step}; {==}))
  +s2 = step_vk.next(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, rs3, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(191), By.Puts([1, 0, 0, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{7}, H.W64(0, 1)}, {==}, cs, h2, +t => {==}, {==})
  +s3 = step_vk.next(vk, bss, lo, hi, m_ld, rs3, xb, nxt, depth, rs4, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(184), By.Puts([1, 0, 0, 0], Nil{}), 10n, 5n,
    XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{0}, H.W64(0, 1)}, {==}, cs, h3, +t => {==}, {==})
  +s4: {XE.Exec.step(q4) == XE.Sys.write.done(XM.Mem.read_bytes(mem, buf, Word.to_nat(64n, wn)), XE.State{XE.Regs.set_rip(rs4, H.W64(0, 4195369)), mem, depth, pages, grows, calls, bits, stdin, stdout, mode}, XE.Regs.set_rip(rs4, H.W64(0, 4195369)), mem) : XE.Step} =
    step.raw(vk, bss, lo, hi, m_ld, rs4, xb, nxt, depth, pages, grows, calls, bits, stdin, stdout, mode,
      Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs, h4, +t => {==})
  (XSt.steps.trans(1n, 3n, q0, q1, q4, s0, XSt.steps.trans(1n, 2n, q1, q2, q4, s1, XSt.steps.trans(1n, 1n, q2, q3, q4, s2, s3))), s4)

# Phase B: 8 steps from 0x400429 (after write syscall returned r0 = r2 = H.W64(0, n) with n != 0) to ret
def write_all.after_syscall(+vk: VmaKind, +bss: U32, +lo: U32, +hi: U32, +m_ld: XM.Bytes,
  +n: U32, +r3: Word(64n), +rsp: Word(64n), +r5: Word(64n), +buf: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r12: Word(64n), +r13: Word(64n), +r14: Word(64n), +r15: Word(64n),
  +fl: XW.Flags, +xb: XM.Bytes, +nxt: Word(64n), +depth: Nat, +pages: Word(64n),
  +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode, +ret_va: Word(64n),
  +hne: {U32.is_eq(n, 0) == False{} : Bool},
  +hret: {XM.Mem.load_u64(XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, rsp) == Some{ret_va} : Maybe<&2, Word(64n)>},
  +cs: St.CodeSame(xb, m_ld),
  +hc_wa: Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m_ld, H.W64(0, 4195352))) ->
  XSt.Steps(8n,
    XE.State{WriteAll.rs(H.W64(0, n), H.W64(0, 4195369), H.W64(0, n), r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, XW.U64.zero(), r12, r13, r14, r15, H.W64(0, 4195369), fl),
      XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
    XE.State{WriteAll.rs(H.W64(0, n), H.W64(0, 4195369), XW.U64.zero(), r3, Word.add(64n, rsp, H.W64(0, 8)), r5, Word.add(64n, buf, H.W64(0, n)), H.W64(0, 1), r8, r9, r10, XW.U64.zero(), r12, r13, r14, r15, ret_va, XW.Flags.sub(64n, H.W64(0, n), H.W64(0, n), XW.U64.zero())),
      XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}, Nat.sub(depth, 1n), pages, grows, calls, bits, stdin, stdout, mode}):
  +z = XW.U64.zero()
  +wn = H.W64(0, n)
  +neg4 = XW.U64.sext8(Sd.Byte.from_u32(252))
  +pre = By.Puts([72, 133, 210, 116, 31, 191, 1, 0, 0, 0, 184, 1, 0, 0, 0, 15, 5], Nil{})
  +i0 = By.Puts([72, 131, 248, 252], Nil{})
  +i1 = By.Puts([116, 238], Nil{})
  +i2 = By.Puts([72, 133, 192], Nil{})
  +i3 = By.Puts([126, 206], Nil{})
  +i4 = By.Puts([72, 1, 198], Nil{})
  +i5 = By.Puts([72, 41, 194], Nil{})
  +i6 = By.Puts([117, 225], Nil{})
  +i7 = By.Puts([195], Nil{})
  +t6 = i7
  +t5 = K.app(Word(8n), i6, t6)
  +t4 = K.app(Word(8n), i5, t5)
  +t3 = K.app(Word(8n), i4, t4)
  +t2 = K.app(Word(8n), i3, t3)
  +t1 = K.app(Word(8n), i2, t2)
  +t0 = K.app(Word(8n), i1, t1)
  +c0 = cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m_ld, H.W64(0, 4195352), H.W64(0, 4195369), {==}, hc_wa)
  +h0 = cs.l(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195369), c0)
  +c1 = cs.r(i0, t0, bss, lo, hi, m_ld, H.W64(0, 4195369), H.W64(0, 4195373), {==}, c0)
  +h1 = cs.l(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195373), c1)
  +c2 = cs.r(i1, t1, bss, lo, hi, m_ld, H.W64(0, 4195373), H.W64(0, 4195375), {==}, c1)
  +h2 = cs.l(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4195375), c2)
  +c3 = cs.r(i2, t2, bss, lo, hi, m_ld, H.W64(0, 4195375), H.W64(0, 4195378), {==}, c2)
  +h3 = cs.l(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4195378), c3)
  +c4 = cs.r(i3, t3, bss, lo, hi, m_ld, H.W64(0, 4195378), H.W64(0, 4195380), {==}, c3)
  +h4 = cs.l(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4195380), c4)
  +c5 = cs.r(i4, t4, bss, lo, hi, m_ld, H.W64(0, 4195380), H.W64(0, 4195383), {==}, c4)
  +h5 = cs.l(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4195383), c5)
  +c6 = cs.r(i5, t5, bss, lo, hi, m_ld, H.W64(0, 4195383), H.W64(0, 4195386), {==}, c5)
  +h6 = cs.l(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4195386), c6)
  +h7 = cs.r(i6, t6, bss, lo, hi, m_ld, H.W64(0, 4195386), H.W64(0, 4195388), {==}, c6)
  +mem: XM.Mem = XM.Mem{VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +fl1 = XW.Flags.sub(64n, wn, neg4, Word.sub(64n, wn, neg4))
  +fl3 = XW.Flags.logic(64n, wn)
  +fl5 = XW.Flags.add(64n, buf, wn, Word.add(64n, buf, wn))
  +fl6 = XW.Flags.sub(64n, wn, wn, z)
  +rs0 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195369), fl)
  +rs1 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195373), fl1)
  +rs2 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195375), fl1)
  +rs3 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195378), fl3)
  +rs4 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195380), fl3)
  +rs5 = WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, Word.add(64n, buf, wn), H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195383), fl5)
  +rs6 = WriteAll.rs(wn, H.W64(0, 4195369), z, r3, rsp, r5, Word.add(64n, buf, wn), H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195386), fl6)
  +rs7 = WriteAll.rs(wn, H.W64(0, 4195369), z, r3, rsp, r5, Word.add(64n, buf, wn), H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195388), fl6)
  +rs8 = WriteAll.rs(wn, H.W64(0, 4195369), z, r3, Word.add(64n, rsp, H.W64(0, 8)), r5, Word.add(64n, buf, wn), H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, ret_va, fl6)
  +q0: XE.State = XE.State{rs0, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q1: XE.State = XE.State{rs1, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q2: XE.State = XE.State{rs2, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q3: XE.State = XE.State{rs3, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q4: XE.State = XE.State{rs4, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q5: XE.State = XE.State{rs5, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q6: XE.State = XE.State{rs6, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q7: XE.State = XE.State{rs7, mem, depth, pages, grows, calls, bits, stdin, stdout, mode}
  +q8: XE.State = XE.State{rs8, mem, Nat.sub(depth, 1n), pages, grows, calls, bits, stdin, stdout, mode}
  +s0 = step_vk.next(vk, bss, lo, hi, m_ld, rs0, xb, nxt, depth, rs1, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([131, 248, 252], Nil{}), 11n, 4n,
    XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, neg4}, {==}, cs, h0, +t => {==}, {==})
  +s1 = step_vk.next(vk, bss, lo, hi, m_ld, rs1, xb, nxt, depth, rs2, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(116), By.Puts([238], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext8(Sd.Byte.from_u32(238))}, {==}, cs, h1, +t => {==},
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, Word.sub(64n, wn, neg4)), False{}, sub_neg4_nz(n)) :
      {XE.Exec.jcc.if(_, q1, rs2, XW.U64.sext8(Sd.Byte.from_u32(238))) == XE.Step.next{q2} : XE.Step}; {==}))
  +s2 = step_vk.next(vk, bss, lo, hi, m_ld, rs2, xb, nxt, depth, rs3, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([133, 192], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{0}, XS.Op.reg{0}}, {==}, cs, h2, +t => {==},
    (%Equal.sym(Word(64n), Word.and(64n, wn, wn), wn, X.and.self(64n, wn)) :
      {XE.Step.next{XE.State{WriteAll.rs(wn, H.W64(0, 4195369), wn, r3, rsp, r5, buf, H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195378), XW.Flags.logic(64n, _)), mem, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{q3} : XE.Step}; {==}))
  +s3 = step_vk.next(vk, bss, lo, hi, m_ld, rs3, xb, nxt, depth, rs4, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(126), By.Puts([206], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.le{}, XW.U64.sext8(Sd.Byte.from_u32(206))}, {==}, cs, h3, +t => {==},
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, wn), False{}, is_zero.w64_lo(n, hne)) :
      {XE.Exec.jcc.if(Bool.or(_, Bool.xor(Sd.Word.msb(64n, wn), False{})), q3, rs4, XW.U64.sext8(Sd.Byte.from_u32(206))) == XE.Step.next{q4} : XE.Step};
     %Equal.sym(Bool, Sd.Word.msb(64n, wn), False{}, msb.w64_zero_hi(n)) :
      {XE.Exec.jcc.if(Bool.or(False{}, Bool.xor(_, False{})), q3, rs4, XW.U64.sext8(Sd.Byte.from_u32(206))) == XE.Step.next{q4} : XE.Step}; {==}))
  +s4 = step_vk.next(vk, bss, lo, hi, m_ld, rs4, xb, nxt, depth, rs5, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([1, 198], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{6}, XS.Op.reg{0}}, {==}, cs, h4, +t => {==}, {==})
  +s5 = step_vk.next(vk, bss, lo, hi, m_ld, rs5, xb, nxt, depth, rs6, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(72), By.Puts([41, 194], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{0}}, {==}, cs, h5, +t => {==},
    (%Equal.sym(Word(64n), Word.sub(64n, wn, wn), z, word.sub.self(64n, wn)) :
      {XE.Step.next{XE.State{WriteAll.rs(wn, H.W64(0, 4195369), _, r3, rsp, r5, Word.add(64n, buf, wn), H.W64(0, 1), r8, r9, r10, z, r12, r13, r14, r15, H.W64(0, 4195386), XW.Flags.sub(64n, wn, wn, _)), mem, depth, pages, grows, calls, bits, stdin, stdout, mode}} ==
       XE.Step.next{q6} : XE.Step}; {==}))
  +s6 = step_vk.next(vk, bss, lo, hi, m_ld, rs6, xb, nxt, depth, rs7, xb, nxt, depth, vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(117), By.Puts([225], Nil{}), 13n, 2n,
    XS.Instr.jcc_rel{XW.Cond.ne{}, XW.U64.sext8(Sd.Byte.from_u32(225))}, {==}, cs, h6, +t => {==},
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, z), True{}, is_zero.zero64()) :
      {XE.Exec.jcc.if(Bool.not(_), q6, rs7, XW.U64.sext8(Sd.Byte.from_u32(225))) == XE.Step.next{q7} : XE.Step}; {==}))
  +s7 = step_vk.next(vk, bss, lo, hi, m_ld, rs7, xb, nxt, depth, rs8, xb, nxt, Nat.sub(depth, 1n), vk, pages, grows, calls, bits, stdin, stdout, mode,
    Sd.Byte.from_u32(195), Nil{}, 14n, 1n, XS.Instr.ret{}, {==}, cs, h7, +t => {==},
    (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(mem, rsp), Some{ret_va}, hret) :
      {XE.Exec.ret.of(_, q7, XE.Regs.set_rip(rs7, H.W64(0, 4195389)), mem, Word.add(64n, rsp, H.W64(0, 8))) == XE.Step.next{q8} : XE.Step}; {==}))
  XSt.steps.trans(1n, 7n, q0, q1, q8, s0,
  XSt.steps.trans(1n, 6n, q1, q2, q8, s1,
  XSt.steps.trans(1n, 5n, q2, q3, q8, s2,
  XSt.steps.trans(1n, 4n, q3, q4, q8, s3,
  XSt.steps.trans(1n, 3n, q4, q5, q8, s4,
  XSt.steps.trans(1n, 2n, q5, q6, q8, s5,
  XSt.steps.trans(1n, 1n, q6, q7, q8, s6, s7)))))))

# ---------------------------------------------------------------------------
# 7. Top-level startup theorems: start.oom and start.to_branch
# ---------------------------------------------------------------------------

def unpack_stub_spans(+nu: U32, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, -R: Type,
  sp: StubSpans(nu, bss, lo, hi, m0, ss, n),
  k: @+hc_pre: Mc.CodeSpan(Stub.pre18(), bss, lo, hi, m0, H.W64(0, 4194480)) ->
     @+hc_mov: Mc.CodeSpan(Stub.mov_r10(nu), bss, lo, hi, m0, H.W64(0, 4194498)) ->
     @+hc_pro: Mc.CodeSpan(Stub.prologue(), bss, lo, hi, m0, H.W64(0, 4194504)) ->
     @+hc_fn:  Mc.CodeSpan(Stub.fn_loop(), bss, lo, hi, m0, H.W64(0, 4194633)) ->
     @+hc_mm:  Mc.CodeSpan(Stub.mmaps(), bss, lo, hi, m0, H.W64(0, 4194674)) ->
     @+hc_br:  Mc.CodeSpan(Stub.branch(), bss, lo, hi, m0, H.W64(0, 4194774)) ->
     @+hc_ba:  Mc.CodeSpan(Stub.batch(), bss, lo, hi, m0, H.W64(0, 4194785)) ->
     @+hc_se:  Mc.CodeSpan(Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061)) ->
     @+hc_ex:  Mc.CodeSpan(Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)) ->
     @+hc_wa:  Mc.CodeSpan(Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)) ->
     @+hc_g0:  Mc.CodeSpan(Ct.Grow.bytes(False{}), bss, lo, hi, m0, St.Grow.va()) ->
     @+hc_g1:  Mc.CodeSpan(Ct.Grow.bytes(True{}), bss, lo, hi, m0, St.FlatGrow.va()) ->
     Mc.CodeSpan(Lb.Slots.bytes(ss, n, Nil{}), bss, lo, hi, m0, St.Slots.va()) -> R) -> R:
  (+hc_pre, (+hc_mov, (+hc_pro, (+hc_fn, (+hc_mm, (+hc_br, (+hc_ba, (+hc_se, (+hc_ex, (+hc_wa, (+hc_g0, (+hc_g1, hc_slots)))))))))))) = sp
  k(hc_pre, hc_mov, hc_pro, hc_fn, hc_mm, hc_br, hc_ba, hc_se, hc_ex, hc_wa, hc_g0, hc_g1, hc_slots)

def Start.oom_steps(+nf: Nat) -> Nat:
  Nat.add(24n, Nat.add(Nat.add(2n, Nat.mul(12n, nf)), 13n))

def Start.ok_steps(+nf: Nat) -> Nat:
  Nat.add(24n, Nat.add(Nat.add(2n, Nat.mul(12n, nf)), 22n))

def glob_rel.grow(+xb: XM.Bytes, +gs: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nu: U32, +argc: Word(64n),
  hg: Iv.GlobRel(xb, gs, p0, p1, nu, argc)) -> {St.Bytes.load64(xb, H.W64(256, 96)) == St.Grow.va() : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (gg0, _))))))))))))) = hg
  gg0

def glob_rel.flat_grow(+xb: XM.Bytes, +gs: List<&2, Sx.Wasm.Value>, +p0: Word(64n), +p1: Word(64n), +nu: U32, +argc: Word(64n),
  hg: Iv.GlobRel(xb, gs, p0, p1, nu, argc)) -> {St.Bytes.load64(xb, H.W64(256, 104)) == St.FlatGrow.va() : Word(64n)}:
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, gg1))))))))))))) = hg
  gg1

def Start.env(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs(), +argc: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode) -> Mc.Env:
  +nf = List.length(&2, Sl.Slot, ss)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +size = List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{}))
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +file = Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail))
  +m_ld = El.Loaded.bytes(file, full, argc)
  Mc.Env{bss, lo, hi, m_ld, None{}, H.W64(0, 17), H.W64(0, 1), St.Batch.va(), 0n, pages, grows, calls, stdin, stdout, mode}

def start.oom(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +tail: Bs(), +argc: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hnf: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})))) == True{} : Bool},
  +hbss_1m: {U32.is_le(1048576, Md.Bss.memsz(U32.from_nat(List.length(&2, Sl.Slot, ss)))) == True{} : Bool},
  +hoom: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == False{} : Bool}) ->
  ExitRes(Start.oom_steps(List.length(&2, Sl.Slot, ss)),
    XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()),
      El.Loaded.mem.of(List.length(&2, Sl.Slot, ss), Nat.add(List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), 2048n),
        Md.Module.code(List.length(&2, Sl.Slot, ss), List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})), Lb.Slots.bytes(ss, n, tail)), argc),
      0n, pages, grows, calls, bits, stdin, stdout, mode},
    XW.U64.one(), stdout, mode):
  +nf = List.length(&2, Sl.Slot, ss)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +size = List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{}))
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +file = Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail))
  +m_ld = El.Loaded.bytes(file, full, argc)
  +e0 = Start.env(ss, n, tail, argc, pages, grows, calls, stdin, stdout, mode)
  +q_init: XE.State = XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), XM.Mem{Vs0(bss, lo, hi), m_ld, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +xb_p = Prologue.xb(m_ld, nu, argc)
  +q_pro: XE.State = XE.State{Prologue.rs(nu, argc), XM.Mem{Vs0(bss, lo, hi), xb_p, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +cs_p = prologue.code_same(m_ld, nu, argc)
  +hargc = St.load64.store64.eq(XM.Bytes.write_list(XEl.File.take(file, 0n, full), XM.Bytes.zero{}, El.Code.va()), XEl.Stack.rsp(), argc)
  unpack_stub_spans(nu, bss, lo, hi, m_ld, ss, n,
    ExitRes(Start.oom_steps(nf), q_init, XW.U64.one(), stdout, mode),
    stub_spans.of_loaded(nf, ss, n, tail, argc, hf39),
    +hc_pre => +hc_mov => +hc_pro => +hc_fn => +hc_mm => +hc_br => +hc_ba => +hc_se => +hc_ex => +hc_wa => +hc_g0 => +hc_g1 => hc_slots =>
      +hst_pro = prologue.steps(nu, argc, bss, lo, hi, m_ld, pages, grows, calls, bits, stdin, stdout, mode, hbss_1m, hargc, hc_pre, hc_mov, hc_pro)
      +fn_res = fn_loop.go(ss, n, nf, argc, e0, xb_p, St.Slots.va(), 0,
        St.Data.va(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.Flags.logic(32n, Word.zero(32n)),
        pages, grows, calls, bits, stdin, stdout, mode, hnf, {==}, Op.u32.le.refl(bss), cs_p, hc_fn, hc_slots)
      unpack_fn_loop(ss, n, nf, argc, e0, xb_p, St.Slots.va(), 0,
        St.Data.va(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.Flags.logic(32n, Word.zero(32n)),
        pages, grows, calls, bits, stdin, stdout, mode,
        ExitRes(Start.oom_steps(nf), q_init, XW.U64.one(), stdout, mode),
        fn_res,
        +xb_fn => +va_e => +r0_e => +r1_e => +r2_e => +r9_e => +fl_e => +bits_fn => +hst_fn => +hw_fn => _ =>
          +cs_fn = fn_write.code_same(xb_p, xb_fn, m_ld, 1048576, cs_p, hw_fn)
          +q_fn: XE.State = XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb_fn, XM.Mmap.start()}, 0n, pages, grows, calls, bits_fn, stdin, stdout, mode}
          +q_oom: XE.State = XE.State{Mmaps.rs_oom(argc), XM.Mem{Vs0(bss, lo, hi), xb_fn, XM.Mmap.start()}, 0n, pages, grows, calls, bits_fn, stdin, stdout, mode}
          +hst_mm = mmaps.oom(nu, argc, bss, lo, hi, m_ld, xb_fn, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, pages, grows, calls, bits_fn, stdin, stdout, mode, hoom, cs_fn, hc_mm)
          unpack_exit(3n, q_oom, XW.U64.one(), stdout, mode,
            ExitRes(Start.oom_steps(nf), q_init, XW.U64.one(), stdout, mode),
            exit_1(VK.vs0{}, bss, lo, hi, m_ld, Mmaps.rs_oom(argc), xb_fn, XM.Mmap.start(), 0n, pages, grows, calls, bits_fn, stdin, stdout, mode, {==}, cs_fn, hc_ex),
            +q_ex => +hst_ex => hes_ex =>
              (q_ex, (XSt.steps.trans(24n, Nat.add(Nat.add(2n, Nat.mul(12n, nf)), 13n), q_init, q_pro, q_ex, hst_pro,
                XSt.steps.trans(Nat.add(2n, Nat.mul(12n, nf)), 13n, q_pro, q_fn, q_ex, hst_fn,
                  XSt.steps.trans(10n, 3n, q_fn, q_oom, q_ex, hst_mm, hst_ex))), hes_ex)))))

def StartBranchRes(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +tail: Bs(), +argc: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>, +wbits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode) -> Data:
  +nf = List.length(&2, Sl.Slot, ss)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +size = List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{}))
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +file = Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail))
  +m_ld = El.Loaded.bytes(file, full, argc)
  +e_br = Start.env(ss, n, tail, argc, pages, grows, calls, stdin, stdout, mode)
  +s_init = InW.Start(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), grows, wbits)
  Sigma<&2, &2, XM.Bytes, xb_fn =>
  Sigma<&2, &2, List<&2, Bool>, bits_fn =>
    K.P2(
      XSt.Steps(Start.ok_steps(nf),
        XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), El.Loaded.mem.of(nf, full, file, argc), 0n, pages, grows, calls, bits, stdin, stdout, mode},
        Mc.StateOf(e_br, Branch.rs(argc), xb_fn, bits_fn)),
    K.P2(St.CodeSame(xb_fn, m_ld),
    K.P2(StubSpans(nu, bss, lo, hi, m_ld, ss, n),
    K.P2(Wd.StoreRel(e_br, xb_fn, s_init, nu, argc, Tb.Table(nf)),
         Wd.FnWorld(e_br, xb_fn, ss, n, w, a, r, ns)))))>>

def slots_fns.len(ss: List<&2, Sl.Slot>, +n: Nu.Nums) ->
  {List.length(&2, F.Fn, Sl.Slots.fns(ss, n)) == List.length(&2, Sl.Slot, ss) : Nat}:
  match ss:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, F.Fn, Sl.Slots.fns(rest, n)), List.length(&2, Sl.Slot, rest), slots_fns.len(rest, n))

def start.to_branch(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +tail: Bs(), +argc: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>, +wbits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +hnf: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hf39: {N.fits(39n, Nat.add(2048n, List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{})))) == True{} : Bool},
  +hbss_1m: {U32.is_le(1048576, Md.Bss.memsz(U32.from_nat(List.length(&2, Sl.Slot, ss)))) == True{} : Bool},
  +hok17: {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == True{} : Bool},
  +hsinv: Wd.SlotsInv(ss, n, Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns))) ->
  StartBranchRes(ss, n, w, a, r, ns, tail, argc, pages, grows, calls, bits, wbits, stdin, stdout, mode):
  +nf = List.length(&2, Sl.Slot, ss)
  +nu = U32.from_nat(nf)
  +bss = Md.Bss.memsz(nu)
  +size = List.length(&2, Word(8n), Lb.Slots.bytes(ss, n, Nil{}))
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +file = Md.Module.code(nf, size, Lb.Slots.bytes(ss, n, tail))
  +m_ld = El.Loaded.bytes(file, full, argc)
  +e_br = Start.env(ss, n, tail, argc, pages, grows, calls, stdin, stdout, mode)
  +q_init: XE.State = XE.State{XE.Regs.init(El.Entry(), XEl.Stack.rsp()), XM.Mem{Vs0(bss, lo, hi), m_ld, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +xb_p = Prologue.xb(m_ld, nu, argc)
  +q_pro: XE.State = XE.State{Prologue.rs(nu, argc), XM.Mem{Vs0(bss, lo, hi), xb_p, XM.Mmap.start()}, 0n, pages, grows, calls, bits, stdin, stdout, mode}
  +cs_p = prologue.code_same(m_ld, nu, argc)
  +mb0_ld = mem_bytes.of_loaded(nf, ss, n, tail, argc, 512, hf39, {==}, {==})
  +mb1_ld = mem_bytes.of_loaded(nf, ss, n, tail, argc, 514, hf39, {==}, {==})
  +mb0_p = prologue.mem_bytes(m_ld, nu, argc, 512, mb0_ld, {==})
  +mb1_p = prologue.mem_bytes(m_ld, nu, argc, 514, mb1_ld, {==})
  +grel_p = prologue.glob_rel(m_ld, nu, argc)
  +sp = stub_spans.of_loaded(nf, ss, n, tail, argc, hf39)
  +hf39_c: {N.fits(39n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {N.fits(39n, _) == True{} : Bool}; hf39)
  +h2k: {Nat.is_le(2048n, full) == True{} : Bool} = (%K.add.comm(2048n, size) : {Nat.is_le(2048n, _) == True{} : Bool}; K.le.add(2048n, size))
  +bnds = El.code_seg.bounds(full, hf39_c, h2k)
  +hcode_le: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Data.va()) == True{} : Bool} =
    K.p2.fst({XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool},
      {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool},
      K.p2.snd(
        K.P2({XW.U64.ge_u(Word.add(64n, El.Code.va(), H.W64(hi, lo)), El.Code.va()) == True{} : Bool},
             {XW.U64.gt_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Code.va()) == True{} : Bool}),
        K.P2({XW.U64.le_u(XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo))), El.Data.va()) == True{} : Bool},
             {XW.U64.le_u(Word.add(64n, El.Entry(), XW.U64.one()), XM.Page.round4k(Word.add(64n, El.Code.va(), H.W64(hi, lo)))) == True{} : Bool}), bnds))
  +hargc = St.load64.store64.eq(XM.Bytes.write_list(XEl.File.take(file, 0n, full), XM.Bytes.zero{}, El.Code.va()), XEl.Stack.rsp(), argc)
  unpack_stub_spans(nu, bss, lo, hi, m_ld, ss, n,
    StartBranchRes(ss, n, w, a, r, ns, tail, argc, pages, grows, calls, bits, wbits, stdin, stdout, mode),
    sp,
    +hc_pre => +hc_mov => +hc_pro => +hc_fn => +hc_mm => +hc_br => +hc_ba => +hc_se => +hc_ex => +hc_wa => +hc_g0 => +hc_g1 => hc_slots =>
      +hst_pro = prologue.steps(nu, argc, bss, lo, hi, m_ld, pages, grows, calls, bits, stdin, stdout, mode, hbss_1m, hargc, hc_pre, hc_mov, hc_pro)
      +fn_res = fn_loop.go(ss, n, nf, argc, e_br, xb_p, St.Slots.va(), 0,
        St.Data.va(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.Flags.logic(32n, Word.zero(32n)),
        pages, grows, calls, bits, stdin, stdout, mode, hnf, {==}, Op.u32.le.refl(bss), cs_p, hc_fn, hc_slots)
      unpack_fn_loop(ss, n, nf, argc, e_br, xb_p, St.Slots.va(), 0,
        St.Data.va(), XW.U64.zero(), XW.U64.zero(), XW.U64.zero(), XW.Flags.logic(32n, Word.zero(32n)),
        pages, grows, calls, bits, stdin, stdout, mode,
        StartBranchRes(ss, n, w, a, r, ns, tail, argc, pages, grows, calls, bits, wbits, stdin, stdout, mode),
        fn_res,
        +xb_fn => +va_e => +r0_e => +r1_e => +r2_e => +r9_e => +fl_e => +bits_fn => +hst_fn => +hw_fn => hsat =>
          +cs_fn = fn_write.code_same(xb_p, xb_fn, m_ld, 1048576, cs_p, hw_fn)
          +mb0_fn = fn_write.mem_bytes(xb_p, xb_fn, 512, WmM.Wasm.Bytes.zero{}, 1048576, {==}, mb0_p, hw_fn)
          +mb1_fn = fn_write.mem_bytes(xb_p, xb_fn, 514, WmM.Wasm.Bytes.zero{}, 1048576, {==}, mb1_p, hw_fn)
          +gs_init = InW.Gls.values(Mp.Regs(Md.Regs.start(Rt.Layout.main())))
          +grel_fn = fn_write.glob_rel(xb_p, xb_fn, gs_init, H.W64(0, 17), H.W64(0, 1), nu, argc, grel_p, hw_fn)
          +q_fn: XE.State = XE.State{FnLoop.rs(nu, argc, va_e, nu, r0_e, r1_e, r2_e, r9_e, fl_e, H.W64(0, 4194674)), XM.Mem{Vs0(bss, lo, hi), xb_fn, XM.Mmap.start()}, 0n, pages, grows, calls, bits_fn, stdin, stdout, mode}
          +q_br: XE.State = Mc.StateOf(e_br, Branch.rs(argc), xb_fn, bits_fn)
          +hst_mm = mmaps.ok(nu, argc, bss, lo, hi, m_ld, xb_fn, va_e, r0_e, r1_e, r2_e, r9_e, fl_e, pages, grows, calls, bits_fn, stdin, stdout, mode, hok17, cs_fn, hc_mm)
          +hst_all = XSt.steps.trans(24n, Nat.add(Nat.add(2n, Nat.mul(12n, nf)), 22n), q_init, q_pro, q_br, hst_pro,
            XSt.steps.trans(Nat.add(2n, Nat.mul(12n, nf)), 22n, q_pro, q_fn, q_br, hst_fn, hst_mm))
          +hg0_eq = glob_rel.grow(xb_fn, gs_init, H.W64(0, 17), H.W64(0, 1), nu, argc, grel_fn)
          +hg1_eq = glob_rel.flat_grow(xb_fn, gs_init, H.W64(0, 17), H.W64(0, 1), nu, argc, grel_fn)
          +htabs_eq = Equal.cong(Nat, List<&2, Ex.Wasm.Tab>, k => [Tb.Table(k)], List.length(&2, F.Fn, Sl.Slots.fns(ss, n)), nf, slots_fns.len(ss, n))
          +srel: Wd.StoreRel(e_br, xb_fn, InW.Start(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), grows, wbits), nu, argc, Tb.Table(nf)) =
            (17, (1, (WmM.Wasm.Bytes.zero{}, (WmM.Wasm.Bytes.zero{},
              ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (mb0_fn, (mb1_fn, (htabs_eq, ({==}, ({==}, (grel_fn, cs_fn)))))))))))))))))
          +fworld: Wd.FnWorld(e_br, xb_fn, ss, n, w, a, r, ns) =
            (hnf, (hw, (hbss_1m, (Op.u32.le.refl(bss), (hcode_le, (hg0_eq, (hg1_eq, (hc_g0, (hc_g1, (hsat, (hsinv, Unit{})))))))))))
          (xb_fn, (bits_fn, (hst_all, (cs_fn, (sp, (srel, fworld))))))))
