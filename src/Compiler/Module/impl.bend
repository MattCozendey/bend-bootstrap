import Base
import ../shared/bytes.bend as By
import ../Native/impl.bend as Nt
import ../Emit/impl.bend as Em
import ../Runtime/impl.bend as Rt

# Module (x86-64 Linux ELF64)
# ===========================
#
# Static x86-64 Linux ELF64 executable layout:
#   0x000..0x03F (64B)  : ELF64 header (e_entry = 0x4000B0)
#   0x040..0x0AF (112B) : 2 PT_LOAD headers (RX at 0x400000, RW BSS at 0x200000000)
#   0x0B0..0x574 (1221B): _start + batch/session I/O + __write_all + __grow + __flat_grow
#   0x575..0x7FF (651B) : zero padding to 0x800 (2048B)
#   0x800..             : F[0] ++ F[1] ++ ... ++ F[n-1], each [u32 size, u32 arity, x86 code]
#   after code          : optional trailing debug names (not mapped by PT_LOAD 0)

# Exports
# -------
# Retained as minimal stub functions so Link's runtime object structure stays intact.

def Export.alloc() -> Em.Body:
  Em.Body{0, None{}, Em.Put.get(0, Em.Put.extend(Con{Em.Instr.call{U32.from_nat(Rt.Rt.alloc()), 1}, Em.Put.wrap(Nil{})}))}

def Export.run() -> Em.Body:
  Em.Body{1, None{}, Em.Put.get(0, Em.Put.extend(Em.Put.get(1, Em.Put.extend(Con{Em.Instr.call{U32.from_nat(Rt.Rt.run()), 2}, Em.Put.wrap(Nil{})}))))}

def Regs.save(n: Nat, +i: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Em.Put.get(0, Con{Em.Instr.reg{U32.from_nat(i)}, Con{Em.Instr.store{Em.Eight(i)}, Regs.save(p, 1n+i, ps)}})

def Regs.load(n: Nat, +i: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match n:
    case 0n:
      ps
    case 1n+p:
      Em.Put.get(0, Con{Em.Instr.load{Em.Eight(i)}, Con{Em.Instr.reg_set{U32.from_nat(i)}, Regs.load(p, 1n+i, ps)}})

def Export.save() -> Em.Body:
  Em.Body{0, None{}, Regs.save(8n, 0n, Em.Put.get(0, Nil{}))}

def Export.load() -> Em.Body:
  Em.Body{0, None{}, Regs.load(8n, 0n, Em.Put.get(0, Nil{}))}

def Regs.start(y: Rt.Layout) -> List<&2, U32>:
  match y:
    case Rt.Layout{+start, nursery, spare, +slack, pages, _, _}:
      +old = U32.add(start, nursery)
      [start, U32.sub(old, spare), old, U32.add(slack, old), old, U32.add(slack, old), U32.mul(pages, U32.from_nat(Nt.Page.words()))]

# Little-endian writers
# ---------------------

def Put.u16(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(x, By.Put(U32.shrn(x, 8n), r))

def Put.u32(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(x, By.Put(U32.shrn(x, 8n), By.Put(U32.shrn(x, 16n), By.Put(U32.shrn(x, 24n), r))))

def Put.u64(lo: U32, hi: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.u32(lo, Put.u32(hi, r))

def Puts.times(n: Nat, +b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      By.Put(b, Puts.times(p, b, r))

# Runtime _start + syscall stubs (1152 bytes, num_funcs u32 patched at offset 30)
# ------------------------------------------------------------------------------

def Stub.pre(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([72, 139, 28, 36, 73, 191, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 95, 88, 65, 186], r)

def Stub.post.p0(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([77, 137, 87, 80, 72, 141, 5, 106, 3, 0, 0, 73, 137, 71, 96, 72, 141, 5, 204, 3, 0, 0, 73, 137, 71, 104, 73, 199, 7, 0, 32, 0, 0, 73, 199, 71, 8, 0, 30, 16, 0, 73, 199, 71, 16, 0, 32, 16, 0, 73, 199, 71, 24, 0, 32, 48, 0, 73, 199, 71, 32, 0, 32, 16], r)

def Stub.post.p1(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([0, 73, 199, 71, 40, 0, 32, 48, 0, 73, 199, 71, 48, 0, 0, 17, 0, 72, 184, 0, 0, 0, 0, 0, 1, 0, 0, 73, 137, 71, 56, 73, 199, 71, 64, 17, 0, 0, 0, 73, 199, 71, 72, 1, 0, 0, 0, 77, 141, 183, 0, 0, 16, 0, 190, 0, 8, 64, 0, 49, 255, 77, 139, 71], r)

def Stub.post.p2(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([80, 76, 57, 199, 115, 36, 72, 139, 6, 139, 86, 8, 72, 141, 78, 16, 73, 137, 249, 73, 193, 225, 4, 75, 137, 12, 14, 75, 137, 84, 14, 8, 72, 141, 116, 6, 16, 72, 255, 199, 235, 215, 49, 255, 190, 0, 0, 17, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255], r)

def Stub.post.p3(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 97, 2, 0, 0, 73, 137, 196, 49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72], r)

def Stub.post.p4(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([61, 1, 240, 255, 255, 15, 131, 47, 2, 0, 0, 73, 137, 197, 73, 131, 127, 88, 1, 15, 135, 20, 1, 0, 0, 49, 255, 190, 0, 0, 1, 0, 186, 3, 0, 0, 0, 65, 186, 34, 0, 0, 0, 73, 199, 192, 255, 255, 255, 255, 69, 49, 201, 184, 9, 0, 0, 0, 15, 5, 72, 61, 1, 240], r)

def Stub.post.p5(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([255, 255, 15, 131, 242, 1, 0, 0, 72, 137, 197, 187, 0, 0, 1, 0, 69, 49, 192, 73, 57, 216, 114, 41, 72, 137, 239, 72, 137, 222, 72, 141, 20, 27, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 15, 131, 191, 1, 0, 0, 72, 137, 197, 72, 1], r)

def Stub.post.p6(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([219, 49, 255, 74, 141, 116, 5, 0, 72, 137, 218, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 228, 72, 61, 1, 240, 255, 255, 15, 131, 145, 1, 0, 0, 73, 1, 192, 235, 165, 85, 83, 65, 80, 72, 131, 236, 8, 76, 137, 192, 65, 187, 112, 1, 0, 0, 67], r)

def Stub.post.p7(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([255, 20, 30, 72, 131, 196, 8, 65, 88, 91, 93, 72, 131, 248, 255, 15, 132, 101, 1, 0, 0, 65, 137, 193, 75, 141, 60, 12, 49, 201, 76, 57, 193, 115, 12, 138, 84, 13, 0, 136, 20, 15, 72, 255, 193, 235, 239, 72, 137, 239, 72, 137, 222, 184, 11, 0, 0, 0, 15, 5, 76, 137, 200, 76], r)

def Stub.post.p8(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30, 72, 133, 192, 15, 133, 49, 1, 0, 0, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 42, 1, 0, 0, 49, 255, 233, 28, 1, 0, 0, 72, 131, 236, 16, 72, 137, 229, 69, 49, 192, 73, 131, 248, 4, 115, 63, 49, 255, 74], r)

def Stub.post.p9(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([141, 116, 5, 0, 72, 199, 194, 4, 0, 0, 0, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 218, 72, 61, 1, 240, 255, 255, 15, 131, 209, 0, 0, 0, 73, 1, 192, 235, 201, 77, 133, 192, 15, 132, 191, 0, 0, 0, 233, 190, 0, 0, 0, 68, 139, 69, 0], r)

def Stub.post.p10(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([72, 131, 196, 16, 65, 80, 72, 131, 236, 8, 76, 137, 192, 65, 187, 112, 1, 0, 0, 67, 255, 20, 30, 72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0, 65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218], r)

def Stub.post.p11(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99, 72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30, 72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28], r)

def Stub.post.p12(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([36, 65, 139, 84, 36, 4, 137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255, 49, 255, 235, 15, 191, 1, 0, 0, 0, 235], r)

def Stub.post.p13(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([8, 72, 137, 223, 235, 3, 72, 137, 199, 184, 231, 0, 0, 0, 15, 5, 72, 133, 210, 116, 31, 191, 1, 0, 0, 0, 184, 1, 0, 0, 0, 15, 5, 72, 131, 248, 252, 116, 238, 72, 133, 192, 126, 206, 72, 1, 198, 72, 41, 194, 117, 225, 195, 80, 81, 82, 86, 87, 65, 80, 65, 81, 65, 82], r)

def Stub.post.p14(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([65, 83, 137, 216, 73, 139, 127, 64, 72, 141, 20, 7, 72, 129, 250, 0, 0, 1, 0, 119, 56, 72, 137, 254, 72, 193, 230, 16, 72, 193, 226, 16, 76, 137, 231, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 21, 73, 137, 196, 73, 139, 71, 64, 137], r)

def Stub.post.p15(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([218, 72, 1, 194, 73, 137, 87, 64, 72, 137, 195, 235, 5, 187, 255, 255, 255, 255, 65, 91, 65, 90, 65, 89, 65, 88, 95, 94, 90, 89, 88, 65, 255, 227, 80, 81, 82, 86, 87, 65, 80, 65, 81, 65, 82, 65, 83, 137, 216, 73, 139, 127, 72, 72, 141, 20, 7, 72, 129, 250, 0, 0, 1, 0], r)

def Stub.post.p16(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([119, 56, 72, 137, 254, 72, 193, 230, 16, 72, 193, 226, 16, 76, 137, 239, 65, 186, 1, 0, 0, 0, 184, 25, 0, 0, 0, 15, 5, 72, 61, 1, 240, 255, 255, 115, 21, 73, 137, 197, 73, 139, 71, 72, 137, 218, 72, 1, 194, 73, 137, 87, 72, 72, 137, 195, 235, 5, 187, 255, 255, 255, 255, 65], r)

def Stub.post.p17(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([91, 65, 90, 65, 89, 65, 88, 95, 94, 90, 89, 88, 65, 255, 227], r)

def Stub.post(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Stub.post.p0(Stub.post.p1(Stub.post.p2(Stub.post.p3(Stub.post.p4(Stub.post.p5(Stub.post.p6(Stub.post.p7(Stub.post.p8(Stub.post.p9(Stub.post.p10(Stub.post.p11(Stub.post.p12(Stub.post.p13(Stub.post.p14(Stub.post.p15(Stub.post.p16(Stub.post.p17(r))))))))))))))))))

# ELF64 Header (64B) + 2 PT_LOAD headers (112B) + Stub (1127B) + pad (745B) = 2048B (0x800)
def Elf.ehdr(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Puts([127, 69, 76, 70, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    Put.u16(2, Put.u16(62, Put.u32(1,
      Put.u64(4194480, 0, Put.u64(64, 0, Put.u64(0, 0, Put.u32(0,
        Put.u16(64, Put.u16(56, Put.u16(2, Put.u16(0, Put.u16(0, Put.u16(0, r))))))))))))))

# PT_LOAD 0: RX at 0x400000, filesz = memsz = 2048 + size (64-bit)
def Elf.ph0(+lo: U32, +hi: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.u32(1, Put.u32(5,
    Put.u64(0, 0, Put.u64(4194304, 0, Put.u64(4194304, 0,
      Put.u64(lo, hi, Put.u64(lo, hi, Put.u64(4096, 0, r))))))))

# PT_LOAD 1: RW BSS at 0x10000000000 (1 TiB), filesz = 0, memsz = 1 MiB + align4k(n * 16)
def Elf.ph1(memsz: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.u32(1, Put.u32(6,
    Put.u64(0, 0, Put.u64(0, 256, Put.u64(0, 256,
      Put.u64(0, 0, Put.u64(memsz, 0, Put.u64(4096, 0, r))))))))

def Elf.pad(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Puts.times(745n, 0, r)

# Pieces (preserving Link's piece structure)
# ------------------------------------------

def Module.start(top: Nat, n: Nat, tz: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  r

def Module.table(n: Nat, alloc: Nat, run: Nat, z: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  r

def Module.tables(n: Nat, alloc: Nat, run: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  r

def Nat.hi32(x: Nat) -> U32:
  U32.from_nat(Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n))

def Bss.memsz(nu: U32) -> U32:
  +fn_bytes = U32.shln(nu, 4n)
  +aligned = U32.and(U32.add(fn_bytes, 4095), 4294963200)
  U32.add(1048576, aligned)

def Module.code(n: Nat, size: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Nat.hi32(full)
  +nu = U32.from_nat(n)
  Elf.ehdr(Elf.ph0(lo, hi, Elf.ph1(Bss.memsz(nu), Stub.pre(Put.u32(nu, Stub.post(Elf.pad(r)))))))

# Optional trailing debug names (outside PT_LOAD 0 p_filesz)
def Names.head(z: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(0, Put.u32(U32.from_nat(z), r))

def Bytes.size(c: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), c)

def Names.section(+ns: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Names.head(Bytes.size(ns), ns)

def Module.bytes(top: Nat, n: Nat, ts: List<&2, Word(8n)>, alloc: Nat, run: Nat, size: Nat, code: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Module.code(n, size, code)
