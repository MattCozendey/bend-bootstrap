import Base
import ../../Shared/shared.bend as Sd
import ./word.bend as W
import ./memory.bend as M

# ELF64 Loader
# ============
#
# Static Linux x86-64 ELF64 loader matching Rattle x86-user (X86User/Abi/Elf).
# Returns None (unsupported) for any malformed, overlapping, or non-static ELF64.

type Loaded is Data:
  Loaded{entry: Word(64n), rsp: Word(64n), mem: M.Mem}

type Phdr is Data:
  Phdr{ptype: Word(32n), flags: Word(32n), offset: Word(64n), vaddr: Word(64n), filesz: Word(64n), memsz: Word(64n), align: Word(64n)}

# Byte slice readers on file image
# --------------------------------

def File.byte(bs: List<&2, Word(8n)>, at: Nat) -> Maybe<&2, Word(8n)>:
  List.get(&2, Word(8n), bs, at)

def File.take(bs: List<&2, Word(8n)>, at: Nat, len: Nat) -> List<&2, Word(8n)>:
  List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, at), len)

def File.u16.of(bs: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match bs:
    case Con{b0, Con{b1, _}}:
      Some{U32.add(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n))}
    case _:
      None{}

def File.u16(bs: List<&2, Word(8n)>, at: Nat) -> Maybe<&2, U32>:
  File.u16.of(List.drop(&2, Word(8n), bs, at))

def File.u32.of(bs: List<&2, Word(8n)>) -> Maybe<&2, Word(32n)>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, _}}}}:
      Some{W.U64.of_bytes4(b0, b1, b2, b3)}
    case _:
      None{}

def File.u32(bs: List<&2, Word(8n)>, at: Nat) -> Maybe<&2, Word(32n)>:
  File.u32.of(List.drop(&2, Word(8n), bs, at))

def File.u64.of(bs: List<&2, Word(8n)>) -> Maybe<&2, Word(64n)>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, _}}}}}}}}:
      Some{W.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)}
    case _:
      None{}

def File.u64(bs: List<&2, Word(8n)>, at: Nat) -> Maybe<&2, Word(64n)>:
  File.u64.of(List.drop(&2, Word(8n), bs, at))

# ELF64 header validation (matching X86User.Abi.Elf.isElf & Kind.parse)
# ----------------------------------------------------------------------

def Elf.is_magic(bs: List<&2, Word(8n)>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, _}}}}}}}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(b0), 127),
        Bool.and(U32.is_eq(Sd.Byte.to_u32(b1), 69),
          Bool.and(U32.is_eq(Sd.Byte.to_u32(b2), 76),
            Bool.and(U32.is_eq(Sd.Byte.to_u32(b3), 70),
              Bool.and(U32.is_eq(Sd.Byte.to_u32(b4), 2),
                Bool.and(U32.is_eq(Sd.Byte.to_u32(b5), 1),
                  U32.is_eq(Sd.Byte.to_u32(b6), 1)))))))
    case _:
      False{}

def Phdr.parse.p7(pt: Word(32n), fl: Word(32n), off: Word(64n), va: Word(64n), fs: Word(64n), ms: Word(64n), al: Maybe<&2, Word(64n)>) -> Maybe<&2, Phdr>:
  match al:
    case Some{a}:
      Some{Phdr{pt, fl, off, va, fs, ms, a}}
    case None{}:
      None{}

def Phdr.parse.p6(pt: Word(32n), fl: Word(32n), off: Word(64n), va: Word(64n), fs: Word(64n), ms: Maybe<&2, Word(64n)>, s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match ms:
    case Some{m}:
      Phdr.parse.p7(pt, fl, off, va, fs, m, File.u64(s, 48n))
    case None{}:
      None{}

def Phdr.parse.p5(pt: Word(32n), fl: Word(32n), off: Word(64n), va: Word(64n), fs: Maybe<&2, Word(64n)>, +s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match fs:
    case Some{f}:
      Phdr.parse.p6(pt, fl, off, va, f, File.u64(s, 40n), s)
    case None{}:
      None{}

def Phdr.parse.p4(pt: Word(32n), fl: Word(32n), off: Word(64n), va: Maybe<&2, Word(64n)>, +s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match va:
    case Some{v}:
      Phdr.parse.p5(pt, fl, off, v, File.u64(s, 32n), s)
    case None{}:
      None{}

def Phdr.parse.p3(pt: Word(32n), fl: Word(32n), off: Maybe<&2, Word(64n)>, +s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match off:
    case Some{o}:
      Phdr.parse.p4(pt, fl, o, File.u64(s, 16n), s)
    case None{}:
      None{}

def Phdr.parse.p2(pt: Word(32n), fl: Maybe<&2, Word(32n)>, +s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match fl:
    case Some{f}:
      Phdr.parse.p3(pt, f, File.u64(s, 8n), s)
    case None{}:
      None{}

def Phdr.parse.p1(pt: Maybe<&2, Word(32n)>, +s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  match pt:
    case Some{p}:
      Phdr.parse.p2(p, File.u32(s, 4n), s)
    case None{}:
      None{}

def Phdr.parse(+s: List<&2, Word(8n)>) -> Maybe<&2, Phdr>:
  Phdr.parse.p1(File.u32(s, 0n), s)

def Phdrs.parse.cons(p: Maybe<&2, Phdr>, rest: Maybe<&2, List<&2, Phdr>>) -> Maybe<&2, List<&2, Phdr>>:
  match p rest:
    case Some{h} Some{t}:
      Some{Con{h, t}}
    case _ _:
      None{}

def Phdrs.parse(n: Nat, +s: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Phdr>>:
  match n:
    case 0n:
      Some{Nil{}}
    case 1n+k:
      Phdrs.parse.cons(Phdr.parse(s), Phdrs.parse(k, List.drop(&2, Word(8n), s, 56n)))

# Segment loading & disjointness
# ------------------------------

# Kernel initial stack VMA: [0x700000000000, 0x800000000000) (16 TiB), rsp = 0x7fffffffef10
def Stack.base() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.zero()), W.U64.lo32(W.U64.of_u32(28672)))

def Stack.len() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.zero()), W.U64.lo32(W.U64.of_u32(4096)))

def Stack.rsp() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.of_u32(4294962960)), W.U64.lo32(W.U64.of_u32(32767)))

def User.max_va() -> Word(64n):
  Sd.Word.cat(32n, 32n, W.U64.lo32(W.U64.zero()), W.U64.lo32(W.U64.of_u32(28672)))

def Vma.disjoint(a: M.Vma, b: M.Vma) -> Bool:
  match a b:
    case M.Vma{+ba, +la, _, _, _} M.Vma{+bb, +lb, _, _, _}:
      Bool.or(W.U64.le_u(Word.add(64n, ba, la), bb), W.U64.le_u(Word.add(64n, bb, lb), ba))

def Vmas.disjoint(vs: List<&2, M.Vma>, +v: M.Vma) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{u, rest}:
      Bool.and(Vma.disjoint(u, v), Vmas.disjoint(rest, v))

def Page.down4k(x: Word(64n)) -> Word(64n):
  +mask = Word.sub(64n, W.U64.zero(), W.U64.of_u32(4096))
  Word.and(64n, x, mask)

def Page.off4k(x: Word(64n)) -> Word(64n):
  Word.and(64n, x, W.U64.of_u32(4095))

def Bit.set(w: Word(32n), mask: U32) -> Bool:
  Bool.not(Sd.Word.is_zero(32n, Word.and(32n, w, Sd.Word.from_nat(32n, U32.to_nat(mask)))))

def Load.seg.if(ok: Bool, more: Unit -> Maybe<&2, M.Mem>) -> Maybe<&2, M.Mem>:
  match ok:
    case True{}:
      more(Unit{})
    case False{}:
      None{}

def Load.segs(ps: List<&2, Phdr>, +file: List<&2, Word(8n)>, +flen: Word(64n), +vs: List<&2, M.Vma>, bytes: M.Bytes) -> Maybe<&2, M.Mem>:
  match ps:
    case Nil{}:
      Some{M.Mem{vs, bytes, M.Mmap.start()}}
    case Con{Phdr{+pt, +fl, +off, +va, +fs, +ms, +al}, rest}:
      +is_load = Cmp.is_eq(Word.cmp(32n, pt, Sd.Word.from_nat(32n, 1n)))
      +base = Page.down4k(va)
      +end = M.Page.round4k(Word.add(64n, va, ms))
      +vlen = Word.sub(64n, end, base)
      +v: M.Vma = M.Vma{base, vlen, Bit.set(fl, 4), Bit.set(fl, 2), Bit.set(fl, 1)}
      +ok = Bool.and(is_load,
        Bool.and(W.U64.ge_u(al, W.U64.of_u32(4096)),
          Bool.and(W.U64.eq(Page.off4k(off), Page.off4k(va)),
            Bool.and(W.U64.le_u(fs, ms),
              Bool.and(W.U64.ge_u(Word.add(64n, off, fs), off),
                Bool.and(W.U64.le_u(Word.add(64n, off, fs), flen),
                  Bool.and(W.U64.ge_u(Word.add(64n, va, ms), va),
                    Bool.and(W.U64.gt_u(end, base),
                      Bool.and(W.U64.le_u(end, User.max_va()), Vmas.disjoint(vs, v))))))))))
      Load.seg.if(ok, u => Load.segs(rest, file, flen, Con{v, vs},
        M.Bytes.write_list(File.take(file, Word.to_nat(64n, off), Word.to_nat(64n, fs)), bytes, va)))

def Elf.finish.if(ok: Bool, entry: Word(64n), mem: M.Mem) -> Maybe<&2, Loaded>:
  match ok:
    case True{}:
      Some{Loaded{entry, Stack.rsp(), mem}}
    case False{}:
      None{}

def Elf.finish(m: Maybe<&2, M.Mem>, +entry: Word(64n), argc: Word(64n)) -> Maybe<&2, Loaded>:
  match m:
    case None{}:
      None{}
    case Some{M.Mem{+vs, bytes, next}}:
      +stk: M.Vma = M.Vma{Stack.base(), Stack.len(), True{}, True{}, False{}}
      +mem2: M.Mem = M.Mem{Con{stk, vs}, M.Bytes.write_list(W.U64.to_bytes8(argc), bytes, Stack.rsp()), next}
      Elf.finish.if(M.Vmas.can(vs, entry, W.U64.one(), False{}, False{}, True{}), entry, mem2)

def Elf.load.phdrs(ps: Maybe<&2, List<&2, Phdr>>, file: List<&2, Word(8n)>, flen: Word(64n), entry: Word(64n), argc: Word(64n)) -> Maybe<&2, Loaded>:
  match ps:
    case Some{qs}:
      Elf.finish(Load.segs(qs, file, flen, Nil{}, M.Bytes.zero{}), entry, argc)
    case None{}:
      None{}

def Elf.load.check(ok: Bool, +file: List<&2, Word(8n)>, flen: Word(64n), entry: Word(64n), phoff: Nat, phnum: Nat, argc: Word(64n)) -> Maybe<&2, Loaded>:
  match ok:
    case True{}:
      Elf.load.phdrs(Phdrs.parse(phnum, List.drop(&2, Word(8n), file, phoff)), file, flen, entry, argc)
    case False{}:
      None{}

def Elf.load.hdr(
  +file: List<&2, Word(8n)>, +flen: Nat, argc: Word(64n),
  et: Maybe<&2, U32>, em: Maybe<&2, U32>, ev: Maybe<&2, Word(32n)>,
  en: Maybe<&2, Word(64n)>, po: Maybe<&2, Word(64n)>,
  eh: Maybe<&2, U32>, pe: Maybe<&2, U32>, pn: Maybe<&2, U32>
) -> Maybe<&2, Loaded>:
  match et em ev en po eh pe pn:
    case Some{t} Some{m} Some{v} Some{entry} Some{+phoff} Some{ehsz} Some{phent} Some{+phnum}:
      +p_off = Word.to_nat(64n, phoff)
      +p_num = U32.to_nat(phnum)
      +ok = Bool.and(Elf.is_magic(file),
        Bool.and(U32.is_eq(t, 2),
          Bool.and(U32.is_eq(m, 62),
            Bool.and(Cmp.is_eq(Word.cmp(32n, v, Sd.Word.from_nat(32n, 1n))),
              Bool.and(U32.is_eq(ehsz, 64),
                Bool.and(U32.is_eq(phent, 56),
                  Bool.and(Nat.is_le(1n, p_num),
                    Nat.is_le(Nat.add(p_off, Nat.mul(56n, p_num)), flen))))))))
      Elf.load.check(ok, file, W.U64.from_nat(flen), entry, p_off, p_num, argc)
    case _ _ _ _ _ _ _ _:
      None{}

def Elf.load(+file: List<&2, Word(8n)>, argc: Word(64n)) -> Maybe<&2, Loaded>:
  +flen = List.length(&2, Word(8n), file)
  Elf.load.hdr(file, flen, argc,
    File.u16(file, 16n), File.u16(file, 18n), File.u32(file, 20n),
    File.u64(file, 24n), File.u64(file, 32n),
    File.u16(file, 52n), File.u16(file, 54n), File.u16(file, 56n))
