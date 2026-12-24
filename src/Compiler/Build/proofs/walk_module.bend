# Build: the functions of a module, read back
# ===========================================
#
# The reader of ../spec.bend (Module.functions) reads the ELF64 function count at offset 206,
# the n function bodies starting at offset 2048, and the trailing debug names section,
# and gives back the functions of the slots: each function with the home that it comes from.

import Base
import ../../../Wasm/shared/decode.bend as Dc
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/num.bend as Nw
import ../../shared/wasm/func.bend as F
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ./kit.bend as K
import ./walk_codes.bend as Cd
import ./walk_read.bend as Rd
import ./walk_zip.bend as Zp

def Bs() -> Data:
  List<&2, Word(8n)>

def Fs() -> Data:
  Maybe<&2, List<&2, Sp.Function>>

# Dropping bytes
# --------------

def drop.nil(n: Nat) -> {Nil{} == List.drop(&2, Word(8n), Nil{}, n) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop.add(a: Nat, +b: Nat, xs: Bs()) -> {List.drop(&2, Word(8n), xs, Nat.add(a, b)) == List.drop(&2, Word(8n), List.drop(&2, Word(8n), xs, a), b) : Bs()}:
  match a xs:
    case 0n +ys:
      Equal.cong(Bs(), Bs(), zs => List.drop(&2, Word(8n), zs, b), ys, List.drop(&2, Word(8n), ys, 0n), Equal.sym(Bs(), List.drop(&2, Word(8n), ys, 0n), ys, Kt.drop.zero(Word(8n), ys)))
    case 1n++p Nil{}:
      drop.nil(b)
    case 1n+p Con{_, rest}:
      drop.add(p, b, rest)

def drop.times(n: Nat, +b: U32, +r: Bs()) -> {List.drop(&2, Word(8n), Md.Puts.times(n, b, r), n) == r : Bs()}:
  match n:
    case 0n:
      Kt.drop.zero(Word(8n), r)
    case 1n+p:
      drop.times(p, b, r)

def drop.step(+a: Nat, +b: Nat, +xs: Bs(), +ys: Bs(), +zs: Bs(), h1: {List.drop(&2, Word(8n), xs, a) == ys : Bs()}, h2: {List.drop(&2, Word(8n), ys, b) == zs : Bs()}) ->
  {List.drop(&2, Word(8n), xs, Nat.add(a, b)) == zs : Bs()}:
  Equal.trans(Bs(), List.drop(&2, Word(8n), xs, Nat.add(a, b)), List.drop(&2, Word(8n), List.drop(&2, Word(8n), xs, a), b), zs,
    drop.add(a, b, xs),
    (%Equal.sym(Bs(), List.drop(&2, Word(8n), xs, a), ys, h1) : {List.drop(&2, Word(8n), _, b) == zs : Bs()}; h2))

def drop.ehdr(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Elf.ehdr(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.ph0(+lo: U32, +hi: U32, +r: Bs()) -> {List.drop(&2, Word(8n), Md.Elf.ph0(lo, hi, r), 56n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.ph1(+memsz: U32, +r: Bs()) -> {List.drop(&2, Word(8n), Md.Elf.ph1(memsz, r), 56n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.pre(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.pre(r), 20n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.u32(+w: U32, +r: Bs()) -> {List.drop(&2, Word(8n), Md.Put.u32(w, r), 4n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p0(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p0(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p1(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p1(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p2(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p2(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p3(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p3(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p4(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p4(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p5(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p5(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p6(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p6(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p7(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p7(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p8(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p8(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p9(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p9(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p10(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p10(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p11(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p11(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p12(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p12(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p13(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p13(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p14(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p14(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p15(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p15(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p16(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p16(r), 64n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.p17(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post.p17(r), 11n) == r : Bs()}:
  Kt.drop.zero(Word(8n), r)

def drop.post(+r: Bs()) -> {List.drop(&2, Word(8n), Md.Stub.post(r), 1099n) == r : Bs()}:
  +r17 = Md.Stub.post.p17(r)
  +r16 = Md.Stub.post.p16(r17)
  +r15 = Md.Stub.post.p15(r16)
  +r14 = Md.Stub.post.p14(r15)
  +r13 = Md.Stub.post.p13(r14)
  +r12 = Md.Stub.post.p12(r13)
  +r11 = Md.Stub.post.p11(r12)
  +r10 = Md.Stub.post.p10(r11)
  +r9 = Md.Stub.post.p9(r10)
  +r8 = Md.Stub.post.p8(r9)
  +r7 = Md.Stub.post.p7(r8)
  +r6 = Md.Stub.post.p6(r7)
  +r5 = Md.Stub.post.p5(r6)
  +r4 = Md.Stub.post.p4(r5)
  +r3 = Md.Stub.post.p3(r4)
  +r2 = Md.Stub.post.p2(r3)
  +r1 = Md.Stub.post.p1(r2)
  +r0 = Md.Stub.post.p0(r1)
  drop.step(64n, 1035n, r0, r1, r, drop.p0(r1),
    drop.step(64n, 971n, r1, r2, r, drop.p1(r2),
      drop.step(64n, 907n, r2, r3, r, drop.p2(r3),
        drop.step(64n, 843n, r3, r4, r, drop.p3(r4),
          drop.step(64n, 779n, r4, r5, r, drop.p4(r5),
            drop.step(64n, 715n, r5, r6, r, drop.p5(r6),
              drop.step(64n, 651n, r6, r7, r, drop.p6(r7),
                drop.step(64n, 587n, r7, r8, r, drop.p7(r8),
                  drop.step(64n, 523n, r8, r9, r, drop.p8(r9),
                    drop.step(64n, 459n, r9, r10, r, drop.p9(r10),
                      drop.step(64n, 395n, r10, r11, r, drop.p10(r11),
                        drop.step(64n, 331n, r11, r12, r, drop.p11(r12),
                          drop.step(64n, 267n, r12, r13, r, drop.p12(r13),
                            drop.step(64n, 203n, r13, r14, r, drop.p13(r14),
                              drop.step(64n, 139n, r14, r15, r, drop.p14(r15),
                                drop.step(64n, 75n, r15, r16, r, drop.p15(r16),
                                  drop.step(64n, 11n, r16, r17, r, drop.p16(r17), drop.p17(r))))))))))))))))))

def drop.head(+n: Nat, +size: Nat, +x: Bs()) -> {List.drop(&2, Word(8n), Md.Module.code(n, size, x), 196n) == Md.Put.u32(U32.from_nat(n), Md.Stub.post(Md.Elf.pad(x))) : Bs()}:
  +full = Nat.add(size, 2048n)
  +lo = U32.from_nat(full)
  +hi = Md.Nat.hi32(full)
  +nu = U32.from_nat(n)
  +t = Md.Put.u32(nu, Md.Stub.post(Md.Elf.pad(x)))
  +s3 = Md.Stub.pre(t)
  +s2 = Md.Elf.ph1(Md.Bss.memsz(nu), s3)
  +s1 = Md.Elf.ph0(lo, hi, s2)
  +s0 = Md.Elf.ehdr(s1)
  drop.step(64n, 132n, s0, s1, t, drop.ehdr(s1),
    drop.step(56n, 76n, s1, s2, t, drop.ph0(lo, hi, s2),
      drop.step(56n, 20n, s2, s3, t, drop.ph1(Md.Bss.memsz(nu), s3), drop.pre(t))))

def drop.body(+n: Nat, +size: Nat, +x: Bs()) -> {List.drop(&2, Word(8n), Md.Module.code(n, size, x), 2048n) == x : Bs()}:
  +nu = U32.from_nat(n)
  +p = Md.Elf.pad(x)
  +q = Md.Stub.post(p)
  +t = Md.Put.u32(nu, q)
  drop.step(196n, 1852n, Md.Module.code(n, size, x), t, x, drop.head(n, size, x),
    drop.step(4n, 1848n, t, q, x, drop.u32(nu, q),
      drop.step(1099n, 749n, q, p, x, drop.post(p), drop.times(749n, 0, x))))

# Modules of slots
# ----------------

def count.le(ss: List<&2, Nu.Slot>) -> {Nat.is_le(Nu.Slots.count(ss), List.length(&2, Nu.Slot, ss)) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      count.le(rest)
    case Con{Nu.Slot.empty{}, +rest}:
      Kt.le.succ(Nu.Slots.count(rest), List.length(&2, Nu.Slot, rest), count.le(rest))

# the names of the functions ss in the program l, as the linker writes them
def Text(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> Bs():
  By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))

# what the law on sizes says of the slots ss
def Small(-ss: List<&2, Nu.Slot>, -l: Lk.Linked) -> Data:
  K.P2({Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool},
    K.P2({Nw.fits(32n, Nat.div(Nat.add(2048n, Nu.Slots.size(ss)), 128n)) == True{} : Bool},
      K.P2({Nw.fits(32n, Nat.add(11n, F.len(Text(ss, l)))) == True{} : Bool},
        {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool})))

# the names, read back
def text.read(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, +n: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, +g: {Nw.fits(32n, F.len(Text(ss, l))) == True{} : Bool}) ->
  {Sp.Names.section(Md.Names.section(Text(ss, l))) == Some{Rd.Named.of(ss, l)} : Maybe<&2, List<&2, Sp.Named>>}:
  +ns = Rd.Named.of(ss, l)
  +g2 = {(%Rd.named.content(ss, l) : {Nw.fits(32n, F.len(_)) == True{} : Bool}; g) : {Nw.fits(32n, F.len(Rd.Names.content(ns))) == True{} : Bool}}
  %Equal.sym(Bs(), Text(ss, l), Rd.Names.content(ns), Rd.named.content(ss, l)) : {Sp.Names.section(Md.Names.section(_)) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}
  Rd.names.section(ns, Nw.fits.le(32n, Rd.Len(ns), List.length(&2, Nu.Slot, ss), (%Rd.named.count(ss, l) : {Nat.is_le(_, List.length(&2, Nu.Slot, ss)) == True{} : Bool}; count.le(ss)), n),
    Nw.fits.le(32n, F.len(Rd.Nameds.bytes(ns)), F.len(Rd.Names.content(ns)), Rd.uleb.le(U32.from_nat(Rd.Len(ns)), Rd.Nameds.bytes(ns)), g2), g2)

def module.is(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) ->
  {Nu.Slots.module(ss, rt, ps, l) == Md.Module.code(List.length(&2, Nu.Slot, ss), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(Text(ss, l)))) : Bs()}:
  {==}

# FACT: the module of the slots ss, read back, is the functions of ss, when its names lead to
# their homes (walk_short.bend)
def slots.read(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: Cd.All.sized(ss), +s: Small(ss, l), r: Zp.Right(ss, Sp.Names.full(Rd.Named.of(ss, l), Rd.Named.of(ss, l)), 0)) ->
  {Sp.Module.functions(Nu.Slots.module(ss, rt, ps, l)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+hn, (+hc, (+hs, +ht))) = s
  +n = List.length(&2, Nu.Slot, ss)
  +sz = Nu.Slots.size(ss)
  +tx = Text(ss, l)
  +ns = Rd.Named.of(ss, l)
  +nt = Md.Names.section(tx)
  +body = Nu.Slots.code(ss, rt, ps, l, nt)
  +md = Md.Module.code(n, sz, body)
  +n32 = {Nw.fits.more(27n, 5n, n, hn) : {Nw.fits(32n, n) == True{} : Bool}}
  +s64 = {Nw.fits.part(2048n, 64n, sz, Cd.fits.div128(Nat.add(2048n, sz), hc)) : {Nw.fits(64n, sz) == True{} : Bool}}
  +fn = {Nw.fits.part(11n, 32n, F.len(tx), hs) : {Nw.fits(32n, F.len(tx)) == True{} : Bool}}
  +after = Md.Stub.post(Md.Elf.pad(body))
  %Equal.sym(Bs(), Nu.Slots.module(ss, rt, ps, l), md, module.is(ss, rt, ps, l)) : {Sp.Module.functions(_) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Bs(), List.drop(&2, Word(8n), md, 196n), Md.Put.u32(U32.from_nat(n), after), drop.head(n, sz, body)) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<U32>, List<&2, Sp.Function>, Sp.Read.u32(_), x => Sp.Module.functions.go(x, List.drop(&2, Word(8n), md, 2048n))) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Bs(), List.drop(&2, Word(8n), md, 2048n), body, drop.body(n, sz, body)) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<U32>, List<&2, Sp.Function>, Sp.Read.u32(Md.Put.u32(U32.from_nat(n), after)), x => Sp.Module.functions.go(x, _)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Sp.Read.u32(Md.Put.u32(U32.from_nat(n), after)), Some{Dc.Wasm.Decoded{U32.from_nat(n), after}}, Cd.read.u32(U32.from_nat(n), after)) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<U32>, List<&2, Sp.Function>, _, x => Sp.Module.functions.go(x, body)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, Rd.u32.nat(n, n32)) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, Bs()>>, List<&2, Sp.Function>, Sp.Read.bodies(_, body), x => Sp.Module.functions.of(x)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>, Sp.Read.bodies(n, body), Some{Dc.Wasm.Decoded{Cd.Codes(ss, rt, ps, l), nt}}, Cd.read.bodies(ss, rt, ps, l, nt, h, s64)) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, Bs()>>, List<&2, Sp.Function>, _, x => Sp.Module.functions.of(x)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section(nt), Some{ns}, text.read(ss, l, n32, fn)) :
    {Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, _, +ms => Sp.Functions.zip(Cd.Codes(ss, rt, ps, l), Sp.Names.full(ms, ms), 0)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  Zp.zip.ok(ss, Sp.Names.full(ns, ns), rt, ps, l, 0n, n32, r)
