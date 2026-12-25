# Link: X86 simulation state, memory invariants, and stepping helpers
# ===================================================================
#
# Defines the correspondence between EmitVM (Wasm) state and x86-64 ELF64
# execution state, plus reusable fetch/decode/step, register-file, aligned
# 64-bit slot, and linear-memory correspondence lemmas for Stage 2B.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/exec.bend as XE
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/step.bend as Xs
import ../../shared/x86/elf.bend as El
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./laid_bytes.bend as Lb

def Bs() -> Data:
  List<&2, Word(8n)>

# Address-space layout constants
# ------------------------------
# All 6 regions have pairwise-disjoint high 32-bit words (hi32):
#   Code     : hi32 < 256        [0x0000_0040_0000, < 0x0100_0000_0000)
#   Data/BSS : hi32 == 256       [0x0100_0000_0000,   0x0100_8010_0000)
#   Heap mem : hi32 == 512       [0x0200_0000_0000,   0x0201_0000_0000]
#   Flat mem : hi32 == 514       [0x0202_0000_0000,   0x0203_0000_0000]
#   Batchbuf : hi32 == 516       [0x0204_0000_0000,   0x0205_0000_0000]
#   Stack    : 0x7000 <= hi32 < 0x8000

def Code.va() -> Word(64n):
  El.Code.va()

def Entry.va() -> Word(64n):
  El.Entry()

def Slots.va() -> Word(64n):
  H.W64(0, 4196352)

def Grow.va() -> Word(64n):
  H.W64(0, 4195389)

def FlatGrow.va() -> Word(64n):
  H.W64(0, 4195498)

def Data.va() -> Word(64n):
  El.Data.va()

def FnTab.va() -> Word(64n):
  H.W64(256, 1048576)

def Heap.va() -> Word(64n):
  H.W64(512, 0)

def Flat.va() -> Word(64n):
  H.W64(514, 0)

def Batch.va() -> Word(64n):
  H.W64(516, 0)

# hi32 disjointness and byte-trie preservation
# --------------------------------------------

def Hi(a: Word(64n)) -> U32:
  U32{XW.U64.hi32(a)}

def Lo(a: Word(64n)) -> U32:
  U32{XW.U64.lo32(a)}

def u64.ne.of_eq_false(+a: Word(64n), +b: Word(64n), h: {XW.U64.eq(a, b) == False{} : Bool}) -> {a != b : Word(64n)}:
  e =>
    +et = {(%e : {XW.U64.eq(a, _) == True{} : Bool};
      %Equal.sym(Cmp, Word.cmp(64n, a, a), EQ{}, W.cmp.same(64n, a)) : {Cmp.is_eq(_) == True{} : Bool}; {==}) :
      {XW.U64.eq(a, b) == True{} : Bool}}
    K.ft(Empty, Equal.trans(Bool, True{}, XW.U64.eq(a, b), False{}, Equal.sym(Bool, XW.U64.eq(a, b), True{}, et), h))

def u64.ne.of_hi(+a: Word(64n), +b: Word(64n), h: {U32.is_eq(Hi(a), Hi(b)) == False{} : Bool}) -> {a != b : Word(64n)}:
  e =>
    +eh = Equal.cong(Word(64n), U32, z => Hi(z), a, b, e)
    +et = {(%eh : {U32.is_eq(Hi(a), _) == True{} : Bool}; Q.eq.same(Hi(a))) : {U32.is_eq(Hi(a), Hi(b)) == True{} : Bool}}
    K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(Hi(a), Hi(b)), False{}, Equal.sym(Bool, U32.is_eq(Hi(a), Hi(b)), True{}, et), h))

def bytes.get.set.hi_ne(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +b: Word(8n), h: {U32.is_eq(Hi(a), Hi(c)) == False{} : Bool}) ->
  {XM.Bytes.get(XM.Bytes.set(m, a, b), c) == XM.Bytes.get(m, c) : Word(8n)}:
  Xm.bytes.get.set.ne(m, a, c, b, u64.ne.of_hi(a, c, h))

# All bytes in [a, a + n) have hi32 distinct from hi32(c)
def HiDisj(n: Nat, +a: Word(64n), +c: Word(64n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({U32.is_eq(Hi(a), Hi(c)) == False{} : Bool}, HiDisj(p, Word.add(64n, a, XW.U64.one()), c))

def write_list.hi_ne(bs: Bs(), +m: XM.Bytes, +a: Word(64n), +c: Word(64n), h: HiDisj(List.length(&2, Word(8n), bs), a, c)) ->
  {XM.Bytes.get(XM.Bytes.write_list(bs, m, a), c) == XM.Bytes.get(m, c) : Word(8n)}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (h1, h2) = h
      Equal.trans(Word(8n),
        XM.Bytes.get(XM.Bytes.write_list(rest, XM.Bytes.set(m, a, b), Word.add(64n, a, XW.U64.one())), c),
        XM.Bytes.get(XM.Bytes.set(m, a, b), c),
        XM.Bytes.get(m, c),
        write_list.hi_ne(rest, XM.Bytes.set(m, a, b), Word.add(64n, a, XW.U64.one()), c, h2),
        bytes.get.set.hi_ne(m, a, c, b, h1))

# Instruction stepping via decode.bend's ExecAt / BytesAt
# -------------------------------------------------------

def Mem.vmas(m: XM.Mem) -> List<&2, XM.Vma>:
  match m:
    case XM.Mem{vs, _, _}:
      vs

def Mem.bytes(m: XM.Mem) -> XM.Bytes:
  match m:
    case XM.Mem{_, bs, _}:
      bs

def Mem.next(m: XM.Mem) -> Word(64n):
  match m:
    case XM.Mem{_, _, nxt}:
      nxt

def adc.comm(k: Nat, a: Word(k), b: Word(k), c: Bool) -> {Word.adc(k, a, b, False{}, c) == Word.adc(k, b, a, False{}, c) : Word(k)}:
  match k a b c:
    case 0n WNil{} WNil{} _: {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, False{}), Word.adc(p, u, t, False{}, False{}), adc.comm(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, t, u, False{}, False{}), Word.adc(p, u, t, False{}, False{}), adc.comm(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, u, False{}, False{}), Word.adc(p, u, t, False{}, False{}), adc.comm(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.adc(p, u, t, False{}, True{}), adc.comm(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, u, False{}, False{}), Word.adc(p, u, t, False{}, False{}), adc.comm(p, t, u, False{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.adc(p, u, t, False{}, True{}), adc.comm(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.adc(p, u, t, False{}, True{}), adc.comm(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, t, u, False{}, True{}), Word.adc(p, u, t, False{}, True{}), adc.comm(p, t, u, True{}))

def add.inc.r(+k: Nat, +a: Word(k), +b: Word(k)) -> {Word.add(k, a, Word.inc(k, b)) == Word.inc(k, Word.add(k, a, b)) : Word(k)}:
  Equal.trans(Word(k), Word.add(k, a, Word.inc(k, b)), Word.add(k, Word.inc(k, b), a), Word.inc(k, Word.add(k, a, b)),
    adc.comm(k, a, Word.inc(k, b), False{}),
    Equal.trans(Word(k), Word.add(k, Word.inc(k, b), a), Word.inc(k, Word.add(k, b, a)), Word.inc(k, Word.add(k, a, b)),
      N.inc.add(k, b, a), Equal.cong(Word(k), Word(k), z => Word.inc(k, z), Word.add(k, b, a), Word.add(k, a, b), adc.comm(k, b, a, False{}))))

def add.one.is_inc(+a: Word(64n)) -> {Word.add(64n, a, XW.U64.one()) == Word.inc(64n, a) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, a, Word.inc(64n, Word.zero(64n))), Word.inc(64n, Word.add(64n, a, Word.zero(64n))), Word.inc(64n, a),
    add.inc.r(64n, a, Word.zero(64n)),
    Equal.cong(Word(64n), Word(64n), z => Word.inc(64n, z), Word.add(64n, a, Word.zero(64n)), a, X.adc.zero(64n, a)))

def add.nat.eq(n: Nat, +a: Word(64n)) -> {Xm.add.nat(n, a) == Word.add(64n, a, XW.U64.from_nat(n)) : Word(64n)}:
  match n:
    case 0n:
      Equal.sym(Word(64n), Word.add(64n, a, Word.zero(64n)), a, X.adc.zero(64n, a))
    case 1n++p:
      +a1 = Word.add(64n, a, XW.U64.one())
      Equal.trans(Word(64n), Xm.add.nat(p, a1), Word.add(64n, a1, XW.U64.from_nat(p)), Word.add(64n, a, Word.inc(64n, XW.U64.from_nat(p))),
        add.nat.eq(p, a1),
        Equal.trans(Word(64n), Word.add(64n, a1, XW.U64.from_nat(p)), Word.add(64n, Word.inc(64n, a), XW.U64.from_nat(p)), Word.add(64n, a, Word.inc(64n, XW.U64.from_nat(p))),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, XW.U64.from_nat(p)), a1, Word.inc(64n, a), add.one.is_inc(a)),
          Equal.trans(Word(64n), Word.add(64n, Word.inc(64n, a), XW.U64.from_nat(p)), Word.inc(64n, Word.add(64n, a, XW.U64.from_nat(p))), Word.add(64n, a, Word.inc(64n, XW.U64.from_nat(p))),
            N.inc.add(64n, a, XW.U64.from_nat(p)),
            Equal.sym(Word(64n), Word.add(64n, a, Word.inc(64n, XW.U64.from_nat(p))), Word.inc(64n, Word.add(64n, a, XW.U64.from_nat(p))), add.inc.r(64n, a, XW.U64.from_nat(p))))))

def sub.self(+k: Nat, +a: Word(k)) -> {Word.sub(k, a, a) == Word.zero(k) : Word(k)}:
  %N.zero.add(k, a) : {Word.sub(k, _, a) == Word.zero(k) : Word(k)}
  N.add.sub(k, Word.zero(k), a, False{})

# One-shot fetch + decode + step theorem for any non-empty encoded instruction
def exec.at(+rs: XE.Regs, +vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +nxt: Word(64n),
  +depth: Nat, +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +stdin: Bs(), +stdout: Bs(), +mode: XE.Mode,
  +b0: Word(8n), +rest: Bs(), +r: Nat, +len: Nat, +ins: XS.Instr,
  e15: {Nat.add(1n+List.length(&2, Word(8n), rest), r) == 15n : Nat},
  hex: Dc.ExecAt(1n+List.length(&2, Word(8n), rest), vs, XE.Regs.rip(rs)),
  hbs: Dc.BytesAt(Con{b0, rest}, bytes, XE.Regs.rip(rs)),
  hdec: @+tail: Bs() -> {XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}) == Some{XD.Decoded{len, ins}} : Maybe<&2, XD.Decoded>}) ->
  {XE.Exec.step(XE.State{rs, XM.Mem{vs, bytes, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode}) ==
   XE.Exec.instr(ins, XE.State{rs, XM.Mem{vs, bytes, nxt}, depth, pages, grows, calls, bits, stdin, stdout, mode},
     XE.Regs.set_rip(rs, Word.add(64n, XE.Regs.rip(rs), XW.U64.from_nat(len))), XM.Mem{vs, bytes, nxt}, bits) : XE.Step}:
  +mem = {XM.Mem{vs, bytes, nxt} : XM.Mem}
  +s0 = {XE.State{rs, mem, depth, pages, grows, calls, bits, stdin, stdout, mode} : XE.State}
  +rip = XE.Regs.rip(rs)
  +tail = XM.Mem.fetch.go(r, vs, bytes, Xm.add.nat(1n+List.length(&2, Word(8n), rest), rip))
  +ef = Dc.fetch.prefix(Con{b0, rest}, r, vs, bytes, nxt, rip, e15, hex, hbs)
  %Equal.sym(Bs(), XM.Mem.fetch(mem, rip), Con{b0, List.append(&2, Word(8n), rest, tail)}, ef) :
    {XE.Exec.fetched(_, s0, rs, mem, bits) == XE.Exec.instr(ins, s0, XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len))), mem, bits) : XE.Step}
  %Equal.sym(Maybe<&2, XD.Decoded>, XD.Decode.bytes(Con{b0, List.append(&2, Word(8n), rest, tail)}), Some{XD.Decoded{len, ins}}, hdec(tail)) :
    {XE.Exec.decoded(_, s0, rs, mem, bits) == XE.Exec.instr(ins, s0, XE.Regs.set_rip(rs, Word.add(64n, rip, XW.U64.from_nat(len))), mem, bits) : XE.Step}
  {==}

# BytesAt preservation under writes outside hi32 < 256
def CodeAddrs(n: Nat, +rip: Word(64n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({U32.is_lt(Hi(rip), 256) == True{} : Bool}, CodeAddrs(p, Word.add(64n, rip, XW.U64.one())))

def lt256.ne_ge256(+x: U32, +y: U32, hx: {U32.is_lt(x, 256) == True{} : Bool}, hy: {U32.is_le(256, y) == True{} : Bool}) ->
  {U32.is_eq(y, x) == False{} : Bool}:
  Q.eq.sym(x, y, False{}, Q.lt.ne(x, y, Q.lt.le.trans(x, 256, y, hx, hy)))

def bytes_at.set_ge256(bs: Bs(), +m: XM.Bytes, +rip: Word(64n), +a: Word(64n), +b: Word(8n),
  +ha: {U32.is_le(256, Hi(a)) == True{} : Bool},
  hc: CodeAddrs(List.length(&2, Word(8n), bs), rip),
  hb: Dc.BytesAt(bs, m, rip)) -> Dc.BytesAt(bs, XM.Bytes.set(m, a, b), rip):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b0, +rest}:
      (hc1, hc2) = hc
      (hb1, hb2) = hb
      (Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(m, a, b), rip), XM.Bytes.get(m, rip), b0,
        bytes.get.set.hi_ne(m, a, rip, b, lt256.ne_ge256(Hi(rip), Hi(a), hc1, ha)), hb1),
       bytes_at.set_ge256(rest, m, Word.add(64n, rip, XW.U64.one()), a, b, ha, hc2, hb2))

def Ge256(n: Nat, +a: Word(64n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({U32.is_le(256, Hi(a)) == True{} : Bool}, Ge256(p, Word.add(64n, a, XW.U64.one())))

def bytes_at.write_list_ge256(ws: Bs(), +bs: Bs(), +m: XM.Bytes, +rip: Word(64n), +a: Word(64n),
  hw: Ge256(List.length(&2, Word(8n), ws), a),
  +hc: CodeAddrs(List.length(&2, Word(8n), bs), rip),
  hb: Dc.BytesAt(bs, m, rip)) -> Dc.BytesAt(bs, XM.Bytes.write_list(ws, m, a), rip):
  match ws:
    case Nil{}:
      hb
    case Con{+w, +rest}:
      (hw1, hw2) = hw
      bytes_at.write_list_ge256(rest, bs, XM.Bytes.set(m, a, w), rip, Word.add(64n, a, XW.U64.one()), hw2, hc,
        bytes_at.set_ge256(bs, m, rip, a, w, hw1, hc, hb))

# Register file lemmas
# --------------------

def regs.get.set_rip(rs: XE.Regs, +i: U32, +rip: Word(64n)) -> {XE.Regs.get(XE.Regs.set_rip(rs, rip), i) == XE.Regs.get(rs, i) : Word(64n)}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def regs.get.set_flags(rs: XE.Regs, +i: U32, +fl: XW.Flags) -> {XE.Regs.get(XE.Regs.set_flags(rs, fl), i) == XE.Regs.get(rs, i) : Word(64n)}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def regs.rip.set_flags(rs: XE.Regs, +fl: XW.Flags) -> {XE.Regs.rip(XE.Regs.set_flags(rs, fl)) == XE.Regs.rip(rs) : Word(64n)}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def regs.flags.set_rip(rs: XE.Regs, +rip: Word(64n)) -> {XE.Regs.flags(XE.Regs.set_rip(rs, rip)) == XE.Regs.flags(rs) : XW.Flags}:
  match rs:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def regs.rip.set.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v: Word(64n)) ->
  {XE.Regs.rip(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v)) == XE.Regs.rip(rs) : Word(64n)}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.rip.set(+rs: XE.Regs, +i: U32, +v: Word(64n), hi: {U32.is_lt(i, 16) == True{} : Bool}) ->
  {XE.Regs.rip(XE.Regs.set(rs, i, v)) == XE.Regs.rip(rs) : Word(64n)}:
  Dc.reg.elim(r => {XE.Regs.rip(XE.Regs.set(rs, r, v)) == XE.Regs.rip(rs) : Word(64n)}, i, hi,
    b0 => b1 => b2 => b3 => regs.rip.set.go(rs, b0, b1, b2, b3, v))

def regs.flags.set.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v: Word(64n)) ->
  {XE.Regs.flags(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v)) == XE.Regs.flags(rs) : XW.Flags}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.flags.set(+rs: XE.Regs, +i: U32, +v: Word(64n), hi: {U32.is_lt(i, 16) == True{} : Bool}) ->
  {XE.Regs.flags(XE.Regs.set(rs, i, v)) == XE.Regs.flags(rs) : XW.Flags}:
  Dc.reg.elim(r => {XE.Regs.flags(XE.Regs.set(rs, r, v)) == XE.Regs.flags(rs) : XW.Flags}, i, hi,
    b0 => b1 => b2 => b3 => regs.flags.set.go(rs, b0, b1, b2, b3, v))

def regs.get.set.eq.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v: Word(64n)) ->
  {XE.Regs.get(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v), Dc.Reg4(b0, b1, b2, b3)) == v : Word(64n)}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} True{}: {==}

def regs.get.set.eq(+rs: XE.Regs, +i: U32, +v: Word(64n), hi: {U32.is_lt(i, 16) == True{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(rs, i, v), i) == v : Word(64n)}:
  Dc.reg.elim(r => {XE.Regs.get(XE.Regs.set(rs, r, v), r) == v : Word(64n)}, i, hi,
    b0 => b1 => b2 => b3 => regs.get.set.eq.go(rs, b0, b1, b2, b3, v))

def regs.get.set.ne15(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +v: Word(64n),
  hne: {U32.is_eq(15, Dc.Reg4(b0, b1, b2, b3)) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(rs, 15, v), Dc.Reg4(b0, b1, b2, b3)) == XE.Regs.get(rs, Dc.Reg4(b0, b1, b2, b3)) : Word(64n)}:
  match rs b0 b1 b2 b3:
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} True{} False{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} True{} False{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{} False{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{} True{} True{} True{}: {==}
    case XE.Regs{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, +r15, _, _} True{} True{} True{} True{}:
      K.ft({v == r15 : Word(64n)}, hne)

def regs.get.set.ne.go(rs: XE.Regs, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +j: U32, +v: Word(64n),
  hj: {U32.is_lt(j, 16) == True{} : Bool},
  hne: {U32.is_eq(Dc.Reg4(b0, b1, b2, b3), j) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(rs, Dc.Reg4(b0, b1, b2, b3), v), j) == XE.Regs.get(rs, j) : Word(64n)}:
  match rs b0 b1 b2 b3:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 0), False{}, Q.eq.sym(0, j, False{}, hne)) :
        {XE.If.u64(_, v, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(_, r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} False{} False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 1), False{}, Q.eq.sym(1, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(_, v, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(_, r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 2), False{}, Q.eq.sym(2, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(_, v, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(_, r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} True{} False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 3), False{}, Q.eq.sym(3, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(_, v, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(_, r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} False{} True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 4), False{}, Q.eq.sym(4, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(_, v, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(_, r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} False{} True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 5), False{}, Q.eq.sym(5, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(_, v, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(_, r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} True{} True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 6), False{}, Q.eq.sym(6, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(_, v, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(_, r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} True{} True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, 7), False{}, Q.eq.sym(7, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(_, v, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(_, r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 8), False{}, Q.eq.sym(8, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(_, v, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(_, r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} False{} False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 9), False{}, Q.eq.sym(9, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(_, v, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(_, r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 10), False{}, Q.eq.sym(10, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(_, v, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(_, r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} True{} False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 11), False{}, Q.eq.sym(11, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(_, v, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(_, r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} False{} True{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 12), False{}, Q.eq.sym(12, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(_, v, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(_, r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} False{} True{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 13), False{}, Q.eq.sym(13, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(_, v, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(_, r13, u13 => XE.If.u64(U32.is_eq(j, 14), r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} False{} True{} True{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, 14), False{}, Q.eq.sym(14, j, False{}, hne)) :
        {XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(_, v, u14 => r15))))))))))))))) ==
         XE.If.u64(U32.is_eq(j, 0), r0, u => XE.If.u64(U32.is_eq(j, 1), r1, u1 => XE.If.u64(U32.is_eq(j, 2), r2, u2 => XE.If.u64(U32.is_eq(j, 3), r3, u3 => XE.If.u64(U32.is_eq(j, 4), r4, u4 => XE.If.u64(U32.is_eq(j, 5), r5, u5 => XE.If.u64(U32.is_eq(j, 6), r6, u6 => XE.If.u64(U32.is_eq(j, 7), r7, u7 => XE.If.u64(U32.is_eq(j, 8), r8, u8 => XE.If.u64(U32.is_eq(j, 9), r9, u9 => XE.If.u64(U32.is_eq(j, 10), r10, u10 => XE.If.u64(U32.is_eq(j, 11), r11, u11 => XE.If.u64(U32.is_eq(j, 12), r12, u12 => XE.If.u64(U32.is_eq(j, 13), r13, u13 => XE.If.u64(_, r14, u14 => r15))))))))))))))) : Word(64n)}
      {==}
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +rip, +fl} True{} True{} True{} True{}:
      +rs0 = {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rip, fl} : XE.Regs}
      Dc.reg.elim(r => {U32.is_eq(15, r) == False{} : Bool} -> {XE.Regs.get(XE.Regs.set(rs0, 15, v), r) == XE.Regs.get(rs0, r) : Word(64n)}, j, hj,
        c0 => c1 => c2 => c3 => h => regs.get.set.ne15(rs0, c0, c1, c2, c3, v, h), hne)

def regs.get.set.ne(+rs: XE.Regs, +i: U32, +j: U32, +v: Word(64n),
  hi: {U32.is_lt(i, 16) == True{} : Bool}, hj: {U32.is_lt(j, 16) == True{} : Bool},
  hne: {U32.is_eq(i, j) == False{} : Bool}) ->
  {XE.Regs.get(XE.Regs.set(rs, i, v), j) == XE.Regs.get(rs, j) : Word(64n)}:
  Dc.reg.elim(r => {U32.is_eq(r, j) == False{} : Bool} -> {XE.Regs.get(XE.Regs.set(rs, r, v), j) == XE.Regs.get(rs, j) : Word(64n)}, i, hi,
    b0 => b1 => b2 => b3 => h => regs.get.set.ne.go(rs, b0, b1, b2, b3, j, v, hj, h), hne)

# Slot.reg properties (0..7 -> 0, 1, 2, 6, 7, 8, 9, 10)
# ----------------------------------------------------

def slot8.elim.go(P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  h: {U32.is_lt(Dc.Reg4(b0, b1, b2, b3), 8) == True{} : Bool},
  f: @c0:Bool -> @c1:Bool -> @c2:Bool -> P(Dc.Reg4(c0, c1, c2, False{}))) -> P(Dc.Reg4(b0, b1, b2, b3)):
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: f(False{}, False{}, False{})
    case True{} False{} False{} False{}: f(True{}, False{}, False{})
    case False{} True{} False{} False{}: f(False{}, True{}, False{})
    case True{} True{} False{} False{}: f(True{}, True{}, False{})
    case False{} False{} True{} False{}: f(False{}, False{}, True{})
    case True{} False{} True{} False{}: f(True{}, False{}, True{})
    case False{} True{} True{} False{}: f(False{}, True{}, True{})
    case True{} True{} True{} False{}: f(True{}, True{}, True{})
    case False{} False{} False{} True{}: K.ff(P(8), h)
    case True{} False{} False{} True{}: K.ff(P(9), h)
    case False{} True{} False{} True{}: K.ff(P(10), h)
    case True{} True{} False{} True{}: K.ff(P(11), h)
    case False{} False{} True{} True{}: K.ff(P(12), h)
    case True{} False{} True{} True{}: K.ff(P(13), h)
    case False{} True{} True{} True{}: K.ff(P(14), h)
    case True{} True{} True{} True{}: K.ff(P(15), h)

def slot8.elim(P: U32 -> Type, +d: U32, +hd: {U32.is_lt(d, 8) == True{} : Bool},
  f: @b0:Bool -> @b1:Bool -> @b2:Bool -> P(Dc.Reg4(b0, b1, b2, False{}))) -> P(d):
  Dc.reg.elim(r => {U32.is_lt(r, 8) == True{} : Bool} -> P(r), d, Q.lt.trans(d, 8, 16, hd, {==}),
    b0 => b1 => b2 => b3 => h => slot8.elim.go(P, b0, b1, b2, b3, h, f), hd)

def slot_reg.lt16.go(b0: Bool, b1: Bool, b2: Bool) -> {U32.is_lt(Ob.Slot.reg(Dc.Reg4(b0, b1, b2, False{})), 16) == True{} : Bool}:
  match b0 b1 b2:
    case False{} False{} False{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} False{}: {==}
    case True{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} True{}: {==}

def slot_reg.lt16(+d: U32, hd: {U32.is_lt(d, 8) == True{} : Bool}) -> {U32.is_lt(Ob.Slot.reg(d), 16) == True{} : Bool}:
  slot8.elim(r => {U32.is_lt(Ob.Slot.reg(r), 16) == True{} : Bool}, d, hd, b0 => b1 => b2 => slot_reg.lt16.go(b0, b1, b2))

# Whether r is a scratch or pinned register (3=rbx, 4=rsp, 5=rbp, 11=r11, 12=r12, 13=r13, 14=r14, 15=r15)
def IsReserved(+r: U32) -> Bool:
  U32.is_eq(r, 3) || U32.is_eq(r, 4) || U32.is_eq(r, 5) || U32.is_eq(r, 11) || U32.is_eq(r, 12) || U32.is_eq(r, 13) || U32.is_eq(r, 14) || U32.is_eq(r, 15)

def slot_reg.not_reserved.go(b0: Bool, b1: Bool, b2: Bool) -> {IsReserved(Ob.Slot.reg(Dc.Reg4(b0, b1, b2, False{}))) == False{} : Bool}:
  match b0 b1 b2:
    case False{} False{} False{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} False{}: {==}
    case True{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} True{}: {==}

def slot_reg.not_reserved(+d: U32, hd: {U32.is_lt(d, 8) == True{} : Bool}) -> {IsReserved(Ob.Slot.reg(d)) == False{} : Bool}:
  slot8.elim(r => {IsReserved(Ob.Slot.reg(r)) == False{} : Bool}, d, hd, b0 => b1 => b2 => slot_reg.not_reserved.go(b0, b1, b2))

def slot_reg.ne_reserved.if(eq: Bool, +d: U32, +k: U32, e: {U32.is_eq(Ob.Slot.reg(d), k) == eq : Bool},
  hd: {U32.is_lt(d, 8) == True{} : Bool}, hk: {IsReserved(k) == True{} : Bool}) -> {eq == False{} : Bool}:
  match eq:
    case False{}:
      {==}
    case True{}:
      +er = Q.eq.of(Ob.Slot.reg(d), k, e)
      +hf = {(%er : {IsReserved(_) == False{} : Bool}; slot_reg.not_reserved(d, hd)) : {IsReserved(k) == False{} : Bool}}
      Equal.trans(Bool, True{}, IsReserved(k), False{}, Equal.sym(Bool, IsReserved(k), True{}, hk), hf)

def slot_reg.ne_reserved(+d: U32, +k: U32, hd: {U32.is_lt(d, 8) == True{} : Bool}, hk: {IsReserved(k) == True{} : Bool}) ->
  {U32.is_eq(Ob.Slot.reg(d), k) == False{} : Bool}:
  slot_reg.ne_reserved.if(U32.is_eq(Ob.Slot.reg(d), k), d, k, {==}, hd, hk)

# Left inverse of Ob.Slot.reg on 0..7 for fast 8-case injectivity
def Reg.slot(+r: U32) -> U32:
  Bool.pick(U32, U32.is_lt(r, 3), r, U32.sub(r, 3))

def reg_slot.inv.go(b0: Bool, b1: Bool, b2: Bool) -> {Reg.slot(Ob.Slot.reg(Dc.Reg4(b0, b1, b2, False{}))) == Dc.Reg4(b0, b1, b2, False{}) : U32}:
  match b0 b1 b2:
    case False{} False{} False{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} False{}: {==}
    case True{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} True{}: {==}

def reg_slot.inv(+d: U32, hd: {U32.is_lt(d, 8) == True{} : Bool}) -> {Reg.slot(Ob.Slot.reg(d)) == d : U32}:
  slot8.elim(r => {Reg.slot(Ob.Slot.reg(r)) == r : U32}, d, hd, b0 => b1 => b2 => reg_slot.inv.go(b0, b1, b2))

def slot_reg.inj.if(eq: Bool, +a: U32, +b: U32, e: {U32.is_eq(Ob.Slot.reg(a), Ob.Slot.reg(b)) == eq : Bool},
  ha: {U32.is_lt(a, 8) == True{} : Bool}, hb: {U32.is_lt(b, 8) == True{} : Bool},
  hne: {U32.is_eq(a, b) == False{} : Bool}) -> {eq == False{} : Bool}:
  match eq:
    case False{}:
      {==}
    case True{}:
      +eab = Equal.trans(U32, a, Reg.slot(Ob.Slot.reg(a)), b,
        Equal.sym(U32, Reg.slot(Ob.Slot.reg(a)), a, reg_slot.inv(a, ha)),
        Equal.trans(U32, Reg.slot(Ob.Slot.reg(a)), Reg.slot(Ob.Slot.reg(b)), b,
          Equal.cong(U32, U32, z => Reg.slot(z), Ob.Slot.reg(a), Ob.Slot.reg(b), Q.eq.of(Ob.Slot.reg(a), Ob.Slot.reg(b), e)),
          reg_slot.inv(b, hb)))
      +et = {(%eab : {U32.is_eq(a, _) == True{} : Bool}; Q.eq.same(a)) : {U32.is_eq(a, b) == True{} : Bool}}
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{}, Equal.sym(Bool, U32.is_eq(a, b), True{}, et), hne)

def slot_reg.inj(+a: U32, +b: U32, ha: {U32.is_lt(a, 8) == True{} : Bool}, hb: {U32.is_lt(b, 8) == True{} : Bool},
  hne: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(Ob.Slot.reg(a), Ob.Slot.reg(b)) == False{} : Bool}:
  slot_reg.inj.if(U32.is_eq(Ob.Slot.reg(a), Ob.Slot.reg(b)), a, b, {==}, ha, hb, hne)

# 64-bit little-endian byte-trie read/write lemmas
# ------------------------------------------------

def Bytes.load64(+m: XM.Bytes, +a: Word(64n)) -> Word(64n):
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a, XW.U64.from_nat(2n))
  +a3 = Word.add(64n, a, XW.U64.from_nat(3n))
  +a4 = Word.add(64n, a, XW.U64.from_nat(4n))
  +a5 = Word.add(64n, a, XW.U64.from_nat(5n))
  +a6 = Word.add(64n, a, XW.U64.from_nat(6n))
  +a7 = Word.add(64n, a, XW.U64.from_nat(7n))
  XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, a3),
    XM.Bytes.get(m, a4), XM.Bytes.get(m, a5), XM.Bytes.get(m, a6), XM.Bytes.get(m, a7))

def Bytes.store64(m: XM.Bytes, a: Word(64n), w: Word(64n)) -> XM.Bytes:
  XM.Bytes.write_list(XW.U64.to_bytes8(w), m, a)

# Pairwise distinctness of a, a+1, ..., a+7 (holds for EVERY Word(64n)!)
def inc.ne.add(+a: Word(64n), +k: Word(64n), hk: {k != Word.zero(64n) : Word(64n)}) -> {a != Word.add(64n, a, k) : Word(64n)}:
  e =>
    +e0 = Equal.trans(Word(64n), Word.sub(64n, Word.add(64n, a, k), a), Word.sub(64n, a, a), Word.zero(64n),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, a), Word.add(64n, a, k), a, Equal.sym(Word(64n), a, Word.add(64n, a, k), e)),
      sub.self(64n, a))
    +ek = Equal.trans(Word(64n), k, Word.sub(64n, Word.add(64n, k, a), a), Word.zero(64n),
      Equal.sym(Word(64n), Word.sub(64n, Word.add(64n, k, a), a), k, N.add.sub(64n, k, a, False{})),
      (%adc.comm(64n, a, k, False{}) : {Word.sub(64n, _, a) == Word.zero(64n) : Word(64n)}; e0))
    hk(ek)

def add.k.ne(+a: Word(64n), +k: Nat, hk: {XW.U64.from_nat(k) != Word.zero(64n) : Word(64n)}) -> {a != Xm.add.nat(k, a) : Word(64n)}:
  %Equal.sym(Word(64n), Xm.add.nat(k, a), Word.add(64n, a, XW.U64.from_nat(k)), add.nat.eq(k, a)) : {a != _ : Word(64n)}
  inc.ne.add(a, XW.U64.from_nat(k), hk)

def w.lsb(-n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def nonzero.bit(b: Bool, +n: Nat, +t: Word(n), hb: {b == True{} : Bool}) -> {WCon{b, t} != Word.zero(1n+n) : Word(1n+n)}:
  e =>
    +eb = Equal.cong(Word(1n+n), Bool, w => w.lsb(n, w), WCon{b, t}, Word.zero(1n+n), e)
    K.ft(Empty, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, hb), eb))

def nonzero.step(+n: Nat, +b: Bool, +t: Word(n), h: {t != Word.zero(n) : Word(n)}) -> {WCon{b, t} != Word.zero(1n+n) : Word(1n+n)}:
  e => h(Equal.cong(Word(1n+n), Word(n), w => Sd.Word.high(1n, n, w), WCon{b, t}, Word.zero(1n+n), e))

def nz1() -> {XW.U64.from_nat(1n) != Word.zero(64n) : Word(64n)}:
  nonzero.bit(True{}, 63n, Word.zero(63n), {==})

def nz2() -> {XW.U64.from_nat(2n) != Word.zero(64n) : Word(64n)}:
  nonzero.step(63n, False{}, WCon{True{}, Word.zero(62n)}, nonzero.bit(True{}, 62n, Word.zero(62n), {==}))

def nz3() -> {XW.U64.from_nat(3n) != Word.zero(64n) : Word(64n)}:
  nonzero.bit(True{}, 63n, WCon{True{}, Word.zero(62n)}, {==})

def nz4() -> {XW.U64.from_nat(4n) != Word.zero(64n) : Word(64n)}:
  nonzero.step(63n, False{}, WCon{False{}, WCon{True{}, Word.zero(61n)}},
    nonzero.step(62n, False{}, WCon{True{}, Word.zero(61n)}, nonzero.bit(True{}, 61n, Word.zero(61n), {==})))

def nz5() -> {XW.U64.from_nat(5n) != Word.zero(64n) : Word(64n)}:
  nonzero.bit(True{}, 63n, WCon{False{}, WCon{True{}, Word.zero(61n)}}, {==})

def nz6() -> {XW.U64.from_nat(6n) != Word.zero(64n) : Word(64n)}:
  nonzero.step(63n, False{}, WCon{True{}, WCon{True{}, Word.zero(61n)}}, nonzero.bit(True{}, 62n, WCon{True{}, Word.zero(61n)}, {==}))

def nz7() -> {XW.U64.from_nat(7n) != Word.zero(64n) : Word(64n)}:
  nonzero.bit(True{}, 63n, WCon{True{}, WCon{True{}, Word.zero(61n)}}, {==})

def out.next(+k: Nat, +a: Word(64n), +c: Word(64n), h: {c != Xm.add.nat(k, a) : Word(64n)}) -> {Xm.add.nat(k, a) != c : Word(64n)}:
  e => h(Equal.sym(Word(64n), Xm.add.nat(k, a), c, e))

def distinct8(+a: Word(64n)) -> Xm.Distinct(8n, a):
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  ((out.next(1n, a, a, add.k.ne(a, 1n, nz1())), (out.next(2n, a, a, add.k.ne(a, 2n, nz2())), (out.next(3n, a, a, add.k.ne(a, 3n, nz3())),
    (out.next(4n, a, a, add.k.ne(a, 4n, nz4())), (out.next(5n, a, a, add.k.ne(a, 5n, nz5())), (out.next(6n, a, a, add.k.ne(a, 6n, nz6())),
      (out.next(7n, a, a, add.k.ne(a, 7n, nz7())), Unit{}))))))),
   ((out.next(1n, a1, a1, add.k.ne(a1, 1n, nz1())), (out.next(2n, a1, a1, add.k.ne(a1, 2n, nz2())), (out.next(3n, a1, a1, add.k.ne(a1, 3n, nz3())),
     (out.next(4n, a1, a1, add.k.ne(a1, 4n, nz4())), (out.next(5n, a1, a1, add.k.ne(a1, 5n, nz5())), (out.next(6n, a1, a1, add.k.ne(a1, 6n, nz6())), Unit{})))))),
    ((out.next(1n, a2, a2, add.k.ne(a2, 1n, nz1())), (out.next(2n, a2, a2, add.k.ne(a2, 2n, nz2())), (out.next(3n, a2, a2, add.k.ne(a2, 3n, nz3())),
      (out.next(4n, a2, a2, add.k.ne(a2, 4n, nz4())), (out.next(5n, a2, a2, add.k.ne(a2, 5n, nz5())), Unit{}))))),
     ((out.next(1n, a3, a3, add.k.ne(a3, 1n, nz1())), (out.next(2n, a3, a3, add.k.ne(a3, 2n, nz2())), (out.next(3n, a3, a3, add.k.ne(a3, 3n, nz3())),
       (out.next(4n, a3, a3, add.k.ne(a3, 4n, nz4())), Unit{})))),
      ((out.next(1n, a4, a4, add.k.ne(a4, 1n, nz1())), (out.next(2n, a4, a4, add.k.ne(a4, 2n, nz2())), (out.next(3n, a4, a4, add.k.ne(a4, 3n, nz3())), Unit{}))),
       ((out.next(1n, a5, a5, add.k.ne(a5, 1n, nz1())), (out.next(2n, a5, a5, add.k.ne(a5, 2n, nz2())), Unit{})),
        ((out.next(1n, a6, a6, add.k.ne(a6, 1n, nz1())), Unit{}),
         (Unit{}, Unit{}))))))))

def bytes.pack8(xs: Bs()) -> Word(64n):
  match xs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, Nil{}}}}}}}}}:
      XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7)
    case _:
      Word.zero(64n)

# Load64 reads back Store64 at the same address (for ANY 64-bit address and word!)
def bytes.of_list8(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  +m: XM.Bytes, +a: Word(64n),
  e: {XM.Bytes.read_list(8n, m, a) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}) ->
  {Bytes.load64(m, a) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}:
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +e2 = add.nat.eq(2n, a)
  +e3 = add.nat.eq(3n, a)
  +e4 = add.nat.eq(4n, a)
  +e5 = add.nat.eq(5n, a)
  +e6 = add.nat.eq(6n, a)
  +e7 = add.nat.eq(7n, a)
  %e2 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, _), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(3n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(7n)))) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  %e3 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, _), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(4n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(7n)))) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  %e4 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, a3), XM.Bytes.get(m, _), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(5n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(7n)))) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  %e5 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, a3), XM.Bytes.get(m, a4), XM.Bytes.get(m, _), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(6n))), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(7n)))) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  %e6 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, a3), XM.Bytes.get(m, a4), XM.Bytes.get(m, a5), XM.Bytes.get(m, _), XM.Bytes.get(m, Word.add(64n, a, XW.U64.from_nat(7n)))) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  %e7 : {XW.U64.of_bytes8(XM.Bytes.get(m, a), XM.Bytes.get(m, a1), XM.Bytes.get(m, a2), XM.Bytes.get(m, a3), XM.Bytes.get(m, a4), XM.Bytes.get(m, a5), XM.Bytes.get(m, a6), XM.Bytes.get(m, _)) == XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) : Word(64n)}
  Equal.cong(Bs(), Word(64n), xs => bytes.pack8(xs), XM.Bytes.read_list(8n, m, a), [b0, b1, b2, b3, b4, b5, b6, b7], e)

def w64.bytes8(+w: Word(64n)) ->
  Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
  Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
    K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
         {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>:
  +lo = XW.U64.lo32(w)
  +hi = XW.U64.hi32(w)
  +b0 = Sd.Word.low(8n, 24n, lo)
  +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, lo))
  +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, lo))
  +b3 = Sd.Word.high(24n, 8n, lo)
  +b4 = Sd.Word.low(8n, 24n, hi)
  +b5 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, hi))
  +b6 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, hi))
  +b7 = Sd.Word.high(24n, 8n, hi)
  +ew = {Equal.trans(Word(64n), XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7), W.cat(32n, 32n, lo, hi), w,
    (%Equal.sym(Word(32n), XW.U64.of_bytes4(b0, b1, b2, b3), lo, X.w32.eta(lo)) : {W.cat(32n, 32n, _, XW.U64.of_bytes4(b4, b5, b6, b7)) == W.cat(32n, 32n, lo, hi) : Word(64n)};
     Equal.cong(Word(32n), Word(64n), z => W.cat(32n, 32n, lo, z), XW.U64.of_bytes4(b4, b5, b6, b7), hi, X.w32.eta(hi))),
    X.cat.eta(w)) : {XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)}}
  +et = {(%ew : {XW.U64.to_bytes8(_) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()};
    X.to_bytes8.of(b0, b1, b2, b3, b4, b5, b6, b7)) : {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}}
  (b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, (ew, et)))))))))

def load64.store64.eq.go(+m: XM.Bytes, +a: Word(64n), +w: Word(64n),
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  ew: {XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
  et: {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}) ->
  {Bytes.load64(Bytes.store64(m, a, w), a) == w : Word(64n)}:
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : {Bytes.load64(XM.Bytes.write_list(_, m, a), a) == w : Word(64n)}
  Equal.trans(Word(64n), Bytes.load64(XM.Bytes.write_list(bs, m, a), a), XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7), w,
    bytes.of_list8(b0, b1, b2, b3, b4, b5, b6, b7, XM.Bytes.write_list(bs, m, a), a, Xm.read_list.write_list(bs, m, a, distinct8(a))), ew)

def load64.store64.eq.u(+m: XM.Bytes, +a: Word(64n), +w: Word(64n),
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  {Bytes.load64(Bytes.store64(m, a, w), a) == w : Word(64n)}:
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (ew, et) = r8
  load64.store64.eq.go(m, a, w, b0, b1, b2, b3, b4, b5, b6, b7, ew, et)

def load64.store64.eq(+m: XM.Bytes, +a: Word(64n), +w: Word(64n)) ->
  {Bytes.load64(Bytes.store64(m, a, w), a) == w : Word(64n)}:
  load64.store64.eq.u(m, a, w, w64.bytes8(w))

# Aligned 8-byte slot disjointness: two distinct 8-byte-aligned addresses have disjoint 8-byte ranges
def Aligned8(a: Word(64n)) -> Data:
  match a:
    case WCon{b0, WCon{b1, WCon{b2, _}}}:
      K.P2({b0 == False{} : Bool}, K.P2({b1 == False{} : Bool}, {b2 == False{} : Bool}))

def aligned8.hi61.ne(a: Word(64n), c: Word(64n), ha: Aligned8(a), hc: Aligned8(c), hne: {XW.U64.eq(a, c) == False{} : Bool}) ->
  {Sd.Word.high(3n, 61n, a) != Sd.Word.high(3n, 61n, c) : Word(61n)}:
  match a c:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+c0, WCon{+c1, WCon{+c2, +ct}}}:
      (ea0, (ea1, ea2)) = ha
      (ec0, (ec1, ec2)) = hc
      et =>
        u64.ne.of_eq_false(WCon{a0, WCon{a1, WCon{a2, at}}}, WCon{c0, WCon{c1, WCon{c2, ct}}}, hne,
          (%Equal.sym(Bool, a0, False{}, ea0) : {WCon{_, WCon{a1, WCon{a2, at}}} == WCon{c0, WCon{c1, WCon{c2, ct}}} : Word(64n)};
           %Equal.sym(Bool, a1, False{}, ea1) : {WCon{False{}, WCon{_, WCon{a2, at}}} == WCon{c0, WCon{c1, WCon{c2, ct}}} : Word(64n)};
           %Equal.sym(Bool, a2, False{}, ea2) : {WCon{False{}, WCon{False{}, WCon{_, at}}} == WCon{c0, WCon{c1, WCon{c2, ct}}} : Word(64n)};
           %Equal.sym(Bool, c0, False{}, ec0) : {WCon{False{}, WCon{False{}, WCon{False{}, at}}} == WCon{_, WCon{c1, WCon{c2, ct}}} : Word(64n)};
           %Equal.sym(Bool, c1, False{}, ec1) : {WCon{False{}, WCon{False{}, WCon{False{}, at}}} == WCon{False{}, WCon{_, WCon{c2, ct}}} : Word(64n)};
           %Equal.sym(Bool, c2, False{}, ec2) : {WCon{False{}, WCon{False{}, WCon{False{}, at}}} == WCon{False{}, WCon{False{}, WCon{_, ct}}} : Word(64n)};
           Equal.cong(Word(61n), Word(64n), z => WCon{False{}, WCon{False{}, WCon{False{}, z}}}, at, ct, et)))

def aligned8.add.hi(t: Word(61n), k0: Bool, k1: Bool, k2: Bool) ->
  {Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, t}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})) == t : Word(61n)}:
  match k0 k1 k2:
    case False{} False{} False{}: X.adc.zero(61n, t)
    case True{} False{} False{}: X.adc.zero(61n, t)
    case False{} True{} False{}: X.adc.zero(61n, t)
    case True{} True{} False{}: X.adc.zero(61n, t)
    case False{} False{} True{}: X.adc.zero(61n, t)
    case True{} False{} True{}: X.adc.zero(61n, t)
    case False{} True{} True{}: X.adc.zero(61n, t)
    case True{} True{} True{}: X.adc.zero(61n, t)

def aligned8.byte.ne.go(a: Word(64n), c: Word(64n), ha: Aligned8(a), hc: Aligned8(c),
  h61: {Sd.Word.high(3n, 61n, a) != Sd.Word.high(3n, 61n, c) : Word(61n)},
  +k0: Bool, +k1: Bool, +k2: Bool, +j0: Bool, +j1: Bool, +j2: Bool) ->
  {Word.add(64n, a, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}}) != Word.add(64n, c, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}}) : Word(64n)}:
  match a c:
    case WCon{+a0, WCon{+a1, WCon{+a2, +at}}} WCon{+c0, WCon{+c1, WCon{+c2, +ct}}}:
      (ea0, (ea1, ea2)) = ha
      (ec0, (ec1, ec2)) = hc
      +ea = {(%Equal.sym(Bool, a0, False{}, ea0) : {WCon{_, WCon{a1, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)};
        %Equal.sym(Bool, a1, False{}, ea1) : {WCon{False{}, WCon{_, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)};
        %Equal.sym(Bool, a2, False{}, ea2) : {WCon{False{}, WCon{False{}, WCon{_, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)}; {==}) :
        {WCon{a0, WCon{a1, WCon{a2, at}}} == WCon{False{}, WCon{False{}, WCon{False{}, at}}} : Word(64n)}}
      +ec = {(%Equal.sym(Bool, c0, False{}, ec0) : {WCon{_, WCon{c1, WCon{c2, ct}}} == WCon{False{}, WCon{False{}, WCon{False{}, ct}}} : Word(64n)};
        %Equal.sym(Bool, c1, False{}, ec1) : {WCon{False{}, WCon{_, WCon{c2, ct}}} == WCon{False{}, WCon{False{}, WCon{False{}, ct}}} : Word(64n)};
        %Equal.sym(Bool, c2, False{}, ec2) : {WCon{False{}, WCon{False{}, WCon{_, ct}}} == WCon{False{}, WCon{False{}, WCon{False{}, ct}}} : Word(64n)}; {==}) :
        {WCon{c0, WCon{c1, WCon{c2, ct}}} == WCon{False{}, WCon{False{}, WCon{False{}, ct}}} : Word(64n)}}
      %Equal.sym(Word(64n), WCon{a0, WCon{a1, WCon{a2, at}}}, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, ea) :
        {Word.add(64n, _, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}}) != Word.add(64n, WCon{c0, WCon{c1, WCon{c2, ct}}}, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}}) : Word(64n)}
      %Equal.sym(Word(64n), WCon{c0, WCon{c1, WCon{c2, ct}}}, WCon{False{}, WCon{False{}, WCon{False{}, ct}}}, ec) :
        {Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}}) != Word.add(64n, _, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}}) : Word(64n)}
      e =>
        +eh = Equal.cong(Word(64n), Word(61n), z => Sd.Word.high(3n, 61n, z),
          Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}}),
          Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, ct}}}, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}}), e)
        h61(Equal.trans(Word(61n), at,
          Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})),
          ct,
          Equal.sym(Word(61n), Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})), at, aligned8.add.hi(at, k0, k1, k2)),
          Equal.trans(Word(61n),
            Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, at}}}, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}})),
            Sd.Word.high(3n, 61n, Word.add(64n, WCon{False{}, WCon{False{}, WCon{False{}, ct}}}, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}})),
            ct, eh, aligned8.add.hi(ct, j0, j1, j2))))

def aligned8.byte.ne(+a: Word(64n), +c: Word(64n), +ha: Aligned8(a), +hc: Aligned8(c), +hne: {XW.U64.eq(a, c) == False{} : Bool},
  +k0: Bool, +k1: Bool, +k2: Bool, +j0: Bool, +j1: Bool, +j2: Bool) ->
  {Word.add(64n, a, WCon{k0, WCon{k1, WCon{k2, Word.zero(61n)}}}) != Word.add(64n, c, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}}) : Word(64n)}:
  aligned8.byte.ne.go(a, c, ha, hc, aligned8.hi61.ne(a, c, ha, hc, hne), k0, k1, k2, j0, j1, j2)

def aligned8.out(+a: Word(64n), +c: Word(64n), +ha: Aligned8(a), +hc: Aligned8(c), +hne: {XW.U64.eq(a, c) == False{} : Bool},
  +j0: Bool, +j1: Bool, +j2: Bool) ->
  Xm.Out(8n, a, Word.add(64n, c, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}})):
  +z = Word.add(64n, c, WCon{j0, WCon{j1, WCon{j2, Word.zero(61n)}}})
  p0 = {(%X.adc.zero(64n, a) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, False{}, False{}, False{}, j0, j1, j2)) : {a != z : Word(64n)}}
  p1 = aligned8.byte.ne(a, c, ha, hc, hne, True{}, False{}, False{}, j0, j1, j2)
  p2 = {(%Equal.sym(Word(64n), Xm.add.nat(2n, a), Word.add(64n, a, XW.U64.from_nat(2n)), add.nat.eq(2n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, False{}, True{}, False{}, j0, j1, j2)) : {Xm.add.nat(2n, a) != z : Word(64n)}}
  p3 = {(%Equal.sym(Word(64n), Xm.add.nat(3n, a), Word.add(64n, a, XW.U64.from_nat(3n)), add.nat.eq(3n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, True{}, True{}, False{}, j0, j1, j2)) : {Xm.add.nat(3n, a) != z : Word(64n)}}
  p4 = {(%Equal.sym(Word(64n), Xm.add.nat(4n, a), Word.add(64n, a, XW.U64.from_nat(4n)), add.nat.eq(4n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, False{}, False{}, True{}, j0, j1, j2)) : {Xm.add.nat(4n, a) != z : Word(64n)}}
  p5 = {(%Equal.sym(Word(64n), Xm.add.nat(5n, a), Word.add(64n, a, XW.U64.from_nat(5n)), add.nat.eq(5n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, True{}, False{}, True{}, j0, j1, j2)) : {Xm.add.nat(5n, a) != z : Word(64n)}}
  p6 = {(%Equal.sym(Word(64n), Xm.add.nat(6n, a), Word.add(64n, a, XW.U64.from_nat(6n)), add.nat.eq(6n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, False{}, True{}, True{}, j0, j1, j2)) : {Xm.add.nat(6n, a) != z : Word(64n)}}
  p7 = {(%Equal.sym(Word(64n), Xm.add.nat(7n, a), Word.add(64n, a, XW.U64.from_nat(7n)), add.nat.eq(7n, a)) : {_ != z : Word(64n)}; aligned8.byte.ne(a, c, ha, hc, hne, True{}, True{}, True{}, j0, j1, j2)) : {Xm.add.nat(7n, a) != z : Word(64n)}}
  (p0, (p1, (p2, (p3, (p4, (p5, (p6, (p7, Unit{}))))))))

def load64.store64.ne_aligned.go(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: Aligned8(a), +hc: Aligned8(c), +hne: {XW.U64.eq(a, c) == False{} : Bool},
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  et: {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}) ->
  {Bytes.load64(Bytes.store64(m, a, w), c) == Bytes.load64(m, c) : Word(64n)}:
  +bs = {[b0, b1, b2, b3, b4, b5, b6, b7] : Bs()}
  +m2 = XM.Bytes.write_list(bs, m, a)
  %Equal.sym(Bs(), XW.U64.to_bytes8(w), bs, et) : {Bytes.load64(XM.Bytes.write_list(_, m, a), c) == Bytes.load64(m, c) : Word(64n)}
  +g0 = {(%X.adc.zero(64n, c) : {XM.Bytes.get(m2, _) == XM.Bytes.get(m, _) : Word(8n)}; Xm.get.write_list.out(bs, m, a, Word.add(64n, c, Word.zero(64n)), aligned8.out(a, c, ha, hc, hne, False{}, False{}, False{}))) : {XM.Bytes.get(m2, c) == XM.Bytes.get(m, c) : Word(8n)}}
  +g1 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.one()), aligned8.out(a, c, ha, hc, hne, True{}, False{}, False{}))
  +g2 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(2n)), aligned8.out(a, c, ha, hc, hne, False{}, True{}, False{}))
  +g3 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(3n)), aligned8.out(a, c, ha, hc, hne, True{}, True{}, False{}))
  +g4 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(4n)), aligned8.out(a, c, ha, hc, hne, False{}, False{}, True{}))
  +g5 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(5n)), aligned8.out(a, c, ha, hc, hne, True{}, False{}, True{}))
  +g6 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(6n)), aligned8.out(a, c, ha, hc, hne, False{}, True{}, True{}))
  +g7 = Xm.get.write_list.out(bs, m, a, Word.add(64n, c, XW.U64.from_nat(7n)), aligned8.out(a, c, ha, hc, hne, True{}, True{}, True{}))
  %Equal.sym(Word(8n), XM.Bytes.get(m2, c), XM.Bytes.get(m, c), g0) :
    {XW.U64.of_bytes8(_, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), g1) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), g2) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(3n))), g3) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(4n))), g4) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(3n))), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(5n))), g5) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(4n))), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(6n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(6n))), g6) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(5n))), _, XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n)))) == Bytes.load64(m, c) : Word(64n)}
  %Equal.sym(Word(8n), XM.Bytes.get(m2, Word.add(64n, c, XW.U64.from_nat(7n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(7n))), g7) :
    {XW.U64.of_bytes8(XM.Bytes.get(m, c), XM.Bytes.get(m, Word.add(64n, c, XW.U64.one())), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(2n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(3n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(4n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(5n))), XM.Bytes.get(m, Word.add(64n, c, XW.U64.from_nat(6n))), _) == Bytes.load64(m, c) : Word(64n)}
  {==}

def load64.store64.ne_aligned.u(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: Aligned8(a), +hc: Aligned8(c), +hne: {XW.U64.eq(a, c) == False{} : Bool},
  r: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
     Sigma<&2, &2, Word(8n), b4 => Sigma<&2, &2, Word(8n), b5 => Sigma<&2, &2, Word(8n), b6 => Sigma<&2, &2, Word(8n), b7 =>
       K.P2({XW.U64.of_bytes8(b0, b1, b2, b3, b4, b5, b6, b7) == w : Word(64n)},
            {XW.U64.to_bytes8(w) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()})>>>>>>>>) ->
  {Bytes.load64(Bytes.store64(m, a, w), c) == Bytes.load64(m, c) : Word(64n)}:
  (+b0, r1) = r
  (+b1, r2) = r1
  (+b2, r3) = r2
  (+b3, r4) = r3
  (+b4, r5) = r4
  (+b5, r6) = r5
  (+b6, r7) = r6
  (+b7, r8) = r7
  (_, et) = r8
  load64.store64.ne_aligned.go(m, a, c, w, ha, hc, hne, b0, b1, b2, b3, b4, b5, b6, b7, et)

def load64.store64.ne_aligned(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +w: Word(64n),
  +ha: Aligned8(a), +hc: Aligned8(c), +hne: {XW.U64.eq(a, c) == False{} : Bool}) ->
  {Bytes.load64(Bytes.store64(m, a, w), c) == Bytes.load64(m, c) : Word(64n)}:
  load64.store64.ne_aligned.u(m, a, c, w, ha, hc, hne, w64.bytes8(w))

# EmitVM <-> X86 value and state correspondence
# ---------------------------------------------

# EmitVM value encoded in a 64-bit x86 register or stack slot (i32 values are zero-extended)
def Val64(v: Sx.Wasm.Value) -> Word(64n):
  match v:
    case Sx.Wasm.Value.i64{w}:
      w
    case Sx.Wasm.Value.i32{U32{w}}:
      Sd.Word.pad(32n, 32n, w)
    case _:
      Word.zero(64n)

def wasm_bytes.get.zero(d: Nat, +k: Nat, w: Word(Nat.add(d, k))) -> {WmM.Wasm.Bytes.get.go(d, k, w, WmM.Wasm.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match d w:
    case 0n _:
      {==}
    case 1n++p WCon{False{}, +t}:
      {==}
    case 1n++p WCon{True{}, +t}:
      {==}

# Linear memory correspondence (Data trace so it is freely copyable in RunInv):
# for every 32-bit byte offset off, xbytes at (hi_base << 32 | off) equals wbytes at off.
type MemTrace<-hi_base: U32> is Data:
  MemTrace.zero{}
  MemTrace.same{off0: Word(32n), b: Word(8n), prev: MemTrace<hi_base>}
  MemTrace.other{a: Word(64n), b: Word(8n), hne: {U32.is_eq(Hi(a), hi_base) == False{} : Bool}, prev: MemTrace<hi_base>}

def MemTrace.x(+hi_base: U32, t: MemTrace<hi_base>) -> XM.Bytes:
  match t:
    case MemTrace.zero{}: XM.Bytes.zero{}
    case MemTrace.same{off0, b, prev}: XM.Bytes.set(MemTrace.x(hi_base, prev), H.W64(hi_base, U32{off0}), b)
    case MemTrace.other{a, b, _, prev}: XM.Bytes.set(MemTrace.x(hi_base, prev), a, b)

def MemTrace.w(+hi_base: U32, t: MemTrace<hi_base>) -> WmM.Wasm.Bytes:
  match t:
    case MemTrace.zero{}: WmM.Wasm.Bytes.zero{}
    case MemTrace.same{off0, b, prev}: WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), MemTrace.w(hi_base, prev), b)
    case MemTrace.other{_, _, _, prev}: MemTrace.w(hi_base, prev)

def MemBytes(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes) -> Data:
  Sigma<&2, &2, MemTrace<hi_base>, t =>
    K.P2({MemTrace.x(hi_base, t) == xbytes : XM.Bytes},
         {MemTrace.w(hi_base, t) == wbytes : WmM.Wasm.Bytes})>

def mem_bytes.zero(+hi_base: U32) -> MemBytes(XM.Bytes.zero{}, hi_base, WmM.Wasm.Bytes.zero{}):
  (MemTrace.zero{}, ({==}, {==}))

def mem_bytes.set_other(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +a: Word(64n), +b: Word(8n),
  mb: MemBytes(xbytes, hi_base, wbytes), hne: {U32.is_eq(Hi(a), hi_base) == False{} : Bool}) ->
  MemBytes(XM.Bytes.set(xbytes, a, b), hi_base, wbytes):
  (t, (ex, ew)) = mb
  (MemTrace.other{a, b, hne, t},
   (Equal.cong(XM.Bytes, XM.Bytes, z => XM.Bytes.set(z, a, b), MemTrace.x(hi_base, t), xbytes, ex), ew))

def mem_bytes.set_same(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +off0: Word(32n), +b: Word(8n),
  mb: MemBytes(xbytes, hi_base, wbytes)) ->
  MemBytes(XM.Bytes.set(xbytes, H.W64(hi_base, U32{off0}), b), hi_base, WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), wbytes, b)):
  (t, (ex, ew)) = mb
  (MemTrace.same{off0, b, t},
   (Equal.cong(XM.Bytes, XM.Bytes, z => XM.Bytes.set(z, H.W64(hi_base, U32{off0}), b), MemTrace.x(hi_base, t), xbytes, ex),
    Equal.cong(WmM.Wasm.Bytes, WmM.Wasm.Bytes, z => WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), z, b), MemTrace.w(hi_base, t), wbytes, ew)))

# Setting a single byte at (hi_base << 32 | off0) matches Wasm.Bytes.set(False{}, off0, wbytes, b)
def wasm_bytes.get.set.eq(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: WmM.Wasm.Bytes, +b: Word(8n)) ->
  {WmM.Wasm.Bytes.get.go(d, k, w, WmM.Wasm.Bytes.set.go(d, k, w, m, b)) == b : Word(8n)}:
  match d w m:
    case 0n _ _:
      {==}
    case 1n++p WCon{False{}, +t} WmM.Wasm.Bytes.node{lo, _}:
      wasm_bytes.get.set.eq(p, k, t, lo, b)
    case 1n++p WCon{False{}, +t} WmM.Wasm.Bytes.zero{}:
      wasm_bytes.get.set.eq(p, k, t, WmM.Wasm.Bytes.zero{}, b)
    case 1n++p WCon{False{}, +t} WmM.Wasm.Bytes.byte{_}:
      wasm_bytes.get.set.eq(p, k, t, WmM.Wasm.Bytes.zero{}, b)
    case 1n++p WCon{True{}, +t} WmM.Wasm.Bytes.node{_, hi}:
      wasm_bytes.get.set.eq(p, k, t, hi, b)
    case 1n++p WCon{True{}, +t} WmM.Wasm.Bytes.zero{}:
      wasm_bytes.get.set.eq(p, k, t, WmM.Wasm.Bytes.zero{}, b)
    case 1n++p WCon{True{}, +t} WmM.Wasm.Bytes.byte{_}:
      wasm_bytes.get.set.eq(p, k, t, WmM.Wasm.Bytes.zero{}, b)

def wasm_bytes.get.set.ne(d: Nat, +k: Nat, w1: Word(Nat.add(d, k)), w2: Word(Nat.add(d, k)), m: WmM.Wasm.Bytes, +b: Word(8n),
  h: {Sd.Word.low(d, k, w1) != Sd.Word.low(d, k, w2) : Word(d)}) ->
  {WmM.Wasm.Bytes.get.go(d, k, w2, WmM.Wasm.Bytes.set.go(d, k, w1, m, b)) == WmM.Wasm.Bytes.get.go(d, k, w2, m) : Word(8n)}:
  match d w1 w2 m:
    case 0n _ _ _:
      Empty.absurd({b == WmM.Wasm.Bytes.get.go(0n, k, w2, m) : Word(8n)}, h({==}))
    case 1n++p WCon{False{}, +t1} WCon{False{}, +t2} WmM.Wasm.Bytes.node{lo, _}:
      wasm_bytes.get.set.ne(p, k, t1, t2, lo, b, Xm.wcon.tail.ne(p, False{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h))
    case 1n++p WCon{False{}, +t1} WCon{False{}, +t2} WmM.Wasm.Bytes.zero{}:
      Equal.trans(Word(8n), WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.set.go(p, k, t1, WmM.Wasm.Bytes.zero{}, b)),
        WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.zero{}), Word.zero(8n),
        wasm_bytes.get.set.ne(p, k, t1, t2, WmM.Wasm.Bytes.zero{}, b, Xm.wcon.tail.ne(p, False{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h)),
        wasm_bytes.get.zero(p, k, t2))
    case 1n++p WCon{False{}, +t1} WCon{False{}, +t2} WmM.Wasm.Bytes.byte{_}:
      Equal.trans(Word(8n), WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.set.go(p, k, t1, WmM.Wasm.Bytes.zero{}, b)),
        WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.zero{}), Word.zero(8n),
        wasm_bytes.get.set.ne(p, k, t1, t2, WmM.Wasm.Bytes.zero{}, b, Xm.wcon.tail.ne(p, False{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h)),
        wasm_bytes.get.zero(p, k, t2))
    case 1n++p WCon{False{}, _} WCon{True{}, _} WmM.Wasm.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{False{}, _} WCon{True{}, +t2} WmM.Wasm.Bytes.zero{}:
      wasm_bytes.get.zero(p, k, t2)
    case 1n++p WCon{False{}, _} WCon{True{}, +t2} WmM.Wasm.Bytes.byte{_}:
      wasm_bytes.get.zero(p, k, t2)
    case 1n++p WCon{True{}, _} WCon{False{}, _} WmM.Wasm.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{True{}, _} WCon{False{}, +t2} WmM.Wasm.Bytes.zero{}:
      wasm_bytes.get.zero(p, k, t2)
    case 1n++p WCon{True{}, _} WCon{False{}, +t2} WmM.Wasm.Bytes.byte{_}:
      wasm_bytes.get.zero(p, k, t2)
    case 1n++p WCon{True{}, +t1} WCon{True{}, +t2} WmM.Wasm.Bytes.node{_, hi}:
      wasm_bytes.get.set.ne(p, k, t1, t2, hi, b, Xm.wcon.tail.ne(p, True{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h))
    case 1n++p WCon{True{}, +t1} WCon{True{}, +t2} WmM.Wasm.Bytes.zero{}:
      Equal.trans(Word(8n), WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.set.go(p, k, t1, WmM.Wasm.Bytes.zero{}, b)),
        WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.zero{}), Word.zero(8n),
        wasm_bytes.get.set.ne(p, k, t1, t2, WmM.Wasm.Bytes.zero{}, b, Xm.wcon.tail.ne(p, True{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h)),
        wasm_bytes.get.zero(p, k, t2))
    case 1n++p WCon{True{}, +t1} WCon{True{}, +t2} WmM.Wasm.Bytes.byte{_}:
      Equal.trans(Word(8n), WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.set.go(p, k, t1, WmM.Wasm.Bytes.zero{}, b)),
        WmM.Wasm.Bytes.get.go(p, k, t2, WmM.Wasm.Bytes.zero{}), Word.zero(8n),
        wasm_bytes.get.set.ne(p, k, t1, t2, WmM.Wasm.Bytes.zero{}, b, Xm.wcon.tail.ne(p, True{}, Sd.Word.low(p, k, t1), Sd.Word.low(p, k, t2), h)),
        wasm_bytes.get.zero(p, k, t2))

def mem_bytes.get.same.if(eq: Bool, +x0: XM.Bytes, +hi_base: U32, +w0: WmM.Wasm.Bytes, +off0: Word(32n), +off: Word(32n), +b: Word(8n),
  +e: {U32.is_eq(U32{off0}, U32{off}) == eq : Bool},
  ih: {XM.Bytes.get(x0, H.W64(hi_base, U32{off})) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), w0) : Word(8n)}) ->
  {XM.Bytes.get(XM.Bytes.set(x0, H.W64(hi_base, U32{off0}), b), H.W64(hi_base, U32{off})) ==
   WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), w0, b)) : Word(8n)}:
  match eq:
    case True{}:
      +eo = Equal.cong(U32, Word(32n), z => X.u32.bits(z), U32{off0}, U32{off}, Q.eq.of(U32{off0}, U32{off}, e))
      %Equal.sym(Word(32n), off0, off, eo) :
        {XM.Bytes.get(XM.Bytes.set(x0, H.W64(hi_base, U32{_}), b), H.W64(hi_base, U32{off})) ==
         WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{_}), w0, b)) : Word(8n)}
      Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(x0, H.W64(hi_base, U32{off}), b), H.W64(hi_base, U32{off})), b,
        WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off}), w0, b)),
        Xm.bytes.get.set.eq(x0, H.W64(hi_base, U32{off}), b),
        Equal.sym(Word(8n), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off}), w0, b)), b,
          wasm_bytes.get.set.eq(32n, 32n, H.W64(0, U32{off}), w0, b)))
    case False{}:
      hne64: {H.W64(hi_base, U32{off0}) != H.W64(hi_base, U32{off}) : Word(64n)} = e64 =>
        +el = Equal.cong(Word(64n), Word(32n), z => XW.U64.lo32(z), H.W64(hi_base, U32{off0}), H.W64(hi_base, U32{off}), e64)
        +eo = Equal.trans(Word(32n), off0, XW.U64.lo32(H.W64(hi_base, U32{off0})), off,
          Equal.sym(Word(32n), XW.U64.lo32(H.W64(hi_base, U32{off0})), off0, X.lo.cat(off0, H.bits(hi_base))),
          Equal.trans(Word(32n), XW.U64.lo32(H.W64(hi_base, U32{off0})), XW.U64.lo32(H.W64(hi_base, U32{off})), off, el, X.lo.cat(off, H.bits(hi_base))))
        +et = {(%eo : {U32.is_eq(U32{off0}, U32{_}) == True{} : Bool}; Q.eq.same(U32{off0})) : {U32.is_eq(U32{off0}, U32{off}) == True{} : Bool}}
        K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(U32{off0}, U32{off}), False{}, Equal.sym(Bool, U32.is_eq(U32{off0}, U32{off}), True{}, et), e))
      hnelow: {Sd.Word.low(32n, 32n, H.W64(0, U32{off0})) != Sd.Word.low(32n, 32n, H.W64(0, U32{off})) : Word(32n)} = el =>
        +eo = Equal.trans(Word(32n), off0, Sd.Word.low(32n, 32n, H.W64(0, U32{off0})), off,
          Equal.sym(Word(32n), Sd.Word.low(32n, 32n, H.W64(0, U32{off0})), off0, W.low.cat(32n, 32n, off0, Word.zero(32n))),
          Equal.trans(Word(32n), Sd.Word.low(32n, 32n, H.W64(0, U32{off0})), Sd.Word.low(32n, 32n, H.W64(0, U32{off})), off, el, W.low.cat(32n, 32n, off, Word.zero(32n))))
        +et = {(%eo : {U32.is_eq(U32{off0}, U32{_}) == True{} : Bool}; Q.eq.same(U32{off0})) : {U32.is_eq(U32{off0}, U32{off}) == True{} : Bool}}
        K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(U32{off0}, U32{off}), False{}, Equal.sym(Bool, U32.is_eq(U32{off0}, U32{off}), True{}, et), e))
      Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(x0, H.W64(hi_base, U32{off0}), b), H.W64(hi_base, U32{off})),
        XM.Bytes.get(x0, H.W64(hi_base, U32{off})),
        WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), w0, b)),
        Xm.bytes.get.set.ne(x0, H.W64(hi_base, U32{off0}), H.W64(hi_base, U32{off}), b, hne64),
        Equal.trans(Word(8n), XM.Bytes.get(x0, H.W64(hi_base, U32{off})),
          WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), w0),
          WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), w0, b)),
          ih,
          Equal.sym(Word(8n), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.set(False{}, H.W64(0, U32{off0}), w0, b)),
            WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), w0),
            wasm_bytes.get.set.ne(32n, 32n, H.W64(0, U32{off0}), H.W64(0, U32{off}), w0, b, hnelow))))

def hi.w64(hb: U32, +off: Word(32n)) -> {Hi(H.W64(hb, U32{off})) == hb : U32}:
  match hb:
    case U32{+w}: Equal.cong(Word(32n), U32, z => U32{z}, XW.U64.hi32(H.W64(U32{w}, U32{off})), w, X.hi.cat(off, w))

def mem_trace.get(+hi_base: U32, t: MemTrace<hi_base>, +off: Word(32n)) ->
  {XM.Bytes.get(MemTrace.x(hi_base, t), H.W64(hi_base, U32{off})) ==
   WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), MemTrace.w(hi_base, t)) : Word(8n)}:
  match t:
    case MemTrace.zero{}:
      Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.zero{}, H.W64(hi_base, U32{off})), Word.zero(8n),
        WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.zero{}),
        Xm.bytes.get.zero(H.W64(hi_base, U32{off})),
        Equal.sym(Word(8n), WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), WmM.Wasm.Bytes.zero{}), Word.zero(8n),
          wasm_bytes.get.zero(32n, 32n, H.W64(0, U32{off}))))
    case MemTrace.same{+off0, +b, +prev}:
      mem_bytes.get.same.if(U32.is_eq(U32{off0}, U32{off}), MemTrace.x(hi_base, prev), hi_base, MemTrace.w(hi_base, prev),
        off0, off, b, {==}, mem_trace.get(hi_base, prev, off))
    case MemTrace.other{+a, +b, hne, +prev}:
      +ec = {(%Equal.sym(U32, Hi(H.W64(hi_base, U32{off})), hi_base, hi.w64(hi_base, off)) :
        {U32.is_eq(Hi(a), _) == False{} : Bool}; hne) : {U32.is_eq(Hi(a), Hi(H.W64(hi_base, U32{off}))) == False{} : Bool}}
      Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(MemTrace.x(hi_base, prev), a, b), H.W64(hi_base, U32{off})),
        XM.Bytes.get(MemTrace.x(hi_base, prev), H.W64(hi_base, U32{off})),
        WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), MemTrace.w(hi_base, prev)),
        bytes.get.set.hi_ne(MemTrace.x(hi_base, prev), a, H.W64(hi_base, U32{off}), b, ec),
        mem_trace.get(hi_base, prev, off))

def mem_bytes.get(+xbytes: XM.Bytes, +hi_base: U32, +wbytes: WmM.Wasm.Bytes, +off: Word(32n),
  mb: MemBytes(xbytes, hi_base, wbytes)) ->
  {XM.Bytes.get(xbytes, H.W64(hi_base, U32{off})) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), wbytes) : Word(8n)}:
  (+t, (ex, ew)) = mb
  %ex : {XM.Bytes.get(_, H.W64(hi_base, U32{off})) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), wbytes) : Word(8n)}
  %ew : {XM.Bytes.get(MemTrace.x(hi_base, t), H.W64(hi_base, U32{off})) == WmM.Wasm.Bytes.get(False{}, H.W64(0, U32{off}), _) : Word(8n)}
  mem_trace.get(hi_base, t, off)

# Code-region agreement (Data trace): m agrees with initial ELF memory m0 on all Hi == 0 bytes
type CodeTrace<-m0: XM.Bytes> is Data:
  CodeTrace.refl{}
  CodeTrace.set{a: Word(64n), b: Word(8n), hne: {U32.is_eq(Hi(a), 0) == False{} : Bool}, prev: CodeTrace<m0>}

def CodeTrace.m(+m0: XM.Bytes, t: CodeTrace<m0>) -> XM.Bytes:
  match t:
    case CodeTrace.refl{}: m0
    case CodeTrace.set{a, b, _, prev}: XM.Bytes.set(CodeTrace.m(m0, prev), a, b)

def CodeSame(+m: XM.Bytes, +m0: XM.Bytes) -> Data:
  Sigma<&2, &2, CodeTrace<m0>, t => {CodeTrace.m(m0, t) == m : XM.Bytes}>

def code_same.refl(+m0: XM.Bytes) -> CodeSame(m0, m0):
  (CodeTrace.refl{}, {==})

def code_same.set(+m: XM.Bytes, +m0: XM.Bytes, +a: Word(64n), +b: Word(8n),
  cs: CodeSame(m, m0), hne: {U32.is_eq(Hi(a), 0) == False{} : Bool}) ->
  CodeSame(XM.Bytes.set(m, a, b), m0):
  (t, e) = cs
  (CodeTrace.set{a, b, hne, t}, Equal.cong(XM.Bytes, XM.Bytes, z => XM.Bytes.set(z, a, b), CodeTrace.m(m0, t), m, e))

def code_trace.get(+m0: XM.Bytes, t: CodeTrace<m0>, +c: Word(64n), +h0: {Hi(c) == 0 : U32}) ->
  {XM.Bytes.get(CodeTrace.m(m0, t), c) == XM.Bytes.get(m0, c) : Word(8n)}:
  match t:
    case CodeTrace.refl{}: {==}
    case CodeTrace.set{+a, +b, hne, +prev}:
      +ec = {(%Equal.sym(U32, Hi(c), 0, h0) : {U32.is_eq(Hi(a), _) == False{} : Bool}; hne) : {U32.is_eq(Hi(a), Hi(c)) == False{} : Bool}}
      Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(CodeTrace.m(m0, prev), a, b), c),
        XM.Bytes.get(CodeTrace.m(m0, prev), c), XM.Bytes.get(m0, c),
        bytes.get.set.hi_ne(CodeTrace.m(m0, prev), a, c, b, ec),
        code_trace.get(m0, prev, c, h0))

def code_same.get(+m: XM.Bytes, +m0: XM.Bytes, +c: Word(64n), cs: CodeSame(m, m0), +h0: {Hi(c) == 0 : U32}) ->
  {XM.Bytes.get(m, c) == XM.Bytes.get(m0, c) : Word(8n)}:
  (+t, e) = cs
  %e : {XM.Bytes.get(_, c) == XM.Bytes.get(m0, c) : Word(8n)}
  code_trace.get(m0, t, c, h0)
