import Base
import ../shared/leb.bend as Lb
import ../shared/bytes.bend as By
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Emit/impl.bend as Em

# Objects (x86-64 machine code)
# =============================
#
# Lowers Emit.Body (64-bit stack IR) to position-independent baseline x86-64 machine code.
#
# Register assignment:
#   Virtual stack slots 0..7 & args 0..7 : rax(0), rcx(1), rdx(2), rsi(6), rdi(7), r8(8), r9(9), r10(10)
#   Virtual stack slots >= 8             : [rbp - 8*(m + (d - 8) + 1)]
#   Overflow args >= 8                   : [r15 + 128 + 8*(i - 8)]
#   Scratch (never live stack slots)     : r11(11), rbx(3)
#   Pinned machine registers             : rsp(4)=stack, rbp(5)=frame, r12(12)=mem, r13(13)=flat,
#                                          r14(14)=fn_table, r15(15)=state_base

# Tables
# ------

type Place is Data:
  Place.here{}
  Place.lo{p: Place}
  Place.hi{p: Place}

type Tables is Data:
  Tables{ls: Nm.Trie<Place>, cs: Nm.Trie<Place>, vs: Nm.Trie<Place>, ts: Nm.Trie<Place>}

def Place.if(zero: Bool, lo: Unit -> Place, hi: Unit -> Place) -> Place:
  match zero:
    case True{}:
      Place.lo{lo(Unit{})}
    case False{}:
      Place.hi{hi(Unit{})}

def Table.free(t: Nm.Trie<Place>, +b: U32) -> Place:
  match t:
    case Nm.Trie.empty{}:
      Place.here{}
    case Nm.Trie.node{_, _, _, lo, hi}:
      Place.if(Nm.Bit.is_zero(b), u => Table.free(lo, U32.shr(b)), u => Table.free(hi, U32.shr(b)))

type Added is Data:
  Added{t: Nm.Trie<Place>, p: Place}

def Table.add.if(p: Maybe<&2, Place>, +h: U32, +k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  match p:
    case Some{p0}:
      Added{t, p0}
    case None{}:
      +q = Table.free(t, h)
      Added{Nm.Trie.put(Place, t, h, h, k, Some{q}), q}

def Table.add(+k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  +h = Nm.Name.hash(k)
  Table.add.if(Nm.Trie.find(Place, t, h, h, k), h, k, t)

# Parts & O(1)-concat rope
# ------------------------

type Part is Data:
  Part.byte{b: U32}
  # four bytes, little-endian
  Part.four{w: U32}
  # 4-byte LE function index
  Part.fn{s: Nt.Side, p: Place, u: Nat}
  # 4-byte LE label kind
  Part.kind{p: Place}
  # 8-byte LE constructor word: lo (4B) then Hi(kind, flags) (4B)
  Part.ctor{p: Place, flags: U32, lo: U32}

def Part.size(p: Part) -> Nat:
  match p:
    case Part.byte{_}:
      1n
    case Part.ctor{_, _, _}:
      8n
    case _:
      4n

type Seq is Data:
  Seq.nil{}
  Seq.snoc{s: Seq, p: Part}
  Seq.cat{a: Seq, b: Seq}

# Flatten Seq into reversed List<Part> (last part at head, as Parts.bytes expects)
def Seq.flat(s: Seq, r: List<&2, Part>) -> List<&2, Part>:
  match s:
    case Seq.nil{}:
      r
    case Seq.snoc{a, p}:
      Con{p, Seq.flat(a, r)}
    case Seq.cat{a, b}:
      Seq.flat(b, Seq.flat(a, r))

type Named is Data:
  Named{p: Part, t: Tables}

def Added.named(a: Added, t: Nm.Trie<Place> -> Tables, f: Place -> Part) -> Named:
  match a:
    case Added{t0, p}:
      Named{f(p), t(t0)}

def Tables.label(k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match t:
    case Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, ls), ls2 => Tables{ls2, cs, vs, ts}, f)

def Tables.def(s: Nt.Side, k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match s t:
    case Nt.Side.call{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, cs), cs2 => Tables{ls, cs2, vs, ts}, f)
    case Nt.Side.value{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, vs), vs2 => Tables{ls, cs, vs2, ts}, f)
    case Nt.Side.tree{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, ts), ts2 => Tables{ls, cs, vs, ts2}, f)

# Byte output buffer
# ------------------

type Out is Data:
  Out{n: Nat, w: U32, ps: Seq, size: Nat, t: Tables}

def Out.tables(o: Out) -> Tables:
  match o:
    case Out{_, _, _, _, t}:
      t

def Out.size(o: Out) -> Nat:
  match o:
    case Out{_, _, _, size, _}:
      size

def If.u32(c: Bool, a: Unit -> U32, b: Unit -> U32) -> U32:
  match c:
    case True{}:
      a(Unit{})
    case False{}:
      b(Unit{})

def If.out(c: Bool, a: Out -> Out, b: Out -> Out, o: Out) -> Out:
  match c:
    case True{}:
      a(o)
    case False{}:
      b(o)

def Wait.seq(n: Nat, +w: U32, s: Seq) -> Seq:
  match n:
    case 0n:
      s
    case 1n:
      Seq.snoc{s, Part.byte{w}}
    case 2n:
      Seq.snoc{Seq.snoc{s, Part.byte{w}}, Part.byte{U32.shrn(w, 8n)}}
    case _:
      Seq.snoc{Seq.snoc{Seq.snoc{s, Part.byte{w}}, Part.byte{U32.shrn(w, 8n)}}, Part.byte{U32.shrn(w, 16n)}}

def Out.byte(b: U32, o: Out) -> Out:
  match o:
    case Out{0n, _, ps, size, t}:
      Out{1n, U32.and(b, 255), ps, 1n+size, t}
    case Out{1n, w, ps, size, t}:
      Out{2n, U32.or(w, U32.shln(U32.and(b, 255), 8n)), ps, 1n+size, t}
    case Out{2n, w, ps, size, t}:
      Out{3n, U32.or(w, U32.shln(U32.and(b, 255), 16n)), ps, 1n+size, t}
    case Out{_, w, ps, size, t}:
      Out{0n, 0, Seq.snoc{ps, Part.four{U32.or(w, U32.shln(U32.and(b, 255), 24n))}}, 1n+size, t}

def Out.u32(+x: U32, o: Out) -> Out:
  Out.byte(U32.shrn(x, 24n), Out.byte(U32.shrn(x, 16n), Out.byte(U32.shrn(x, 8n), Out.byte(x, o))))

def Out.u64(lo: U32, hi: U32, o: Out) -> Out:
  Out.u32(hi, Out.u32(lo, o))

def Out.bytes(bs: List<&2, U32>, o: Out) -> Out:
  match bs:
    case Nil{}:
      o
    case Con{b, rest}:
      Out.bytes(rest, Out.byte(b, o))

def Out.part(r: Named, n: Nat, w: U32, ps: Seq, size: Nat) -> Out:
  match r:
    case Named{+p, t}:
      Out{0n, 0, Seq.snoc{Wait.seq(n, w, ps), p}, Nat.add(Part.size(p), size), t}

def Out.label(k: List<&2, Word(8n)>, f: Place -> Part, o: Out) -> Out:
  match o:
    case Out{n, w, ps, size, t}:
      Out.part(Tables.label(k, t, f), n, w, ps, size)

def Out.def(s: Nt.Side, k: List<&2, Word(8n)>, f: Place -> Part, o: Out) -> Out:
  match o:
    case Out{n, w, ps, size, t}:
      Out.part(Tables.def(s, k, t, f), n, w, ps, size)

def Out.cat(a: Out, b: Out) -> Out:
  match a b:
    case Out{na, wa, psa, sa, _} Out{nb, wb, psb, sb, tb}:
      Out{0n, 0, Seq.cat{Wait.seq(na, wa, psa), Wait.seq(nb, wb, psb)}, Nat.add(sa, sb), tb}

# x86-64 low-level instruction encoders
# -------------------------------------

def Reg.lo(r: U32) -> U32:
  U32.and(r, 7)

def Reg.hi(r: U32) -> U32:
  U32.shrn(r, 3n)

def Rex(w: U32, r: U32, x: U32, b: U32) -> U32:
  U32.or(64, U32.or(U32.shln(w, 3n), U32.or(U32.shln(r, 2n), U32.or(U32.shln(x, 1n), b))))

def ModRM(m: U32, reg: U32, rm: U32) -> U32:
  U32.or(U32.shln(m, 6n), U32.or(U32.shln(Reg.lo(reg), 3n), Reg.lo(rm)))

def Sib(s: U32, idx: U32, base: U32) -> U32:
  U32.or(U32.shln(s, 6n), U32.or(U32.shln(Reg.lo(idx), 3n), Reg.lo(base)))

def Rex.opt(r: U32, x: U32, b: U32, o: Out) -> Out:
  +v = Rex(0, r, x, b)
  If.out(U32.is_eq(v, 64), o1 => o1, o1 => Out.byte(v, o1), o)

def R.rax() -> U32:
  0

def R.rcx() -> U32:
  1

def R.rdx() -> U32:
  2

def R.rbx() -> U32:
  3

def R.rbp() -> U32:
  5

def R.r11() -> U32:
  11

def R.r12() -> U32:
  12

def R.r13() -> U32:
  13

def R.r15() -> U32:
  15

# Virtual stack slot 0..7 -> hardware register
def Slot.reg(+d: U32) -> U32:
  If.u32(U32.is_lt(d, 3), u => d, u => U32.add(d, 3))

# 64-bit reg-reg op: dst = dst op src (add=1, or=9, and=33, sub=41, xor=49, cmp=57, test=133, mov=137)
def X.rr64(op: U32, +dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, src, dst), Out.byte(op, Out.byte(Rex(1, Reg.hi(src), 0, Reg.hi(dst)), o)))

# 32-bit reg-reg op (zero-extends to 64 bits)
def X.rr32(op: U32, +dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, src, dst), Out.byte(op, Rex.opt(Reg.hi(src), 0, Reg.hi(dst), o)))

def X.mov64(+dst: U32, +src: U32, o: Out) -> Out:
  If.out(U32.is_eq(dst, src), o1 => o1, o1 => X.rr64(137, dst, src, o1), o)

def X.mov32(+dst: U32, +src: U32, o: Out) -> Out:
  X.rr32(137, dst, src, o)

def X.movsxd(+dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, dst, src), Out.byte(99, Out.byte(Rex(1, Reg.hi(dst), 0, Reg.hi(src)), o)))

def X.imul64(+dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, dst, src), Out.byte(175, Out.byte(15, Out.byte(Rex(1, Reg.hi(dst), 0, Reg.hi(src)), o))))

def X.imul32(+dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, dst, src), Out.byte(175, Out.byte(15, Rex.opt(Reg.hi(dst), 0, Reg.hi(src), o))))

def X.cmove(+dst: U32, +src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, dst, src), Out.byte(68, Out.byte(15, Out.byte(Rex(1, Reg.hi(dst), 0, Reg.hi(src)), o))))

# setcc r11b; movzx dst32, r11b (sete=148, setb=146, setae=147, setge=157)
def X.setcc(cc: U32, +dst: U32, o: Out) -> Out:
  Out.byte(ModRM(3, dst, 3), Out.byte(182, Out.byte(15, Out.byte(Rex(0, Reg.hi(dst), 0, 1),
    Out.byte(195, Out.byte(cc, Out.byte(15, Out.byte(65, o))))))))

def X.div64(+src: U32, o: Out) -> Out:
  Out.byte(ModRM(3, 6, src), Out.byte(247, Out.byte(Rex(1, 0, 0, Reg.hi(src)), o)))

def X.shift64(ext: U32, +dst: U32, o: Out) -> Out:
  Out.byte(ModRM(3, ext, dst), Out.byte(211, Out.byte(Rex(1, 0, 0, Reg.hi(dst)), o)))

def X.shift32(ext: U32, +dst: U32, o: Out) -> Out:
  Out.byte(ModRM(3, ext, dst), Out.byte(211, Rex.opt(0, 0, Reg.hi(dst), o)))

def X.shift.sz(is64: Bool, +ext: U32, +dst: U32, o: Out) -> Out:
  If.out(is64, o1 => X.shift64(ext, dst, o1), o1 => X.shift32(ext, dst, o1), o)

def X.imm32(+dst: U32, lo: U32, o: Out) -> Out:
  Out.u32(lo, Out.byte(U32.add(184, Reg.lo(dst)), Rex.opt(0, 0, Reg.hi(dst), o)))

def X.imm64(+dst: U32, lo: U32, hi: U32, o: Out) -> Out:
  Out.u64(lo, hi, Out.byte(U32.add(184, Reg.lo(dst)), Out.byte(Rex(1, 0, 0, Reg.hi(dst)), o)))

def X.imm(+dst: U32, +hi: U32, +lo: U32, o: Out) -> Out:
  If.out(U32.is_zero(hi), o1 => X.imm32(dst, lo, o1), o1 => X.imm64(dst, lo, hi, o1), o)

def X.load_base(+dst: U32, +base: U32, disp: U32, o: Out) -> Out:
  Out.u32(disp, Out.byte(ModRM(2, dst, base), Out.byte(139, Out.byte(Rex(1, Reg.hi(dst), 0, Reg.hi(base)), o))))

def X.store_base(+base: U32, disp: U32, +src: U32, o: Out) -> Out:
  Out.u32(disp, Out.byte(ModRM(2, src, base), Out.byte(137, Out.byte(Rex(1, Reg.hi(src), 0, Reg.hi(base)), o))))

def X.load_idx(+dst: U32, +base: U32, +idx: U32, disp: U32, o: Out) -> Out:
  Out.u32(disp, Out.byte(Sib(0, idx, base), Out.byte(ModRM(2, dst, 4), Out.byte(139, Out.byte(Rex(1, Reg.hi(dst), Reg.hi(idx), Reg.hi(base)), o)))))

def X.store_idx(+base: U32, +idx: U32, disp: U32, +src: U32, o: Out) -> Out:
  Out.u32(disp, Out.byte(Sib(0, idx, base), Out.byte(ModRM(2, src, 4), Out.byte(137, Out.byte(Rex(1, Reg.hi(src), Reg.hi(idx), Reg.hi(base)), o)))))

def X.load8_r11(o: Out) -> Out:
  Out.bytes([79, 15, 182, 28, 28], o)

def X.store8_r11_bl(o: Out) -> Out:
  Out.bytes([67, 136, 28, 28], o)

def X.push(+r: U32, o: Out) -> Out:
  Out.byte(U32.add(80, Reg.lo(r)), Rex.opt(0, 0, Reg.hi(r), o))

def X.pop(+r: U32, o: Out) -> Out:
  Out.byte(U32.add(88, Reg.lo(r)), Rex.opt(0, 0, Reg.hi(r), o))

def X.epilogue(o: Out) -> Out:
  Out.bytes([72, 137, 236, 93, 195], o)

def X.ud2(o: Out) -> Out:
  Out.bytes([15, 11], o)

# Virtual stack & frame context
# -----------------------------

type Ctx is Data:
  Ctx{m: U32, spills: U32}

def Neg8.lo(s: U32) -> U32:
  U32.sub(0, U32.shln(s, 3n))

def Neg8.hi(+s: U32) -> U32:
  +lo = U32.shln(s, 3n)
  +hi = U32.shrn(s, 29n)
  If.u32(U32.is_zero(lo), u => U32.sub(0, hi), u => U32.sub(4294967295, hi))

def X.load_rbp_far(+dst: U32, +slot: U32, o: Out) -> Out:
  Out.byte(0, Out.byte(Sib(0, dst, 5), Out.byte(ModRM(1, dst, 4), Out.byte(139,
    Out.byte(Rex(1, Reg.hi(dst), Reg.hi(dst), 0), X.imm64(dst, Neg8.lo(slot), Neg8.hi(slot), o))))))

def X.load_rbp(+dst: U32, +slot: U32, o: Out) -> Out:
  If.out(U32.is_lt(slot, 268435456),
    o1 => X.load_base(dst, R.rbp(), Neg8.lo(slot), o1),
    o1 => X.load_rbp_far(dst, slot, o1), o)

def X.store_rbp_far(+src: U32, +tmp: U32, +slot: U32, o: Out) -> Out:
  Out.byte(0, Out.byte(Sib(0, tmp, 5), Out.byte(ModRM(1, src, 4), Out.byte(137,
    Out.byte(Rex(1, Reg.hi(src), Reg.hi(tmp), 0), X.imm64(tmp, Neg8.lo(slot), Neg8.hi(slot), o))))))

def X.store_rbp(+src: U32, +slot: U32, o: Out) -> Out:
  +tmp = If.u32(U32.is_eq(src, 11), u => R.rbx(), u => R.r11())
  If.out(U32.is_lt(slot, 268435456),
    o1 => X.store_base(R.rbp(), Neg8.lo(slot), src, o1),
    o1 => X.store_rbp_far(src, tmp, slot, o1), o)

def Local.slot(i: U32) -> U32:
  U32.inc(i)

def Spill.slot(ctx: Ctx, d: U32) -> U32:
  match ctx:
    case Ctx{m, _}:
      U32.inc(U32.add(m, U32.sub(d, 8)))

def Frame.slots(ctx: Ctx) -> U32:
  match ctx:
    case Ctx{m, sp}:
      U32.and(U32.inc(U32.add(m, sp)), 4294967294)

def Load.slot(+ctx: Ctx, +d: U32, +dst: U32, o: Out) -> Out:
  If.out(U32.is_lt(d, 8), o1 => X.mov64(dst, Slot.reg(d), o1), o1 => X.load_rbp(dst, Spill.slot(ctx, d), o1), o)

def Store.slot(+ctx: Ctx, +d: U32, +src: U32, o: Out) -> Out:
  If.out(U32.is_lt(d, 8), o1 => X.mov64(Slot.reg(d), src, o1), o1 => X.store_rbp(src, Spill.slot(ctx, d), o1), o)

def Push.with.if(in_reg: Bool, ctx: Ctx, d: U32, f: U32 -> Out -> Out, o: Out) -> Out:
  match in_reg:
    case True{}:
      f(Slot.reg(d), o)
    case False{}:
      Store.slot(ctx, d, R.r11(), f(R.r11(), o))

def Push.with(ctx: Ctx, +d: U32, f: U32 -> Out -> Out, o: Out) -> Out:
  Push.with.if(U32.is_lt(d, 8), ctx, d, f, o)

# Stack depth & push/set count prepass
# ------------------------------------

type Depth is Data:
  Depth{cur: U32, peak: U32, ps: U32}

def Depth.peak(st: Depth) -> U32:
  match st:
    case Depth{_, pk, _}:
      pk

def Depth.ps(st: Depth) -> U32:
  match st:
    case Depth{_, _, ps}:
      ps

def Ps.inc(+ps: U32) -> U32:
  If.u32(U32.is_lt(ps, 2147483648), u => U32.inc(ps), u => ps)

def Depth.set(+cur: U32, peak: U32, ps: U32) -> Depth:
  Depth{cur, U32.max(cur, peak), ps}

def Opcode.depth(op: Em.Opcode, +d: U32, peak: U32, ps: U32) -> Depth:
  match op:
    case Em.Opcode.unreachable{}:
      Depth{0, peak, ps}
    case Em.Opcode.return{}:
      Depth{0, peak, ps}
    case Em.Opcode.select{}:
      Depth{U32.sub(d, 2), peak, ps}
    case Em.Opcode.eqz{}:
      Depth{d, peak, ps}
    case Em.Opcode.eqz32{}:
      Depth{d, peak, ps}
    case Em.Opcode.wrap{}:
      Depth{d, peak, ps}
    case Em.Opcode.extend{}:
      Depth{d, peak, ps}
    case Em.Opcode.extend_s{}:
      Depth{d, peak, ps}
    case _:
      Depth{U32.sub(d, 1), peak, ps}

def Body.arity(+t: U32) -> U32:
  If.u32(U32.is_eq(t, 4294967295), u => 4294967295,
    u => If.u32(U32.is_zero(t), v => 1,
      v => If.u32(U32.is_eq(t, 1), w => 2, w => U32.sub(t, 2))))

def Code.depth(xs: List<&2, Em.Instr>, st: Depth) -> Depth:
  match xs st:
    case Nil{} s:
      s
    case Con{Em.Instr.op{op}, rest} Depth{d, p, ps}:
      Code.depth(rest, Opcode.depth(op, d, p, ps))
    case Con{Em.Instr.i64{_, _}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.mask{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.ctor{_, _, _}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.kind{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.lab{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.ref{_, _, _, _}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.i32{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.get{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.set{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{U32.sub(d, 1), p, Ps.inc(ps)})
    case Con{Em.Instr.tee{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.reg{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(d), p, Ps.inc(ps)))
    case Con{Em.Instr.reg_set{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{U32.sub(d, 1), p, ps})
    case Con{Em.Instr.load{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.store{_}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.load8{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.store8{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.grow{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.flat_load{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.flat_store{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.flat_grow{}, rest} Depth{d, p, ps}:
      Code.depth(rest, Depth{d, p, ps})
    case Con{Em.Instr.call{_, k}, rest} Depth{+d, p, ps}:
      Code.depth(rest, Depth.set(U32.inc(U32.sub(d, k)), p, Ps.inc(ps)))
    case Con{Em.Instr.jump{_, _}, rest} Depth{_, p, ps}:
      Code.depth(rest, Depth{0, p, ps})
    case Con{Em.Instr.goto{_}, rest} Depth{_, p, ps}:
      Code.depth(rest, Depth{0, p, ps})
    case Con{Em.Instr.if{a, b}, rest} Depth{+d, p, ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Code.depth(a, Depth{d0, p, ps})
      +s2 = Code.depth(b, Depth{d0, Depth.peak(s1), Depth.ps(s1)})
      Code.depth(rest, Depth.set(d, Depth.peak(s2), Depth.ps(s2)))
    case Con{Em.Instr.when{a}, rest} Depth{+d, p, ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Code.depth(a, Depth{d0, p, ps})
      Code.depth(rest, Depth{d0, Depth.peak(s1), Depth.ps(s1)})

# Arithmetic & opcode lowering
# ----------------------------

def Emit.bin64(+op: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_lt(b, 8),
    o1 => X.rr64(op, Slot.reg(a), Slot.reg(b), o1),
    o1 => If.out(U32.is_lt(a, 8),
      o2 => X.rr64(op, Slot.reg(a), R.r11(), Load.slot(ctx, b, R.r11(), o2)),
      o2 => Store.slot(ctx, a, R.rbx(), X.rr64(op, R.rbx(), R.r11(), Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), o2)))), o1), o)

def Emit.bin32(+op: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_lt(b, 8),
    o1 => X.rr32(op, Slot.reg(a), Slot.reg(b), o1),
    o1 => If.out(U32.is_lt(a, 8),
      o2 => X.rr32(op, Slot.reg(a), R.r11(), Load.slot(ctx, b, R.r11(), o2)),
      o2 => Store.slot(ctx, a, R.rbx(), X.rr32(op, R.rbx(), R.r11(), Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), o2)))), o1), o)

def Emit.mul64(+ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_lt(b, 8),
    o1 => X.imul64(Slot.reg(a), Slot.reg(b), o1),
    o1 => If.out(U32.is_lt(a, 8),
      o2 => X.imul64(Slot.reg(a), R.r11(), Load.slot(ctx, b, R.r11(), o2)),
      o2 => Store.slot(ctx, a, R.rbx(), X.imul64(R.rbx(), R.r11(), Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), o2)))), o1), o)

def Emit.mul32(+ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_lt(b, 8),
    o1 => X.imul32(Slot.reg(a), Slot.reg(b), o1),
    o1 => If.out(U32.is_lt(a, 8),
      o2 => X.imul32(Slot.reg(a), R.r11(), Load.slot(ctx, b, R.r11(), o2)),
      o2 => Store.slot(ctx, a, R.rbx(), X.imul32(R.rbx(), R.r11(), Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), o2)))), o1), o)

def Emit.cmp(+cc: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_lt(b, 8),
    o1 => X.setcc(cc, Slot.reg(a), X.rr64(57, Slot.reg(a), Slot.reg(b), o1)),
    o1 => If.out(U32.is_lt(a, 8),
      o2 => X.setcc(cc, Slot.reg(a), X.rr64(57, Slot.reg(a), R.r11(), Load.slot(ctx, b, R.r11(), o2))),
      o2 => Store.slot(ctx, a, R.rbx(), X.setcc(cc, R.rbx(), X.rr64(57, R.rbx(), R.r11(), Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), o2))))), o1), o)

def Emit.shift(+is64: Bool, +ext: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  If.out(U32.is_eq(d, 2),
    o1 => X.shift.sz(is64, ext, R.rax(), o1),
    o1 => Store.slot(ctx, a, R.rbx(), X.mov64(R.rcx(), R.r11(),
      X.shift.sz(is64, ext, R.rbx(), Load.slot(ctx, b, R.rcx(), Load.slot(ctx, a, R.rbx(), X.mov64(R.r11(), R.rcx(), o1)))))), o)

def Emit.div.fast(is_rem: Bool, o: Out) -> Out:
  If.out(is_rem, o1 => X.mov64(R.rax(), R.rdx(), o1), o1 => o1,
    X.div64(R.rcx(), X.rr32(49, R.rdx(), R.rdx(), Out.bytes([117, 2, 15, 11], X.rr64(133, R.rcx(), R.rcx(), o)))))

def Emit.div.slow(is_rem: Bool, +ctx: Ctx, +a: U32, b: U32, o: Out) -> Out:
  +o1 = Load.slot(ctx, a, R.rbx(), Load.slot(ctx, b, R.r11(), X.push(R.rdx(), X.push(R.rax(), o))))
  +o2 = X.div64(R.r11(), X.rr32(49, R.rdx(), R.rdx(), X.mov64(R.rax(), R.rbx(),
    Out.bytes([117, 2, 15, 11], X.rr64(133, R.r11(), R.r11(), o1)))))
  Store.slot(ctx, a, R.rbx(), X.pop(R.rax(), X.pop(R.rdx(),
    If.out(is_rem, o3 => X.mov64(R.rbx(), R.rdx(), o3), o3 => X.mov64(R.rbx(), R.rax(), o3), o2))))

def Emit.div(+is_rem: Bool, +ctx: Ctx, +d: U32, o: Out) -> Out:
  If.out(U32.is_eq(d, 2), o1 => Emit.div.fast(is_rem, o1), o1 => Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o1), o)

def Emit.select(+ctx: Ctx, +d: U32, o: Out) -> Out:
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  If.out(U32.is_lt(c, 8),
    o1 => X.cmove(Slot.reg(x), Slot.reg(y), X.rr32(133, Slot.reg(c), Slot.reg(c), o1)),
    o1 => Store.slot(ctx, x, R.rbx(), X.cmove(R.rbx(), R.r11(), Load.slot(ctx, x, R.rbx(), Load.slot(ctx, y, R.r11(),
      X.rr32(133, R.r11(), R.r11(), Load.slot(ctx, c, R.r11(), o1)))))), o)

def X.test.sz(is64: Bool, +r: U32, o: Out) -> Out:
  If.out(is64, o1 => X.rr64(133, r, r, o1), o1 => X.rr32(133, r, r, o1), o)

def Emit.eqz(+is64: Bool, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 1)
  If.out(U32.is_lt(a, 8),
    o1 => X.setcc(148, Slot.reg(a), X.test.sz(is64, Slot.reg(a), o1)),
    o1 => Store.slot(ctx, a, R.rbx(), X.setcc(148, R.rbx(), X.test.sz(is64, R.rbx(), Load.slot(ctx, a, R.rbx(), o1)))), o)

def Emit.wrap(+ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 1)
  If.out(U32.is_lt(a, 8),
    o1 => X.mov32(Slot.reg(a), Slot.reg(a), o1),
    o1 => Store.slot(ctx, a, R.r11(), X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1))), o)

def Emit.extend_s(+ctx: Ctx, +d: U32, o: Out) -> Out:
  +a = U32.sub(d, 1)
  If.out(U32.is_lt(a, 8),
    o1 => X.movsxd(Slot.reg(a), Slot.reg(a), o1),
    o1 => Store.slot(ctx, a, R.r11(), X.movsxd(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1))), o)

def Lea.rbp.rcx(+slot: U32, o: Out) -> Out:
  If.out(U32.is_lt(slot, 268435456),
    o1 => Out.u32(Neg8.lo(slot), Out.bytes([72, 141, 141], o1)),
    o1 => X.rr64(1, R.rcx(), R.r11(), X.mov64(R.rcx(), R.rbp(), X.imm64(R.r11(), Neg8.lo(slot), Neg8.hi(slot), o1))), o)

def Copy.args.over(+k: U32, +base: U32, +ctx: Ctx, o: Out) -> Out:
  If.out(U32.is_lt(8, k),
    o1 => Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
      Out.u32(U32.sub(k, 8), Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187],
        Lea.rbp.rcx(Spill.slot(ctx, U32.add(base, 8)), Out.bytes([81, 82], o1))))),
    o1 => o1, o)

def Shift.args(n: Nat, +i: U32, +base: U32, +ctx: Ctx, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+p:
      Shift.args(p, U32.inc(i), base, ctx, Load.slot(ctx, U32.add(base, i), Slot.reg(i), o))

def Save.regs(n: Nat, +i: U32, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+p:
      Save.regs(p, U32.inc(i), X.push(Slot.reg(i), o))

def Restore.regs(n: Nat, +i: U32, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+p:
      +j = U32.sub(i, 1)
      Restore.regs(p, j, X.pop(Slot.reg(j), o))

def Pad.push(odd: Bool, o: Out) -> Out:
  If.out(odd, o1 => Out.bytes([72, 131, 236, 8], o1), o1 => o1, o)

def Pad.pop(odd: Bool, o: Out) -> Out:
  If.out(odd, o1 => Out.bytes([72, 131, 196, 8], o1), o1 => o1, o)

def Emit.call.slow(u: U32, +k: U32, +base: U32, +ctx: Ctx, o: Out) -> Out:
  +save_n = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(save_n, 1), 1)
  Store.slot(ctx, base, R.rbx(),
    Restore.regs(U32.to_nat(save_n), save_n, Pad.pop(odd, X.mov64(R.rbx(), R.rax(),
      Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], X.imm32(R.r11(), u,
        Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx,
          Copy.args.over(k, base, ctx, Pad.push(odd, Save.regs(U32.to_nat(save_n), 0, o))))))))))

def Emit.call(+u: U32, +k: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +base = U32.sub(d, k)
  If.out(U32.is_zero(base),
    o1 => Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], X.imm32(R.r11(), u, Copy.args.over(k, 0, ctx, o1))),
    o1 => Emit.call.slow(u, k, base, ctx, o1), o)

def Emit.jump.fn(f: Nt.Fn, o: Out) -> Out:
  match f:
    case Nt.Fn.rt{u}:
      X.imm32(R.r11(), U32.from_nat(u), o)
    case Nt.Fn.def{+s, name, u}:
      Out.def(s, name, p => Part.fn{s, p, u}, Out.bytes([65, 187], o))

def Shift.if(+base: U32, +k: U32, +ctx: Ctx, o: Out) -> Out:
  If.out(U32.is_zero(base), o1 => o1, o1 => Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1), o)

def Emit.jump(f: Nt.Fn, +k: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +base = U32.sub(d, k)
  Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30],
    Emit.jump.fn(f, Shift.if(base, k, ctx, Copy.args.over(k, base, ctx, o))))

def Emit.goto(+t: U32, +ctx: Ctx, +d: U32, o: Out) -> Out:
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
    Out.u32(t, Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
      Shift.if(base, k, ctx,
        X.mov32(R.r11(), R.r11(), Load.slot(ctx, U32.sub(d, 1), R.r11(),
          Copy.args.over(k, base, ctx, o)))))))

def Emit.mask(m: Em.Mask, dst: U32, o: Out) -> Out:
  match m:
    case Em.Mask.none{}:
      X.imm64(dst, 4294967295, 4294967295, o)
    case Em.Mask.aligned{}:
      X.imm64(dst, 4294967288, 4294967295, o)
    case Em.Mask.high{}:
      X.imm64(dst, 0, 4294967295, o)
    case Em.Mask.no_data{}:
      X.imm64(dst, 0, 4294967279, o)

def Emit.op(op: Em.Opcode, +ctx: Ctx, +d: U32, o: Out) -> Out:
  match op:
    case Em.Opcode.unreachable{}:
      X.ud2(o)
    case Em.Opcode.return{}:
      X.epilogue(Load.slot(ctx, U32.sub(d, 1), R.rax(), o))
    case Em.Opcode.select{}:
      Emit.select(ctx, d, o)
    case Em.Opcode.add{}:
      Emit.bin64(1, ctx, d, o)
    case Em.Opcode.sub{}:
      Emit.bin64(41, ctx, d, o)
    case Em.Opcode.mul{}:
      Emit.mul64(ctx, d, o)
    case Em.Opcode.div{}:
      Emit.div(False{}, ctx, d, o)
    case Em.Opcode.rem{}:
      Emit.div(True{}, ctx, d, o)
    case Em.Opcode.and{}:
      Emit.bin64(33, ctx, d, o)
    case Em.Opcode.or{}:
      Emit.bin64(9, ctx, d, o)
    case Em.Opcode.xor{}:
      Emit.bin64(49, ctx, d, o)
    case Em.Opcode.shl{}:
      Emit.shift(True{}, 4, ctx, d, o)
    case Em.Opcode.shr{}:
      Emit.shift(True{}, 5, ctx, d, o)
    case Em.Opcode.eq{}:
      Emit.cmp(148, ctx, d, o)
    case Em.Opcode.lt{}:
      Emit.cmp(146, ctx, d, o)
    case Em.Opcode.ge{}:
      Emit.cmp(147, ctx, d, o)
    case Em.Opcode.ge_s{}:
      Emit.cmp(157, ctx, d, o)
    case Em.Opcode.eqz{}:
      Emit.eqz(True{}, ctx, d, o)
    case Em.Opcode.add32{}:
      Emit.bin32(1, ctx, d, o)
    case Em.Opcode.sub32{}:
      Emit.bin32(41, ctx, d, o)
    case Em.Opcode.mul32{}:
      Emit.mul32(ctx, d, o)
    case Em.Opcode.and32{}:
      Emit.bin32(33, ctx, d, o)
    case Em.Opcode.or32{}:
      Emit.bin32(9, ctx, d, o)
    case Em.Opcode.shl32{}:
      Emit.shift(False{}, 4, ctx, d, o)
    case Em.Opcode.shr32{}:
      Emit.shift(False{}, 5, ctx, d, o)
    case Em.Opcode.eqz32{}:
      Emit.eqz(False{}, ctx, d, o)
    case Em.Opcode.wrap{}:
      Emit.wrap(ctx, d, o)
    case Em.Opcode.extend{}:
      Emit.wrap(ctx, d, o)
    case Em.Opcode.extend_s{}:
      Emit.extend_s(ctx, d, o)

def Op.next_d(op: Em.Opcode, +d: U32) -> U32:
  match op:
    case Em.Opcode.unreachable{}:
      0
    case Em.Opcode.return{}:
      0
    case Em.Opcode.select{}:
      U32.sub(d, 2)
    case Em.Opcode.eqz{}:
      d
    case Em.Opcode.eqz32{}:
      d
    case Em.Opcode.wrap{}:
      d
    case Em.Opcode.extend{}:
      d
    case Em.Opcode.extend_s{}:
      d
    case _:
      U32.sub(d, 1)

def Store.local(+ctx: Ctx, +a: U32, +i: U32, o: Out) -> Out:
  If.out(U32.is_lt(a, 8),
    o1 => X.store_rbp(Slot.reg(a), Local.slot(i), o1),
    o1 => X.store_rbp(R.r11(), Local.slot(i), Load.slot(ctx, a, R.r11(), o1)), o)

def Store.reg(+ctx: Ctx, +a: U32, +i: U32, o: Out) -> Out:
  If.out(U32.is_lt(a, 8),
    o1 => X.store_base(R.r15(), U32.shln(i, 3n), Slot.reg(a), o1),
    o1 => X.store_base(R.r15(), U32.shln(i, 3n), R.r11(), Load.slot(ctx, a, R.r11(), o1)), o)

def Nat.hi32(x: Nat) -> U32:
  U32.from_nat(Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n))

def Jmp.short(+off: Nat) -> Bool:
  Bool.and(U32.is_eq(Nat.hi32(off), 0), U32.is_lt(U32.from_nat(off), 2147483648))

def Out.jmp(+off: Nat, o: Out) -> Out:
  If.out(Jmp.short(off),
    o1 => Out.u32(U32.from_nat(off), Out.byte(233, o1)),
    o1 => Out.bytes([73, 1, 219, 65, 255, 227], X.imm64(R.rbx(), U32.from_nat(off), Nat.hi32(off), Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))), o)

def Out.je(+off: Nat, o: Out) -> Out:
  If.out(Jmp.short(off),
    o1 => Out.u32(U32.from_nat(off), Out.bytes([15, 132], o1)),
    o1 => Out.bytes([73, 1, 219, 65, 255, 227], X.imm64(R.rbx(), U32.from_nat(off), Nat.hi32(off), Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))), o)

def Jmp.len(off: Nat) -> Nat:
  Bool.pick(Nat, Jmp.short(off), 5n, 23n)

# Helpers for branches (preserving linear Out)
def Out.if.join(o_t: Out, oa: Out, ob: Out) -> Out:
  match oa ob:
    case Out{na, wa, psa, +sa, ta} Out{nb, wb, psb, +sb, tb}:
      +o1 = Out.je(Nat.add(sa, Jmp.len(sb)), o_t)
      +o2 = Out.cat(o1, Out{na, wa, psa, sa, ta})
      +o3 = Out.jmp(sb, o2)
      Out.cat(o3, Out{nb, wb, psb, sb, tb})

def Out.when.join(o_t: Out, oa: Out) -> Out:
  match oa:
    case Out{na, wa, psa, +sa, ta}:
      +o1 = Out.je(sa, o_t)
      Out.cat(o1, Out{na, wa, psa, sa, ta})

# Instruction stream lowering
# ---------------------------

def Emit.load(+off: U32, +ctx: Ctx, +a: U32, o: Out) -> Out:
  If.out(U32.is_lt(off, 2147483648),
    o1 => Store.slot(ctx, a, R.r11(), X.load_idx(R.r11(), R.r12(), R.r11(), off, X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1)))),
    o1 => Store.slot(ctx, a, R.r11(), X.load_idx(R.r11(), R.r12(), R.r11(), 0, X.rr64(1, R.r11(), R.rbx(), X.imm32(R.rbx(), off, X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1)))))), o)

def Emit.store(+off: U32, +ctx: Ctx, +a: U32, +b: U32, o: Out) -> Out:
  If.out(U32.is_lt(off, 2147483648),
    o1 => X.store_idx(R.r12(), R.r11(), off, R.rbx(), Load.slot(ctx, b, R.rbx(), X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1)))),
    o1 => X.store_idx(R.r12(), R.r11(), 0, R.rbx(), Load.slot(ctx, b, R.rbx(), X.rr64(1, R.r11(), R.rbx(), X.imm32(R.rbx(), off, X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o1)))))), o)

def Out.code(xs: List<&2, Em.Instr>, +ctx: Ctx, +d: U32, o: Out) -> Out:
  match xs:
    case Nil{}:
      o
    case Con{Em.Instr.op{+op}, rest}:
      Out.code(rest, ctx, Op.next_d(op, d), Emit.op(op, ctx, d, o))
    case Con{Em.Instr.i64{hi, lo}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, r => o1 => X.imm(r, hi, lo, o1), o))
    case Con{Em.Instr.mask{m}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, r => o1 => Emit.mask(m, r, o1), o))
    case Con{Em.Instr.i32{x}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, r => o1 => X.imm32(r, x, o1), o))
    case Con{Em.Instr.ctor{k, flags, lo}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, +r => o1 =>
        Out.label(k, p => Part.ctor{p, flags, lo}, Out.byte(U32.add(184, Reg.lo(r)), Out.byte(Rex(1, 0, 0, Reg.hi(r)), o1))), o))
    case Con{Em.Instr.kind{k}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, +r => o1 =>
        Out.label(k, p => Part.kind{p}, Out.byte(U32.add(184, Reg.lo(r)), Rex.opt(0, 0, Reg.hi(r), o1))), o))
    case Con{Em.Instr.lab{k}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, +r => o1 =>
        Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()),
          Out.label(k, p => Part.kind{p}, Out.byte(U32.add(184, Reg.lo(r)), Out.byte(Rex(1, 0, 0, Reg.hi(r)), o1)))), o))
    case Con{Em.Instr.ref{hi, +s, k, u}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, +r => o1 =>
        Out.u32(hi, Out.def(s, k, p => Part.fn{s, p, u}, Out.byte(U32.add(184, Reg.lo(r)), Out.byte(Rex(1, 0, 0, Reg.hi(r)), o1)))), o))
    case Con{Em.Instr.get{i}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, r => o1 => X.load_rbp(r, Local.slot(i), o1), o))
    case Con{Em.Instr.set{i}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, a, Store.local(ctx, a, i, o))
    case Con{Em.Instr.tee{i}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Store.local(ctx, a, i, o))
    case Con{Em.Instr.reg{i}, rest}:
      Out.code(rest, ctx, U32.inc(d), Push.with(ctx, d, r => o1 => X.load_base(r, R.r15(), U32.shln(i, 3n), o1), o))
    case Con{Em.Instr.reg_set{i}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, a, Store.reg(ctx, a, i, o))
    case Con{Em.Instr.load{off}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Emit.load(off, ctx, a, o))
    case Con{Em.Instr.store{off}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Out.code(rest, ctx, a, Emit.store(off, ctx, a, b, o))
    case Con{Em.Instr.load8{}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Store.slot(ctx, a, R.r11(), X.load8_r11(X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o)))))
    case Con{Em.Instr.store8{}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Out.code(rest, ctx, a, X.store8_r11_bl(Load.slot(ctx, b, R.rbx(), X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o)))))
    case Con{Em.Instr.grow{}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Store.slot(ctx, a, R.rbx(), Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Load.slot(ctx, a, R.rbx(), o))))
    case Con{Em.Instr.flat_load{}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Store.slot(ctx, a, R.r11(), X.load_idx(R.r11(), R.r13(), R.r11(), 0, X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o)))))
    case Con{Em.Instr.flat_store{}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Out.code(rest, ctx, a, X.store_idx(R.r13(), R.r11(), 0, R.rbx(), Load.slot(ctx, b, R.rbx(), X.mov32(R.r11(), R.r11(), Load.slot(ctx, a, R.r11(), o)))))
    case Con{Em.Instr.flat_grow{}, rest}:
      +a = U32.sub(d, 1)
      Out.code(rest, ctx, d, Store.slot(ctx, a, R.rbx(), Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Load.slot(ctx, a, R.rbx(), o))))
    case Con{Em.Instr.call{u, +k}, rest}:
      Out.code(rest, ctx, U32.inc(U32.sub(d, k)), Emit.call(u, k, ctx, d, o))
    case Con{Em.Instr.jump{f, k}, rest}:
      Out.code(rest, ctx, 0, Emit.jump(f, k, ctx, d, o))
    case Con{Em.Instr.goto{t}, rest}:
      Out.code(rest, ctx, 0, Emit.goto(t, ctx, d, o))
    case Con{Em.Instr.if{a, b}, rest}:
      +d0 = U32.sub(d, 1)
      +o_t = X.rr32(133, R.r11(), R.r11(), Load.slot(ctx, d0, R.r11(), o))
      +oa = Out.code(a, ctx, d0, Out{0n, 0, Seq.nil{}, 0n, Out.tables(o_t)})
      +ob = Out.code(b, ctx, d0, Out{0n, 0, Seq.nil{}, 0n, Out.tables(oa)})
      Out.code(rest, ctx, d, Out.if.join(o_t, oa, ob))
    case Con{Em.Instr.when{a}, rest}:
      +d0 = U32.sub(d, 1)
      +o_t = X.rr32(133, R.r11(), R.r11(), Load.slot(ctx, d0, R.r11(), o))
      +oa = Out.code(a, ctx, d0, Out{0n, 0, Seq.nil{}, 0n, Out.tables(o_t)})
      Out.code(rest, ctx, d0, Out.when.join(o_t, oa))

# Prologue: save rbp, allocate 16B-aligned frame, spill incoming params 0..p-1 into locals
def Prologue.regs(n: Nat, +i: U32, o: Out) -> Out:
  match n:
    case 0n:
      o
    case 1n+q:
      Prologue.regs(q, U32.inc(i), X.store_base(R.rbp(), Neg8.lo(Local.slot(i)), Slot.reg(i), o))

def Prologue.over(+p: U32, o: Out) -> Out:
  If.out(U32.is_lt(8, p),
    o1 => Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
      Out.u32(U32.sub(p, 8), Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))),
    o1 => o1, o)

def Frame.sub(+slots: U32, o: Out) -> Out:
  If.out(U32.is_lt(slots, 268435456),
    o1 => Out.u32(U32.shln(slots, 3n), Out.bytes([72, 129, 236], o1)),
    o1 => Out.bytes([76, 41, 220], X.imm64(R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o1)), o)

def Out.prologue(+p: U32, ctx: Ctx, o: Out) -> Out:
  Prologue.over(p, Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, Frame.sub(Frame.slots(ctx), Out.bytes([85, 72, 137, 229], o))))

# Objects
# -------

type Body is Data:
  Body{t: U32, size: Nat, ps: List<&2, Part>}

type Obj is Data:
  Obj{n: Nat, size: Nat, bs: List<&2, Body>, t: Tables}

def Obj.empty() -> Obj:
  Obj{0n, 0n, Nil{}, Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}}

def Byte.put(b: U32, r: List<&2, U32>) -> List<&2, U32>:
  Con{b, r}

def Uleb.size(x: Nat) -> Nat:
  List.length(&2, U32, Lb.Leb.unsigned(~U32, ~Byte.put, U32.from_nat(x), Nil{}))

def Locals.total(+p: U32, ls: Maybe<&2, U32>) -> U32:
  match ls:
    case None{}:
      p
    case Some{extra}:
      U32.add(p, extra)

def Spills.of(+peak: U32) -> U32:
  If.u32(U32.is_lt(8, peak), u => U32.sub(peak, 8), u => 0)

def Obj.with(o: Out, t: U32, n: Nat, size: Nat, bs: List<&2, Body>) -> Obj:
  match o:
    case Out{i, w, ps, +m, tb}:
      Obj{1n+n, Nat.add(Nat.add(16n, m), size), Con{Body{t, m, Seq.flat(Wait.seq(i, w, ps), Nil{})}, bs}, tb}

def Obj.add(b: Em.Body, o: Obj) -> Obj:
  match b o:
    case Em.Body{+t, ls, +xs} Obj{n, size, bs, tb}:
      +p = Body.arity(t)
      +m = Locals.total(p, ls)
      +st = Code.depth(xs, Depth{0, 0, 0})
      +ctx: Ctx = Ctx{m, Spills.of(Depth.peak(st))}
      +t_out = If.u32(U32.is_lt(Depth.ps(st), 2147483648), u => t, u => 4294967295)
      Obj.with(X.epilogue(Out.code(xs, ctx, 0, Out.prologue(p, ctx, Out{0n, 0, Seq.nil{}, 0n, tb}))), t_out, n, size, bs)

def Obj.funs(fs: List<&2, Nt.Fun>, o: Obj) -> Obj:
  match fs:
    case Nil{}:
      o
    case Con{f, rest}:
      Obj.funs(rest, Obj.add(Em.Fun.put(f), o))

def Obj.of(fs: List<&2, Nt.Fun>) -> Obj:
  Obj.funs(fs, Obj.empty())

# Numbers
# -------

type Fns is Data:
  Fns.none{}
  Fns.node{n: U32, lo: Fns, hi: Fns}

def Fns.if(here: Bool, zero: Bool, n: U32, lo: Unit -> U32, hi: Unit -> U32) -> U32:
  match here zero:
    case True{} _:
      n
    case False{} True{}:
      lo(Unit{})
    case False{} False{}:
      hi(Unit{})

def Fns.go(t: Fns, +x: U32) -> U32:
  match t:
    case Fns.none{}:
      0
    case Fns.node{n, lo, hi}:
      Fns.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), n, y => Fns.go(lo, U32.shr(x)), y => Fns.go(hi, U32.shr(x)))

def Fns.at(t: Fns, u: Nat) -> U32:
  Fns.go(t, U32.inc(U32.from_nat(u)))

type Row<-A: Data> is Data:
  Row.none{}
  Row.node{x: A, lo: Row<A>, hi: Row<A>}

def Row.at(-A: Data, p: Place, r: Row<A>, d: A) -> A:
  match p r:
    case Place.here{} Row.node{x, _, _}:
      x
    case Place.lo{q} Row.node{_, lo, _}:
      Row.at(A, q, lo, d)
    case Place.hi{q} Row.node{_, _, hi}:
      Row.at(A, q, hi, d)
    case _ _:
      d

type Rows is Data:
  Rows{ls: Row<U32>, cs: Row<Fns>, vs: Row<Fns>, ts: Row<Fns>}

def Rows.side(s: Nt.Side, r: Rows) -> Row<Fns>:
  match s r:
    case Nt.Side.call{} Rows{_, cs, _, _}:
      cs
    case Nt.Side.value{} Rows{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Rows{_, _, _, ts}:
      ts

def Rows.fn(s: Nt.Side, p: Place, u: Nat, r: Rows) -> U32:
  Fns.at(Row.at(Fns, p, Rows.side(s, r), Fns.none{}), u)

def Rows.kind(p: Place, r: Rows) -> U32:
  match r:
    case Rows{ls, _, _, _}:
      Row.at(U32, p, ls, 0)

# Bytes of functions
# ------------------

def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(U32.shrn(w, 24n), r))))

def Parts.bytes(ps: List<&2, Part>, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part.four{w}, rest}:
      Parts.bytes(rest, t, Four(w, r))
    case Con{Part.byte{b}, rest}:
      Parts.bytes(rest, t, By.Put(b, r))
    case Con{Part.fn{s, p, u}, rest}:
      Parts.bytes(rest, t, Four(Rows.fn(s, p, u, t), r))
    case Con{Part.kind{p}, rest}:
      Parts.bytes(rest, t, Four(Rows.kind(p, t), r))
    case Con{Part.ctor{p, flags, lo}, rest}:
      Parts.bytes(rest, t, Four(lo, Four(Em.Hi(Rows.kind(p, t), flags), r)))

# Each function piece is [u64 code_size, u32 arity, u32 0, code_bytes...]
def Body.bytes(b: Body, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case Body{ty, +size, ps}:
      Four(U32.from_nat(size), Four(Nat.hi32(size), Four(ty, Four(0, Parts.bytes(ps, t, r)))))

def Body.room(b: Body) -> Nat:
  match b:
    case Body{_, size, _}:
      Nat.add(16n, size)

# Free slot filler: 2-byte ud2 (0F 0B) with arity = 0 (total 18 bytes)
def Body.filler() -> Body:
  Body{0, 2n, [Part.byte{11}, Part.byte{15}]}

# Homes
# -----

def Table.homes(+s: Nt.Side, t: Nm.Trie<Place>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{Nt.Home.def{s, k}, Table.homes(s, lo, Table.homes(s, hi, r))}

def Obj.homes(o: Obj, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match o:
    case Obj{_, _, _, Tables{_, cs, vs, ts}}:
      Table.homes(Nt.Side.call{}, cs, Table.homes(Nt.Side.value{}, vs, Table.homes(Nt.Side.tree{}, ts, r)))
