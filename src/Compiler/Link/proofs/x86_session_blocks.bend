# Link: concrete X86 step proofs for Stub.session (0x4002f5..0x4003fd)
# =====================================================================
#
# Proves exact XSt.Steps transitions for the 3 instruction blocks of Stub.session:
# 1. session.read_hdr (0x4002f5 -> 0x40035b, 27 steps): reads 4-byte length header
#    from Frame.encode(i), saves length at [Stack.rsp - 8], sets rax=len, r11=0x170.
# 2. session.after_alloc (0x40035f -> exit_1 OOM / 0x4003b0 Rt.run): pops r8,
#    checks rax == -1, reads payload bytes into [r12 + r9] (0 or 1 syscall), sets
#    rax=r9, rcx=r8, r11=0x180.
# 3. session.after_run (0x4003b4 -> exit_rbx / write_all hdr + payload / exit_0 /
#    yield / exit_1 / jmp 0x4002f5): handles status dispatch and framed stdout I/O.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/decode.bend as XD
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X8
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as A
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_sim.bend as Sm
import ./x86_start.bend as XS0
import ./x86_stub.bend as Stb

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 0. Small word, list, and Stub.session byte-splitting helpers
# ---------------------------------------------------------------------------

def P2.fst(~A: Data, ~B: Data, p: A & B) -> A:
  match p:
    case (a, _): a

def P2.snd(~A: Data, ~B: Data, p: A & B) -> B:
  match p:
    case (_, b): b

def exit_res.prepend(+k1: Nat, +k2: Nat, +s0: XE.State, +s1: XE.State, +code: Word(64n), +sout: Bs(), +mode: XE.Mode,
  +h1: XSt.Steps(k1, s0, s1), ex: XS0.ExitRes(k2, s1, code, sout, mode)) -> XS0.ExitRes(Nat.add(k1, k2), s0, code, sout, mode):
  match ex:
    case (+q_ex, (+hst_ex, hes_ex)):
      (q_ex, (XSt.steps.trans(k1, k2, s0, s1, q_ex, h1, hst_ex), hes_ex))

def Env.batch(e: Mc.Env) -> Maybe<&2, Word(64n)>:
  match e:
    case Mc.Env{_, _, _, _, batch, _, _, _, _, _, _, _, _, _, _}: batch

def Env.stdin(e: Mc.Env) -> Bs():
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, sin, _, _}: sin

def Env.stdout(e: Mc.Env) -> Bs():
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, sout, _}: sout

def Env.mode(e: Mc.Env) -> XE.Mode:
  match e:
    case Mc.Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, mode}: mode

def OfBytes4Eq(bs: Bs(), w: Word(32n)) -> Data:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}:
      {XW.U64.of_bytes4(b0, b1, b2, b3) == w : Word(32n)}
    case _:
      Unit

def word_cat_split.of(+n: Nat, +m: Nat, +bit: Bool, p: Word(n) & Word(m), +t: Word(Nat.add(n, m)),
  ih: {Sd.Word.cat(n, m, P2.fst(~Word(n), ~Word(m), p), P2.snd(~Word(n), ~Word(m), p)) == t : Word(Nat.add(n, m))}) ->
  {Sd.Word.cat(1n+n, m, WCon{bit, P2.fst(~Word(n), ~Word(m), p)}, P2.snd(~Word(n), ~Word(m), p)) == WCon{bit, t} : Word(1n+Nat.add(n, m))}:
  match p ih:
    case (+a, +b) ih0:
      W.con.eq(Nat.add(n, m), bit, Sd.Word.cat(n, m, a, b), t, ih0)

def word_cat_split(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, P2.fst(~Word(n), ~Word(m), Sd.Word.split(n, m, w)), P2.snd(~Word(n), ~Word(m), Sd.Word.split(n, m, w))) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n _: {==}
    case 1n++p WCon{bit, +t}:
      word_cat_split.of(p, m, bit, Sd.Word.split(p, m, t), t, word_cat_split(p, m, t))

def of_bytes4.p2(p: Word(8n) & Word(8n), +w: Word(32n), +b0: Word(8n), +b1: Word(8n), +r1: Word(24n), +r2: Word(16n),
  e4: {Sd.Word.cat(8n, 24n, b0, r1) == w : Word(32n)},
  e3: {Sd.Word.cat(8n, 16n, b1, r2) == r1 : Word(24n)},
  e2: {Sd.Word.cat(8n, 8n, P2.fst(~Word(8n), ~Word(8n), p), P2.snd(~Word(8n), ~Word(8n), p)) == r2 : Word(16n)}) ->
  OfBytes4Eq(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, w):
  match p e2:
    case (+b2, +b3) e20:
      Equal.trans(Word(32n), Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
        Sd.Word.cat(8n, 24n, b0, r1), w,
        Equal.cong(Word(24n), Word(32n), z => Sd.Word.cat(8n, 24n, b0, z),
          Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)), r1,
          Equal.trans(Word(24n), Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)),
            Sd.Word.cat(8n, 16n, b1, r2), r1,
            Equal.cong(Word(16n), Word(24n), z => Sd.Word.cat(8n, 16n, b1, z),
              Sd.Word.cat(8n, 8n, b2, b3), r2, e20), e3)), e4)

def of_bytes4.p3(p: Word(8n) & Word(16n), +w: Word(32n), +b0: Word(8n), +r1: Word(24n),
  e4: {Sd.Word.cat(8n, 24n, b0, r1) == w : Word(32n)},
  e3: {Sd.Word.cat(8n, 16n, P2.fst(~Word(8n), ~Word(16n), p), P2.snd(~Word(8n), ~Word(16n), p)) == r1 : Word(24n)}) ->
  OfBytes4Eq(Con{b0, XW.U64.to_bytes3(p)}, w):
  match p e3:
    case (+b1, +r2) e30:
      of_bytes4.p2(Sd.Word.split(8n, 8n, r2), w, b0, b1, r1, r2, e4, e30, word_cat_split(8n, 8n, r2))

def of_bytes4.p4(p: Word(8n) & Word(24n), +w: Word(32n),
  e4: {Sd.Word.cat(8n, 24n, P2.fst(~Word(8n), ~Word(24n), p), P2.snd(~Word(8n), ~Word(24n), p)) == w : Word(32n)}) ->
  OfBytes4Eq(XW.U64.to_bytes4.of(p), w):
  match p e4:
    case (+b0, +r1) e40:
      of_bytes4.p3(Sd.Word.split(8n, 16n, r1), w, b0, r1, e40, word_cat_split(8n, 16n, r1))

def of_bytes4.to_bytes4(+w: Word(32n)) -> OfBytes4Eq(XW.U64.to_bytes4(w), w):
  of_bytes4.p4(Sd.Word.split(8n, 24n, w), w, word_cat_split(8n, 24n, w))

def lo32.from_nat(+n: Nat) -> {XW.U64.lo32(XW.U64.from_nat(n)) == H.bits(U32.from_nat(n)) : Word(32n)}:
  +e1: {XW.U64.lo32(N.from(64n, n)) == N.from(32n, n) : Word(32n)} = N.low(n, 32n, 32n)
  +e2: {H.bits(U32.from_nat(n)) == N.from(32n, n) : Word(32n)} =
    Equal.cong(U32, Word(32n), u => H.bits(u), U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n))
  Equal.trans(Word(32n), XW.U64.lo32(XW.U64.from_nat(n)), N.from(32n, n), H.bits(U32.from_nat(n)), e1,
    Equal.sym(Word(32n), H.bits(U32.from_nat(n)), N.from(32n, n), e2))

def pad_bits_u32(u: U32) -> {Sd.Word.pad(32n, 32n, H.bits(u)) == H.W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}: W.pad.cat(32n, 32n, w)

def list.take_self(~A: Data, xs: List<&2, A>) -> {List.take(&2, A, xs, List.length(&2, A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.take(&2, A, rest, List.length(&2, A, rest)), rest, list.take_self(~A, rest))

def list.drop_self(~A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, List.length(&2, A, xs)) == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{_, rest}: list.drop_self(~A, rest)

def list.take_app4(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), xs: Bs()) ->
  {List.take(&2, Word(8n), Con{b0, Con{b1, Con{b2, Con{b3, xs}}}}, 4n) == [b0, b1, b2, b3] : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def list.drop_app4(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), xs: Bs()) ->
  {List.drop(&2, Word(8n), Con{b0, Con{b1, Con{b2, Con{b3, xs}}}}, 4n) == xs : Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def u64_from_nat.of_u32(+k: Nat, hfit: {N.fits(32n, k) == True{} : Bool}) ->
  {XW.U64.from_nat(k) == H.W64(0, U32.from_nat(k)) : Word(64n)}:
  +ek: {U32.to_nat(U32.from_nat(k)) == k : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.from_nat(k)), N.to(32n, N.from(32n, k)), k,
      Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)),
      N.fits.eq(32n, k, hfit))
  Equal.trans(Word(64n), N.from(64n, k), N.from(64n, U32.to_nat(U32.from_nat(k))), H.W64(0, U32.from_nat(k)),
    Equal.cong(Nat, Word(64n), z => N.from(64n, z), k, U32.to_nat(U32.from_nat(k)), Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, ek)),
    Stb.u32_to_n64(U32.from_nat(k)))

def w64_to_nat.zero_hi(u: U32) -> {Word.to_nat(64n, H.W64(0, u)) == U32.to_nat(u) : Nat}:
  match u:
    case U32{+w}:
      %W.pad.cat(32n, 32n, w) : {Word.to_nat(64n, _) == Word.to_nat(32n, w) : Nat}
      N.to.pad(32n, 32n, w)

def u64_add_zero_l(+a: Word(64n)) -> {Word.add(64n, XW.U64.zero(), a) == a : Word(64n)}:
  N.zero.add(64n, a)

def w64_lt_neg4095(u: U32) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, H.W64(0, u), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, H.W64(0, u), XW.U64.sext32(H.bits(4294963201))))) == False{} : Bool}:
  match u:
    case U32{+w}:
      +a = H.W64(0, U32{w})
      +b = XW.U64.sext32(H.bits(4294963201))
      +ec: {Word.cmp(64n, a, b) == LT{} : Cmp} =
        Equal.trans(Cmp, Word.cmp(64n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.cat(32n, 32n, H.bits(4294963201), W.ones(32n))),
          W.seq(Word.cmp(32n, Word.zero(32n), W.ones(32n)), Word.cmp(32n, w, H.bits(4294963201))),
          LT{},
          W.cmp.cat(32n, 32n, w, H.bits(4294963201), Word.zero(32n), W.ones(32n)), {==})
      Equal.trans(Bool,
        XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))),
        Cmp.is_ge(Word.cmp(64n, a, b)),
        False{},
        Op.cmp.ge_u(a, b),
        Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, a, b), LT{}, ec))

def u64_cmp_zero_lt(+u: U32, hne: {U32.is_eq(u, 0) == False{} : Bool}) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, XW.U64.zero(), H.W64(0, u), Word.sub(64n, XW.U64.zero(), H.W64(0, u)))) == False{} : Bool}:
  +a = XW.U64.zero()
  +b = H.W64(0, u)
  Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))),
    Cmp.is_ge(Word.cmp(64n, a, b)), False{},
    Op.cmp.ge_u(a, b),
    Op.cmp.zero.ge_false(64n, b, XS0.is_zero.w64_lo(u, hne)))

def u64_cmp_self_ae(+a: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, a, a, Word.sub(64n, a, a))) == True{} : Bool}:
  Equal.trans(Bool, XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, a, a, Word.sub(64n, a, a))),
    Cmp.is_ge(Word.cmp(64n, a, a)), True{},
    Op.cmp.ge_u(a, a),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, a, a), EQ{}, W.cmp.same(64n, a)))

def u64_cmp_eq_bool(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == XW.U64.eq(a, b) : Bool}:
  Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))),
    Sd.Word.is_zero(64n, Word.sub(64n, a, b)), XW.U64.eq(a, b),
    X.cond.e.sub(64n, a, b), Op.cmp.eq(64n, a, b))

def u64_cmp_ne_bool(+a: Word(64n), +b: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.ne{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))) == Bool.not(XW.U64.eq(a, b)) : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), XW.Cond.holds(XW.Cond.e{}, XW.Flags.sub(64n, a, b, Word.sub(64n, a, b))), XW.U64.eq(a, b), u64_cmp_eq_bool(a, b))

def u64_test_e_bool(+a: Word(64n)) ->
  {XW.Cond.holds(XW.Cond.e{}, XW.Flags.logic(64n, Word.and(64n, a, a))) == XW.U64.eq(a, XW.U64.zero()) : Bool}:
  Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, XW.Flags.logic(64n, Word.and(64n, a, a))),
    Sd.Word.is_zero(64n, a), XW.U64.eq(a, XW.U64.zero()),
    X.cond.e.test(64n, a),
    (%W.sbc.zero(64n, a) : {Sd.Word.is_zero(64n, _) == XW.U64.eq(a, XW.U64.zero()) : Bool}; Op.cmp.eq(64n, a, XW.U64.zero())))

def u64_eq_neg1_of_hi0(lo: U32) -> {XW.U64.eq(H.W64(0, lo), XW.U64.sext8(Sd.Byte.from_u32(255))) == False{} : Bool}:
  match lo:
    case U32{+w}:
      +ec: {Word.cmp(64n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.cat(32n, 32n, W.ones(32n), W.ones(32n))) == LT{} : Cmp} =
        Equal.trans(Cmp, Word.cmp(64n, Sd.Word.cat(32n, 32n, w, Word.zero(32n)), Sd.Word.cat(32n, 32n, W.ones(32n), W.ones(32n))),
          W.seq(Word.cmp(32n, Word.zero(32n), W.ones(32n)), Word.cmp(32n, w, W.ones(32n))),
          LT{},
          W.cmp.cat(32n, 32n, w, W.ones(32n), Word.zero(32n), W.ones(32n)), {==})
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, H.W64(0, U32{w}), XW.U64.sext8(Sd.Byte.from_u32(255))), LT{}, ec)

def u64_zext32_lo(hi: U32, lo: U32) -> {XW.U64.zext32(H.W64(hi, lo)) == H.W64(0, lo) : Word(64n)}:
  match hi lo:
    case U32{+wh} U32{+wl}:
      Equal.trans(Word(64n), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, W.cat(32n, 32n, wl, wh))),
        Sd.Word.pad(32n, 32n, wl), H.W64(0, U32{wl}),
        Equal.cong(Word(32n), Word(64n), z => Sd.Word.pad(32n, 32n, z), Sd.Word.low(32n, 32n, W.cat(32n, 32n, wl, wh)), wl, W.low.cat(32n, 32n, wl, wh)),
        W.pad.cat(32n, 32n, wl))

def add_heap_lo(+lo: U32) -> {Word.add(64n, St.Heap.va(), H.W64(0, lo)) == H.W64(512, lo) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, St.Heap.va(), H.W64(0, lo)),
    H.W64(U32.add(512, St.Hi(H.W64(0, lo))), St.Lo(H.W64(0, lo))), H.W64(512, lo),
    XMm.add.base_zero(512, H.W64(0, lo)),
    (%Equal.sym(U32, St.Hi(H.W64(0, lo)), 0, H.hi.of(0, lo)) : {H.W64(U32.add(512, _), St.Lo(H.W64(0, lo))) == H.W64(512, lo) : Word(64n)};
     %Equal.sym(U32, St.Lo(H.W64(0, lo)), lo, H.lo.of(0, lo)) : {H.W64(512, _) == H.W64(512, lo) : Word(64n)}; {==}))

def add_lo_heap(+lo: U32) -> {Word.add(64n, H.W64(0, lo), St.Heap.va()) == H.W64(512, lo) : Word(64n)}:
  Equal.trans(Word(64n), Word.add(64n, H.W64(0, lo), St.Heap.va()),
    Word.add(64n, St.Heap.va(), H.W64(0, lo)), H.W64(512, lo),
    Ca.word.add.comm(64n, H.W64(0, lo), St.Heap.va()), add_heap_lo(lo))

def word_add1_eq_inc(w: Word(32n)) -> {Word.add(32n, w, H.bits(1)) == Word.inc(32n, w) : Word(32n)}:
  match w:
    case WCon{False{}, +t}:
      W.con.eq(31n, True{}, Word.adc(31n, t, Word.zero(31n), False{}, False{}), t, W.adc.zero(31n, t))
    case WCon{True{}, +t}:
      W.con.eq(31n, False{}, Word.adc(31n, t, Word.zero(31n), False{}, True{}), Word.inc(31n, t),
        Equal.trans(Word(31n), Word.adc(31n, t, Word.zero(31n), False{}, True{}),
          Word.inc(31n, Word.adc(31n, t, Word.zero(31n), False{}, False{})), Word.inc(31n, t),
          N.adc.inc(31n, t, Word.zero(31n)),
          Equal.cong(Word(31n), Word(31n), z => Word.inc(31n, z), Word.adc(31n, t, Word.zero(31n), False{}, False{}), t, W.adc.zero(31n, t))))

def u32_add1_eq_inc(lo: U32) -> {U32.add(lo, 1) == U32{Word.inc(32n, H.bits(lo))} : U32}:
  match lo:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, w, H.bits(1)), Word.inc(32n, w), word_add1_eq_inc(w))

def full_inc_zero(n: Nat, w: Word(n), hf: {N.full(n, w) == True{} : Bool}) -> {Word.inc(n, w) == Word.zero(n) : Word(n)}:
  match n w hf:
    case 0n WNil{} _: {==}
    case 1n++p WCon{False{}, +t} h:
      K.ff({Word.inc(1n+p, WCon{False{}, t}) == Word.zero(1n+p) : Word(1n+p)}, h)
    case 1n++p WCon{True{}, +t} h:
      W.con.eq(p, False{}, Word.inc(p, t), Word.zero(p), full_inc_zero(p, t, h))

def u32_to_nat_add1_nc(lo: U32, hnc: {H.carry(lo, 1) == False{} : Bool}) ->
  {U32.to_nat(U32.inc(lo)) == 1n+U32.to_nat(lo) : Nat}:
  match lo hnc:
    case U32{+w} hnc0:
      +hnf: {N.full(32n, w) == False{} : Bool} =
        Equal.trans(Bool, N.full(32n, w), H.carry(U32{w}, 1), False{},
          Equal.sym(Bool, H.carry(U32{w}, 1), N.full(32n, w), Stb.word_out_one(31n, w)), hnc0)
      Equal.trans(Nat, N.to(32n, Word.inc(32n, w)), N.bump(N.full(32n, w), N.to(32n, w)), 1n+N.to(32n, w),
        N.inc.nat(32n, w),
        (%Equal.sym(Bool, N.full(32n, w), False{}, hnf) : {N.bump(_, N.to(32n, w)) == 1n+N.to(32n, w) : Nat}; {==}))

def code_same.write_list_513(bs: Bs(), +lo: U32, +xb: XM.Bytes, +m0: XM.Bytes,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), List.length(&2, Word(8n), bs))) == True{} : Bool},
  cs: St.CodeSame(xb, m0)) -> St.CodeSame(XM.Bytes.write_list(bs, xb, H.W64(513, lo)), m0):
  match bs hfit:
    case Nil{} _: cs
    case Con{+b, +rest} hf:
      +k = List.length(&2, Word(8n), rest)
      +hf1: {N.fits(32n, 1n+Nat.add(U32.to_nat(lo), k)) == True{} : Bool} =
        (%K.add.succ(U32.to_nat(lo), k) : {N.fits(32n, _) == True{} : Bool}; hf)
      +hnc = Stb.carry1_false.of_lt(lo, k, hf1)
      +ea = Stb.h_w64_add1_no_carry(513, lo, hnc)
      +cs1 = St.code_same.set(xb, m0, H.W64(513, lo), b, cs,
        (%Equal.sym(U32, St.Hi(H.W64(513, lo)), 513, H.hi.of(513, lo)) : {U32.is_le(256, _) == True{} : Bool}; {==}))
      +hf_next: {N.fits(32n, Nat.add(U32.to_nat(U32.inc(lo)), k)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(lo)), 1n+U32.to_nat(lo), u32_to_nat_add1_nc(lo, hnc)) : {N.fits(32n, Nat.add(_, k)) == True{} : Bool}; hf1)
      %Equal.sym(Word(64n), Word.add(64n, H.W64(513, lo), XW.U64.one()), H.W64(513, U32.inc(lo)), ea) :
        St.CodeSame(XM.Bytes.write_list(rest, XM.Bytes.set(xb, H.W64(513, lo), b), _), m0)
      code_same.write_list_513(rest, U32.inc(lo), XM.Bytes.set(xb, H.W64(513, lo), b), m0, hf_next, cs1)

def code_same.write_list_512.step(c: Bool, +b: Word(8n), +rest: Bs(), +lo: U32, +xb: XM.Bytes, +m0: XM.Bytes,
  +ec: {H.carry(lo, 1) == c : Bool},
  +hf_r: {N.fits(32n, List.length(&2, Word(8n), rest)) == True{} : Bool},
  cs1: St.CodeSame(XM.Bytes.set(xb, H.W64(512, lo), b), m0),
  ih: @+lo2: U32 -> St.CodeSame(XM.Bytes.set(xb, H.W64(512, lo), b), m0) -> St.CodeSame(XM.Bytes.write_list(rest, XM.Bytes.set(xb, H.W64(512, lo), b), H.W64(512, lo2)), m0)) ->
  St.CodeSame(XM.Bytes.write_list(rest, XM.Bytes.set(xb, H.W64(512, lo), b), Word.add(64n, H.W64(512, lo), XW.U64.one())), m0):
  match c ec:
    case False{} hnc:
      %Equal.sym(Word(64n), Word.add(64n, H.W64(512, lo), XW.U64.one()), H.W64(512, U32.inc(lo)), Stb.h_w64_add1_no_carry(512, lo, hnc)) :
        St.CodeSame(XM.Bytes.write_list(rest, XM.Bytes.set(xb, H.W64(512, lo), b), _), m0)
      ih(U32.inc(lo), cs1)
    case True{} hc:
      +hfull: {N.full(32n, H.bits(lo)) == True{} : Bool} =
        Equal.trans(Bool, N.full(32n, H.bits(lo)), H.carry(lo, 1), True{},
          Equal.sym(Bool, H.carry(lo, 1), N.full(32n, H.bits(lo)), Stb.word_out_one(31n, H.bits(lo))), hc)
      +ezero: {U32.add(lo, 1) == 0 : U32} =
        Equal.trans(U32, U32.add(lo, 1), U32{Word.inc(32n, H.bits(lo))}, 0, u32_add1_eq_inc(lo),
          Equal.cong(Word(32n), U32, z => U32{z}, Word.inc(32n, H.bits(lo)), Word.zero(32n), full_inc_zero(32n, H.bits(lo), hfull)))
      +ea: {Word.add(64n, H.W64(512, lo), XW.U64.one()) == H.W64(513, 0) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, H.W64(512, lo), H.W64(0, 1)),
          H.W64(H.plus(512, 0, H.carry(lo, 1)), U32.add(lo, 1)), H.W64(513, 0),
          H.add(512, lo, 0, 1),
          (%Equal.sym(Bool, H.carry(lo, 1), True{}, hc) : {H.W64(H.plus(512, 0, _), U32.add(lo, 1)) == H.W64(513, 0) : Word(64n)};
           %Equal.sym(U32, U32.add(lo, 1), 0, ezero) : {H.W64(513, _) == H.W64(513, 0) : Word(64n)}; {==}))
      %Equal.sym(Word(64n), Word.add(64n, H.W64(512, lo), XW.U64.one()), H.W64(513, 0), ea) :
        St.CodeSame(XM.Bytes.write_list(rest, XM.Bytes.set(xb, H.W64(512, lo), b), _), m0)
      code_same.write_list_513(rest, 0, XM.Bytes.set(xb, H.W64(512, lo), b), m0, hf_r, cs1)

def code_same.write_list_512(bs: Bs(), +lo: U32, +xb: XM.Bytes, +m0: XM.Bytes,
  +hfit: {N.fits(32n, List.length(&2, Word(8n), bs)) == True{} : Bool},
  cs: St.CodeSame(xb, m0)) -> St.CodeSame(XM.Bytes.write_list(bs, xb, H.W64(512, lo)), m0):
  match bs hfit:
    case Nil{} _: cs
    case Con{+b, +rest} hf:
      +cs1 = St.code_same.set(xb, m0, H.W64(512, lo), b, cs,
        (%Equal.sym(U32, St.Hi(H.W64(512, lo)), 512, H.hi.of(512, lo)) : {U32.is_le(256, _) == True{} : Bool}; {==}))
      +hf_r = N.fits.pred(32n, List.length(&2, Word(8n), rest), hf)
      code_same.write_list_512.step(H.carry(lo, 1), b, rest, lo, xb, m0, {==}, hf_r, cs1,
        lo2 => cs2 => code_same.write_list_512(rest, lo2, XM.Bytes.set(xb, H.W64(512, lo), b), m0, hf_r, cs2))

# Splitting Stub.session() into its 3 logical blocks
def Session.b1() -> Bs():
  By.Puts([
    72, 131, 236, 16, 72, 137, 229, 69, 49, 192, 73, 131, 248, 4, 115, 63, 49, 255, 74, 141, 116, 5, 0,
    72, 199, 194, 4, 0, 0, 0, 76, 41, 194, 49, 192, 15, 5, 72, 133, 192, 116, 23, 72, 131, 248, 252, 116, 218,
    72, 61, 1, 240, 255, 255, 15, 131, 209, 0, 0, 0, 73, 1, 192, 235, 201, 77, 133, 192, 15, 132, 191, 0, 0, 0,
    233, 190, 0, 0, 0, 68, 139, 69, 0, 72, 131, 196, 16, 65, 80, 72, 131, 236, 8, 76, 137, 192,
    65, 187, 112, 1, 0, 0, 67, 255, 20, 30
  ], Nil{})

def Session.b2() -> Bs():
  By.Puts([
    72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0,
    65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218,
    49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99,
    72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30
  ], Nil{})

def Session.b3() -> Bs():
  By.Puts([
    72, 137, 195,
    72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16,
    65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
  ], Nil{})

def session_spans(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +hc: Mc.CodeSpan(XS0.Stub.session(), bss, lo, hi, m0, H.W64(0, 4195061))) ->
  K.P2(Mc.CodeSpan(Session.b1(), bss, lo, hi, m0, H.W64(0, 4195061)),
  K.P2(Mc.CodeSpan(Session.b2(), bss, lo, hi, m0, H.W64(0, 4195167)),
       Mc.CodeSpan(Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)))):
  +hb1 = XS0.cs.l(Session.b1(), K.app(Word(8n), Session.b2(), Session.b3()), bss, lo, hi, m0, H.W64(0, 4195061), hc)
  +h23 = XS0.cs.r(Session.b1(), K.app(Word(8n), Session.b2(), Session.b3()), bss, lo, hi, m0, H.W64(0, 4195061), H.W64(0, 4195167), {==}, hc)
  +hb2 = XS0.cs.l(Session.b2(), Session.b3(), bss, lo, hi, m0, H.W64(0, 4195167), h23)
  +hb3 = XS0.cs.r(Session.b2(), Session.b3(), bss, lo, hi, m0, H.W64(0, 4195167), H.W64(0, 4195252), {==}, h23)
  (hb1, (hb2, hb3))

# Register-tuple constructor (alias for readability)
def MkRs(r0: Word(64n), r1: Word(64n), r2: Word(64n), r3: Word(64n), rsp: Word(64n), rbp: Word(64n),
  r6: Word(64n), r7: Word(64n), r8: Word(64n), r9: Word(64n), r10: Word(64n), r11: Word(64n),
  rip: Word(64n), fl: XW.Flags) -> XE.Regs:
  XE.Regs{r0, r1, r2, r3, rsp, rbp, r6, r7, r8, r9, r10, r11, St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), rip, fl}

def rs_of_pinned(rs: XE.Regs, +rsp: Word(64n), +rbp: Word(64n), +rip: Word(64n),
  +erip: {XE.Regs.rip(rs) == rip : Word(64n)}, +hpin: Iv.PinnedRegs(rs, rsp, rbp)) ->
  {rs == MkRs(XE.Regs.get(rs, 0), XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), rsp, rbp,
    XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
    rip, XE.Regs.flags(rs)) : XE.Regs}:
  match rs erip hpin:
    case XE.Regs{+r0, +r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8, +r9, +r10, +r11, +r12, +r13, +r14, +r15, +ip, +fl} eip hp:
      (e4, (e5, (e12, (e13, (e14, e15))))) = hp
      %e4 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == MkRs(r0, r1, r2, r3, _, rbp, r6, r7, r8, r9, r10, r11, rip, fl) : XE.Regs}
      %e5 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == MkRs(r0, r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11, rip, fl) : XE.Regs}
      %e12 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, _, St.Flat.va(), St.FnTab.va(), St.Data.va(), rip, fl} : XE.Regs}
      %e13 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, _, St.FnTab.va(), St.Data.va(), rip, fl} : XE.Regs}
      %e14 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, _, St.Data.va(), rip, fl} : XE.Regs}
      %e15 : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, _, rip, fl} : XE.Regs}
      %eip : {XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ip, fl} == XE.Regs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, _, fl} : XE.Regs}
      {==}

# ---------------------------------------------------------------------------
# 1. Block 1: session.read_hdr (0x4002f5 -> 0x40035b, 27 steps)
# ---------------------------------------------------------------------------

def ReadHdr.xb(xb: XM.Bytes, b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n), ku: U32) -> XM.Bytes:
  St.Bytes.store64(XM.Bytes.write_list([b0, b1, b2, b3], xb, Stb.StackHdr.va()),
    Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, ku))

def ReadHdr.rs_end(r3: Word(64n), r9: Word(64n), r10: Word(64n), ku: U32) -> XE.Regs:
  +kw = H.W64(0, ku)
  +rsp16 = Stb.StackHdr.va()
  +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
  MkRs(kw, H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, XW.U64.zero(), kw, r9, r10, H.W64(0, 368),
    H.W64(0, 4195163), XW.Flags.sub(64n, rsp8, H.W64(0, 8), rsp16))

def session.read_hdr.go(+e: Mc.Env, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r3: Word(64n), +rbp: Word(64n),
  +r6: Word(64n), +r7: Word(64n), +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +inp: Bs(), +ku: U32,
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +ein: {Env.stdin(e) == Con{b0, Con{b1, Con{b2, Con{b3, inp}}}} : Bs()},
  +eof4: {XW.U64.of_bytes4(b0, b1, b2, b3) == H.bits(ku) : Word(32n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb1: Mc.CodeSpan(Session.b1(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195061))) ->
  K.P2(
    XSt.Steps(27n,
      Mc.StateOf(e, MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl), xb, bits),
      Mc.StateOf(Stb.Env.with_io(e, inp, Env.stdout(e), Env.mode(e)),
        ReadHdr.rs_end(r3, r9, r10, ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)),
    Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
      Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195163))):
  match e edep ebatch ein cs hb1:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb ei cs0 hb10:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : K.P2(
        XSt.Steps(27n,
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode},
            MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl), xb, bits),
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, inp, sout, mode},
            ReadHdr.rs_end(r3, r9, r10, ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)),
        Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195163)))
      %Equal.sym(Nat, depth, 0n, ed) : K.P2(
        XSt.Steps(27n,
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode},
            MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl), xb, bits),
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, inp, sout, mode},
            ReadHdr.rs_end(r3, r9, r10, ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)),
        Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195163)))
      %Equal.sym(Bs(), sin, Con{b0, Con{b1, Con{b2, Con{b3, inp}}}}, ei) : K.P2(
        XSt.Steps(27n,
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, _, sout, mode},
            MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl), xb, bits),
          Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode},
            ReadHdr.rs_end(r3, r9, r10, ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)),
        Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195163)))
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +z = XW.U64.zero()
      +rsp0 = XEl.Stack.rsp()
      +rsp16 = Stb.StackHdr.va()
      +rsp8 = Word.sub(64n, rsp0, H.W64(0, 8))
      +sin0: Bs() = Con{b0, Con{b1, Con{b2, Con{b3, inp}}}}
      +kw = H.W64(0, ku)
      +xb1 = XM.Bytes.write_list([b0, b1, b2, b3], xb, rsp16)
      +xb2 = St.Bytes.store64(xb1, rsp8, kw)
      +cs1: St.CodeSame(xb1, m0) =
        St.code_same.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xb, rsp16, b0), Word.add(64n, rsp16, XW.U64.one()), b1), Word.add(64n, Word.add(64n, rsp16, XW.U64.one()), XW.U64.one()), b2),
          m0, Word.add(64n, Word.add(64n, Word.add(64n, rsp16, XW.U64.one()), XW.U64.one()), XW.U64.one()), b3,
        St.code_same.set(XM.Bytes.set(XM.Bytes.set(xb, rsp16, b0), Word.add(64n, rsp16, XW.U64.one()), b1),
          m0, Word.add(64n, Word.add(64n, rsp16, XW.U64.one()), XW.U64.one()), b2,
        St.code_same.set(XM.Bytes.set(xb, rsp16, b0), m0, Word.add(64n, rsp16, XW.U64.one()), b1,
        St.code_same.set(xb, m0, rsp16, b0, cs0, {==}), {==}), {==}), {==})
      +cs2: St.CodeSame(xb2, m0) =
        Iv.code_same.store64.aligned(xb1, m0, rsp8, kw, cs1, ({==}, ({==}, {==})), {==})
      # Split Session.b1() into individual instructions
      +i0 = By.Puts([72, 131, 236, 16], Nil{})
      +i1 = By.Puts([72, 137, 229], Nil{})
      +i2 = By.Puts([69, 49, 192], Nil{})
      +i3 = By.Puts([73, 131, 248, 4], Nil{})
      +i4 = By.Puts([115, 63], Nil{})
      +i5 = By.Puts([49, 255], Nil{})
      +i6 = By.Puts([74, 141, 116, 5, 0], Nil{})
      +i7 = By.Puts([72, 199, 194, 4, 0, 0, 0], Nil{})
      +i8 = By.Puts([76, 41, 194], Nil{})
      +i9 = By.Puts([49, 192], Nil{})
      +i10 = By.Puts([15, 5], Nil{})
      +i11 = By.Puts([72, 133, 192], Nil{})
      +i12 = By.Puts([116, 23], Nil{})
      +i13 = By.Puts([72, 131, 248, 252], Nil{})
      +i14 = By.Puts([116, 218], Nil{})
      +i15 = By.Puts([72, 61, 1, 240, 255, 255], Nil{})
      +i16 = By.Puts([15, 131, 209, 0, 0, 0], Nil{})
      +i17 = By.Puts([73, 1, 192], Nil{})
      +i18 = By.Puts([235, 201], Nil{})
      +iskip = By.Puts([77, 133, 192, 15, 132, 191, 0, 0, 0, 233, 190, 0, 0, 0], Nil{})
      +i19 = By.Puts([68, 139, 69, 0], Nil{})
      +i20 = By.Puts([72, 131, 196, 16], Nil{})
      +i21 = By.Puts([65, 80], Nil{})
      +i22 = By.Puts([72, 131, 236, 8], Nil{})
      +i23 = By.Puts([76, 137, 192], Nil{})
      +i24 = By.Puts([65, 187, 112, 1, 0, 0], Nil{})
      +icall = By.Puts([67, 255, 20, 30], Nil{})
      +t24 = icall
      +t23 = K.app(Word(8n), i24, t24)
      +t22 = K.app(Word(8n), i23, t23)
      +t21 = K.app(Word(8n), i22, t22)
      +t20 = K.app(Word(8n), i21, t21)
      +t19 = K.app(Word(8n), i20, t20)
      +tskip = K.app(Word(8n), i19, t19)
      +t18 = K.app(Word(8n), iskip, tskip)
      +t17 = K.app(Word(8n), i18, t18)
      +t16 = K.app(Word(8n), i17, t17)
      +t15 = K.app(Word(8n), i16, t16)
      +t14 = K.app(Word(8n), i15, t15)
      +t13 = K.app(Word(8n), i14, t14)
      +t12 = K.app(Word(8n), i13, t13)
      +t11 = K.app(Word(8n), i12, t12)
      +t10 = K.app(Word(8n), i11, t11)
      +t9 = K.app(Word(8n), i10, t10)
      +t8 = K.app(Word(8n), i9, t9)
      +t7 = K.app(Word(8n), i8, t8)
      +t6 = K.app(Word(8n), i7, t7)
      +t5 = K.app(Word(8n), i6, t6)
      +t4 = K.app(Word(8n), i5, t5)
      +t3 = K.app(Word(8n), i4, t4)
      +t2 = K.app(Word(8n), i3, t3)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195061), hb10)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195061), H.W64(0, 4195065), {==}, hb10)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195065), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195065), H.W64(0, 4195068), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195068), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195068), H.W64(0, 4195071), {==}, c2)
      +h3 = XS0.cs.l(i3, t3, bss, lo, hi, m0, H.W64(0, 4195071), c3)
      +c4 = XS0.cs.r(i3, t3, bss, lo, hi, m0, H.W64(0, 4195071), H.W64(0, 4195075), {==}, c3)
      +h4 = XS0.cs.l(i4, t4, bss, lo, hi, m0, H.W64(0, 4195075), c4)
      +c5 = XS0.cs.r(i4, t4, bss, lo, hi, m0, H.W64(0, 4195075), H.W64(0, 4195077), {==}, c4)
      +h5 = XS0.cs.l(i5, t5, bss, lo, hi, m0, H.W64(0, 4195077), c5)
      +c6 = XS0.cs.r(i5, t5, bss, lo, hi, m0, H.W64(0, 4195077), H.W64(0, 4195079), {==}, c5)
      +h6 = XS0.cs.l(i6, t6, bss, lo, hi, m0, H.W64(0, 4195079), c6)
      +c7 = XS0.cs.r(i6, t6, bss, lo, hi, m0, H.W64(0, 4195079), H.W64(0, 4195084), {==}, c6)
      +h7 = XS0.cs.l(i7, t7, bss, lo, hi, m0, H.W64(0, 4195084), c7)
      +c8 = XS0.cs.r(i7, t7, bss, lo, hi, m0, H.W64(0, 4195084), H.W64(0, 4195091), {==}, c7)
      +h8 = XS0.cs.l(i8, t8, bss, lo, hi, m0, H.W64(0, 4195091), c8)
      +c9 = XS0.cs.r(i8, t8, bss, lo, hi, m0, H.W64(0, 4195091), H.W64(0, 4195094), {==}, c8)
      +h9 = XS0.cs.l(i9, t9, bss, lo, hi, m0, H.W64(0, 4195094), c9)
      +c10 = XS0.cs.r(i9, t9, bss, lo, hi, m0, H.W64(0, 4195094), H.W64(0, 4195096), {==}, c9)
      +h10 = XS0.cs.l(i10, t10, bss, lo, hi, m0, H.W64(0, 4195096), c10)
      +c11 = XS0.cs.r(i10, t10, bss, lo, hi, m0, H.W64(0, 4195096), H.W64(0, 4195098), {==}, c10)
      +h11 = XS0.cs.l(i11, t11, bss, lo, hi, m0, H.W64(0, 4195098), c11)
      +c12 = XS0.cs.r(i11, t11, bss, lo, hi, m0, H.W64(0, 4195098), H.W64(0, 4195101), {==}, c11)
      +h12 = XS0.cs.l(i12, t12, bss, lo, hi, m0, H.W64(0, 4195101), c12)
      +c13 = XS0.cs.r(i12, t12, bss, lo, hi, m0, H.W64(0, 4195101), H.W64(0, 4195103), {==}, c12)
      +h13 = XS0.cs.l(i13, t13, bss, lo, hi, m0, H.W64(0, 4195103), c13)
      +c14 = XS0.cs.r(i13, t13, bss, lo, hi, m0, H.W64(0, 4195103), H.W64(0, 4195107), {==}, c13)
      +h14 = XS0.cs.l(i14, t14, bss, lo, hi, m0, H.W64(0, 4195107), c14)
      +c15 = XS0.cs.r(i14, t14, bss, lo, hi, m0, H.W64(0, 4195107), H.W64(0, 4195109), {==}, c14)
      +h15 = XS0.cs.l(i15, t15, bss, lo, hi, m0, H.W64(0, 4195109), c15)
      +c16 = XS0.cs.r(i15, t15, bss, lo, hi, m0, H.W64(0, 4195109), H.W64(0, 4195115), {==}, c15)
      +h16 = XS0.cs.l(i16, t16, bss, lo, hi, m0, H.W64(0, 4195115), c16)
      +c17 = XS0.cs.r(i16, t16, bss, lo, hi, m0, H.W64(0, 4195115), H.W64(0, 4195121), {==}, c16)
      +h17 = XS0.cs.l(i17, t17, bss, lo, hi, m0, H.W64(0, 4195121), c17)
      +c18 = XS0.cs.r(i17, t17, bss, lo, hi, m0, H.W64(0, 4195121), H.W64(0, 4195124), {==}, c17)
      +h18 = XS0.cs.l(i18, t18, bss, lo, hi, m0, H.W64(0, 4195124), c18)
      +cskip = XS0.cs.r(i18, t18, bss, lo, hi, m0, H.W64(0, 4195124), H.W64(0, 4195126), {==}, c18)
      +c19 = XS0.cs.r(iskip, tskip, bss, lo, hi, m0, H.W64(0, 4195126), H.W64(0, 4195140), {==}, cskip)
      +h19 = XS0.cs.l(i19, t19, bss, lo, hi, m0, H.W64(0, 4195140), c19)
      +c20 = XS0.cs.r(i19, t19, bss, lo, hi, m0, H.W64(0, 4195140), H.W64(0, 4195144), {==}, c19)
      +h20 = XS0.cs.l(i20, t20, bss, lo, hi, m0, H.W64(0, 4195144), c20)
      +c21 = XS0.cs.r(i20, t20, bss, lo, hi, m0, H.W64(0, 4195144), H.W64(0, 4195148), {==}, c20)
      +h21 = XS0.cs.l(i21, t21, bss, lo, hi, m0, H.W64(0, 4195148), c21)
      +c22 = XS0.cs.r(i21, t21, bss, lo, hi, m0, H.W64(0, 4195148), H.W64(0, 4195150), {==}, c21)
      +h22 = XS0.cs.l(i22, t22, bss, lo, hi, m0, H.W64(0, 4195150), c22)
      +c23 = XS0.cs.r(i22, t22, bss, lo, hi, m0, H.W64(0, 4195150), H.W64(0, 4195154), {==}, c22)
      +h23 = XS0.cs.l(i23, t23, bss, lo, hi, m0, H.W64(0, 4195154), c23)
      +c24 = XS0.cs.r(i23, t23, bss, lo, hi, m0, H.W64(0, 4195154), H.W64(0, 4195157), {==}, c23)
      +h24 = XS0.cs.l(i24, t24, bss, lo, hi, m0, H.W64(0, 4195157), c24)
      +hcall = XS0.cs.r(i24, t24, bss, lo, hi, m0, H.W64(0, 4195157), H.W64(0, 4195163), {==}, c24)
      # Flags & states
      +fl1 = XW.Flags.sub(64n, rsp0, H.W64(0, 16), rsp16)
      +fl3 = XW.Flags.logic(32n, Word.zero(32n))
      +fl4 = XW.Flags.sub(64n, z, H.W64(0, 4), Word.sub(64n, z, H.W64(0, 4)))
      +fl6 = XW.Flags.logic(32n, Word.zero(32n))
      +fl9 = XW.Flags.sub(64n, H.W64(0, 4), z, H.W64(0, 4))
      +fl10 = XW.Flags.logic(32n, Word.zero(32n))
      +fl12 = XW.Flags.logic(64n, H.W64(0, 4))
      +fl14 = XW.Flags.sub(64n, H.W64(0, 4), XW.U64.sext8(Sd.Byte.from_u32(252)), Word.sub(64n, H.W64(0, 4), XW.U64.sext8(Sd.Byte.from_u32(252))))
      +fl16 = XW.Flags.sub(64n, H.W64(0, 4), XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, H.W64(0, 4), XW.U64.sext32(H.bits(4294963201))))
      +fl18 = XW.Flags.add(64n, z, H.W64(0, 4), H.W64(0, 4))
      +fl20 = XW.Flags.sub(64n, H.W64(0, 4), H.W64(0, 4), z)
      +fl23 = XW.Flags.add(64n, rsp16, H.W64(0, 16), rsp0)
      +fl25 = XW.Flags.sub(64n, rsp8, H.W64(0, 8), rsp16)
      +rs0 = MkRs(r0, r1, r2, r3, rsp0, rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl)
      +rs1 = MkRs(r0, r1, r2, r3, rsp16, rbp, r6, r7, r8, r9, r10, r11, H.W64(0, 4195065), fl1)
      +rs2 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195068), fl1)
      +rs3 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, z, r9, r10, r11, H.W64(0, 4195071), fl3)
      +rs4 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, z, r9, r10, r11, H.W64(0, 4195075), fl4)
      +rs5 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, z, r9, r10, r11, H.W64(0, 4195077), fl4)
      +rs6 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, z, z, r9, r10, r11, H.W64(0, 4195079), fl6)
      +rs7 = MkRs(r0, r1, r2, r3, rsp16, rsp16, rsp16, z, z, r9, r10, r11, H.W64(0, 4195084), fl6)
      +rs8 = MkRs(r0, r1, H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, r11, H.W64(0, 4195091), fl6)
      +rs9 = MkRs(r0, r1, H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, r11, H.W64(0, 4195094), fl9)
      +rs10 = MkRs(z, r1, H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, r11, H.W64(0, 4195096), fl10)
      +rs11 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195098), fl10)
      +rs12 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195101), fl12)
      +rs13 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195103), fl12)
      +rs14 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195107), fl14)
      +rs15 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195109), fl14)
      +rs16 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195115), fl16)
      +rs17 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, z, H.W64(0, 4195121), fl16)
      +rs18 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, H.W64(0, 4), r9, r10, z, H.W64(0, 4195124), fl18)
      +rs19 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, H.W64(0, 4), r9, r10, z, H.W64(0, 4195071), fl18)
      +rs20 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, H.W64(0, 4), r9, r10, z, H.W64(0, 4195075), fl20)
      +rs21 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, H.W64(0, 4), r9, r10, z, H.W64(0, 4195140), fl20)
      +rs22 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, kw, r9, r10, z, H.W64(0, 4195144), fl20)
      +rs23 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp0, rsp16, rsp16, z, kw, r9, r10, z, H.W64(0, 4195148), fl23)
      +rs24 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp8, rsp16, rsp16, z, kw, r9, r10, z, H.W64(0, 4195150), fl23)
      +rs25 = MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, kw, r9, r10, z, H.W64(0, 4195154), fl25)
      +rs26 = MkRs(kw, H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, kw, r9, r10, z, H.W64(0, 4195157), fl25)
      +rs27 = MkRs(kw, H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, kw, r9, r10, H.W64(0, 368), H.W64(0, 4195163), fl25)
      +m_pre: XM.Mem = XM.Mem{vs, xb, nxt}
      +m_mid: XM.Mem = XM.Mem{vs, xb1, nxt}
      +m_end: XM.Mem = XM.Mem{vs, xb2, nxt}
      +q0: XE.State = XE.State{rs0, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q1: XE.State = XE.State{rs1, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q2: XE.State = XE.State{rs2, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q3: XE.State = XE.State{rs3, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q4: XE.State = XE.State{rs4, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q5: XE.State = XE.State{rs5, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q6: XE.State = XE.State{rs6, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q7: XE.State = XE.State{rs7, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q8: XE.State = XE.State{rs8, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q9: XE.State = XE.State{rs9, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q10: XE.State = XE.State{rs10, m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}
      +q11: XE.State = XE.State{rs11, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q12: XE.State = XE.State{rs12, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q13: XE.State = XE.State{rs13, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q14: XE.State = XE.State{rs14, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q15: XE.State = XE.State{rs15, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q16: XE.State = XE.State{rs16, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q17: XE.State = XE.State{rs17, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q18: XE.State = XE.State{rs18, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q19: XE.State = XE.State{rs19, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q20: XE.State = XE.State{rs20, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q21: XE.State = XE.State{rs21, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q22: XE.State = XE.State{rs22, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q23: XE.State = XE.State{rs23, m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q24: XE.State = XE.State{rs24, m_end, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q25: XE.State = XE.State{rs25, m_end, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q26: XE.State = XE.State{rs26, m_end, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q27: XE.State = XE.State{rs27, m_end, 0n, pages, grows, calls, bits, inp, sout, mode}
      +hcan_r4 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp16, H.W64(0, 4), False{}, True{}, {==})
      +hcan_l4 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp16, H.W64(0, 4), True{}, False{}, {==})
      +hcan_w8 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp8, H.W64(0, 8), False{}, True{}, {==})
      +hld32: {XM.Mem.load_u32(m_mid, rsp16) == Some{H.bits(ku)} : Maybe<&2, Word(32n)>} =
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp16, H.W64(0, 4), True{}, False{}, False{}), True{}, hcan_l4) :
          {XM.Mem.load_u32.if(_, xb1, rsp16) == Some{H.bits(ku)} : Maybe<&2, Word(32n)>};
         Equal.cong(Word(32n), Maybe<&2, Word(32n)>, z => Some{z},
           XW.U64.of_bytes4(XM.Bytes.get(xb1, rsp16), XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.one())),
             XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.from_nat(2n))), XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.from_nat(3n)))),
           H.bits(ku),
           Equal.trans(Word(32n),
             XW.U64.of_bytes4(XM.Bytes.get(xb1, rsp16), XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.one())),
               XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.from_nat(2n))), XM.Bytes.get(xb1, Word.add(64n, rsp16, XW.U64.from_nat(3n)))),
             XW.U64.of_bytes4(b0, b1, b2, b3), H.bits(ku),
             Stb.write4_stack.load_u32(xb, b0, b1, b2, b3), eof4)))
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 236, 16], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 16)}, {==}, cs0, h0, +t => {==}, {==})
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 229], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{5}, XS.Op.reg{4}}, {==}, cs0, h1, +t => {==}, {==})
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(69), By.Puts([49, 192], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{8}, XS.Op.reg{8}}, {==}, cs0, h2, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r8)), XW.U64.lo32(XW.U64.zext32(r8))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r8)))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), r9, r10, r11, H.W64(0, 4195071), XW.Flags.logic(32n, _)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}} == XE.Step.next{q3} : XE.Step}; {==}))
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(73), By.Puts([131, 248, 4], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{8}, H.W64(0, 4)}, {==}, cs0, h3, +t => {==}, {==})
      +s4 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs4, xb, nxt, 0n, rs5, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([63], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 63)}, {==}, cs0, h4, +t => {==}, {==})
      +s5 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs5, xb, nxt, 0n, rs6, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([255], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs0, h5, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r7)), XW.U64.lo32(XW.U64.zext32(r7))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r7)))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), z, r9, r10, r11, H.W64(0, 4195079), XW.Flags.logic(32n, _)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}} == XE.Step.next{q6} : XE.Step}; {==}))
      +s6 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs6, xb, nxt, 0n, rs7, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(74), By.Puts([141, 116, 5, 0], Nil{}), 10n, 5n,
        XS.Instr.lea{6, XS.Ea.mem{Some{5}, Some{8}, 1, z}}, {==}, cs0, h6, +t => {==}, {==})
      +s7 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs7, xb, nxt, 0n, rs8, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([199, 194, 4, 0, 0, 0], Nil{}), 8n, 7n,
        XS.Instr.mov_imm{XS.Width.w64{}, XS.Op.reg{2}, H.W64(0, 4)}, {==}, cs0, h7, +t => {==}, {==})
      +s8 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs8, xb, nxt, 0n, rs9, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([41, 194], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{8}}, {==}, cs0, h8, +t => {==}, {==})
      +s9 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs9, xb, nxt, 0n, rs10, xb, nxt, 0n, vk, pages, grows, calls, bits, sin0, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([192], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{0}, XS.Op.reg{0}}, {==}, cs0, h9, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r0)), XW.U64.lo32(XW.U64.zext32(r0))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r0)))) :
          {XE.Step.next{XE.State{MkRs(XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), r1, H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, z, r9, r10, r11, H.W64(0, 4195096), XW.Flags.logic(32n, _)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}} == XE.Step.next{q10} : XE.Step}; {==}))
      +s10 = XSt.steps.one(q10, q11,
        Equal.trans(XE.Step, XE.Exec.step(q10),
          XE.Sys.read.done(XM.Mem.write_bytes(m_pre, rsp16, List.take(&2, Word(8n), sin0, 4n)), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195098)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195098)), List.length(&2, Word(8n), List.take(&2, Word(8n), sin0, 4n)), List.drop(&2, Word(8n), sin0, List.length(&2, Word(8n), List.take(&2, Word(8n), sin0, 4n)))),
          XE.Step.next{q11},
          XS0.step.raw(vk, bss, lo, hi, m0, rs10, xb, nxt, 0n, pages, grows, calls, bits, sin0, sout, mode,
            Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs0, h10, +t => {==}),
          (%Equal.sym(Bs(), List.take(&2, Word(8n), sin0, 4n), [b0, b1, b2, b3], list.take_app4(b0, b1, b2, b3, inp)) :
            {XE.Sys.read.done(XM.Mem.write_bytes(m_pre, rsp16, _), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195098)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195098)), List.length(&2, Word(8n), _), List.drop(&2, Word(8n), sin0, List.length(&2, Word(8n), _))) == XE.Step.next{q11} : XE.Step};
           %Equal.sym(Bs(), List.drop(&2, Word(8n), sin0, 4n), inp, list.drop_app4(b0, b1, b2, b3, inp)) :
            {XE.Sys.read.done(XM.Mem.write_bytes(m_pre, rsp16, [b0, b1, b2, b3]), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195098)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195098)), 4n, _) == XE.Step.next{q11} : XE.Step};
           %Equal.sym(Bool, XM.Vmas.can(vs, rsp16, H.W64(0, 4), False{}, True{}, False{}), True{}, hcan_r4) :
            {XE.Sys.read.done(XM.Mem.store_bytes.if(_, vs, xb, nxt, rsp16, [b0, b1, b2, b3]), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195098)), m_pre, 0n, pages, grows, calls, bits, sin0, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195098)), 4n, inp) == XE.Step.next{q11} : XE.Step}; {==})))
      +s11 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs11, xb1, nxt, 0n, rs12, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([133, 192], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{0}, XS.Op.reg{0}}, {==}, cs1, h11, +t => {==}, {==})
      +s12 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs12, xb1, nxt, 0n, rs13, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([23], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 23)}, {==}, cs1, h12, +t => {==}, {==})
      +s13 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs13, xb1, nxt, 0n, rs14, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 248, 252], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext8(Sd.Byte.from_u32(252))}, {==}, cs1, h13, +t => {==}, {==})
      +s14 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs14, xb1, nxt, 0n, rs15, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([218], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext8(Sd.Byte.from_u32(218))}, {==}, cs1, h14, +t => {==}, {==})
      +s15 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs15, xb1, nxt, 0n, rs16, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([61, 1, 240, 255, 255], Nil{}), 9n, 6n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext32(H.bits(4294963201))}, {==}, cs1, h15, +t => {==}, {==})
      +s16 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs16, xb1, nxt, 0n, rs17, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(15), By.Puts([131, 209, 0, 0, 0], Nil{}), 9n, 6n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 209)}, {==}, cs1, h16, +t => {==}, {==})
      +s17 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs17, xb1, nxt, 0n, rs18, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(73), By.Puts([1, 192], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{8}, XS.Op.reg{0}}, {==}, cs1, h17, +t => {==}, {==})
      +s18 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs18, xb1, nxt, 0n, rs19, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(235), By.Puts([201], Nil{}), 13n, 2n,
        XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(201))}, {==}, cs1, h18, +t => {==}, {==})
      +s19 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs19, xb1, nxt, 0n, rs20, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(73), By.Puts([131, 248, 4], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{8}, H.W64(0, 4)}, {==}, cs1, h3, +t => {==}, {==})
      +s20 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs20, xb1, nxt, 0n, rs21, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([63], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 63)}, {==}, cs1, h4, +t => {==}, {==})
      +s21 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs21, xb1, nxt, 0n, rs22, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(68), By.Puts([139, 69, 0], Nil{}), 11n, 4n,
        XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{8}, XS.Op.mem{XS.Ea.mem{Some{5}, None{}, 1, z}}}, {==}, cs1, h19, +t => {==},
        (%Equal.sym(Maybe<&2, Word(32n)>, XM.Mem.load_u32(m_mid, rsp16), Some{H.bits(ku)}, hld32) :
          {XE.Exec.mov.of(q21, XE.Regs.set_rip(rs21, H.W64(0, 4195144)), m_mid, XS.Width.w32{}, XS.Op.reg{8}, Maybe.map(&2, Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w), _)) == XE.Step.next{q22} : XE.Step};
         %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(ku)), kw, pad_bits_u32(ku)) :
          {XE.Step.next{XE.State{MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, XW.U64.zext32(_), r9, r10, z, H.W64(0, 4195144), fl20), m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q22} : XE.Step};
         %Equal.sym(Word(64n), XW.U64.zext32(kw), kw, u64_zext32_lo(0, ku)) :
          {XE.Step.next{XE.State{MkRs(H.W64(0, 4), H.W64(0, 4195098), H.W64(0, 4), r3, rsp16, rsp16, rsp16, z, _, r9, r10, z, H.W64(0, 4195144), fl20), m_mid, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q22} : XE.Step}; {==}))
      +s22 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs22, xb1, nxt, 0n, rs23, xb1, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 196, 16], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 16)}, {==}, cs1, h20, +t => {==}, {==})
      +s23 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs23, xb1, nxt, 0n, rs24, xb2, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(65), By.Puts([80], Nil{}), 13n, 2n,
        XS.Instr.push{8}, {==}, cs1, h21, +t => {==},
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp8, H.W64(0, 8), False{}, True{}, False{}), True{}, hcan_w8) :
          {XE.Step.of_write(q23, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{XE.Regs.set(XE.Regs.set_rip(rs23, H.W64(0, 4195150)), 4, rsp8), m}, XM.Mem.store_bytes.if(_, vs, xb1, nxt, rsp8, XW.U64.to_bytes8(kw)))) == XE.Step.next{q24} : XE.Step}; {==}))
      +s24 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs24, xb2, nxt, 0n, rs25, xb2, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 236, 8], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 8)}, {==}, cs2, h22, +t => {==}, {==})
      +s25 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs25, xb2, nxt, 0n, rs26, xb2, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([137, 192], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{0}, XS.Op.reg{8}}, {==}, cs2, h23, +t => {==}, {==})
      +s26 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs26, xb2, nxt, 0n, rs27, xb2, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(65), By.Puts([187, 112, 1, 0, 0], Nil{}), 9n, 6n,
        XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{11}, H.W64(0, 368)}, {==}, cs2, h24, +t => {==}, {==})
      +steps =
        XSt.steps.trans(1n, 26n, q0, q1, q27, s0,
        XSt.steps.trans(1n, 25n, q1, q2, q27, s1,
        XSt.steps.trans(1n, 24n, q2, q3, q27, s2,
        XSt.steps.trans(1n, 23n, q3, q4, q27, s3,
        XSt.steps.trans(1n, 22n, q4, q5, q27, s4,
        XSt.steps.trans(1n, 21n, q5, q6, q27, s5,
        XSt.steps.trans(1n, 20n, q6, q7, q27, s6,
        XSt.steps.trans(1n, 19n, q7, q8, q27, s7,
        XSt.steps.trans(1n, 18n, q8, q9, q27, s8,
        XSt.steps.trans(1n, 17n, q9, q10, q27, s9,
        XSt.steps.trans(1n, 16n, q10, q11, q27, s10,
        XSt.steps.trans(1n, 15n, q11, q12, q27, s11,
        XSt.steps.trans(1n, 14n, q12, q13, q27, s12,
        XSt.steps.trans(1n, 13n, q13, q14, q27, s13,
        XSt.steps.trans(1n, 12n, q14, q15, q27, s14,
        XSt.steps.trans(1n, 11n, q15, q16, q27, s15,
        XSt.steps.trans(1n, 10n, q16, q17, q27, s16,
        XSt.steps.trans(1n, 9n, q17, q18, q27, s17,
        XSt.steps.trans(1n, 8n, q18, q19, q27, s18,
        XSt.steps.trans(1n, 7n, q19, q20, q27, s19,
        XSt.steps.trans(1n, 6n, q20, q21, q27, s20,
        XSt.steps.trans(1n, 5n, q21, q22, q27, s21,
        XSt.steps.trans(1n, 4n, q22, q23, q27, s22,
        XSt.steps.trans(1n, 3n, q23, q24, q27, s23,
        XSt.steps.trans(1n, 2n, q24, q25, q27, s24,
        XSt.steps.trans(1n, 1n, q25, q26, q27, s25, s26))))))))))))))))))))))))))
      (steps, hcall)

# High-level wrapper for Block 1 unpacking Frame.encode(inp) and preserving StoreRel/FnWorld/CodeSame
def ReadHdrRes(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(), +inp: Bs()) -> Data:
  +ku = U32.from_nat(List.length(&2, Word(8n), inp))
  +e1 = Stb.Env.with_io(e, inp, Env.stdout(e), Env.mode(e))
  Sigma<&2, &2, XE.Regs, rs1 => Sigma<&2, &2, XM.Bytes, xb1 =>
    K.P2(XSt.Steps(27n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e1, rs1, xb1, bits)),
    K.P2({XE.Regs.rip(rs1) == H.W64(0, 4195163) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 0) == H.W64(0, ku) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 11) == H.W64(0, 368) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs1, Stb.StackHdr.va(), Stb.StackHdr.va()),
    K.P2({St.Bytes.load64(xb1, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, ku) : Word(64n)},
    K.P2(Wd.StoreRel(e1, xb1, s, nf, argc, tab),
    K.P2(Wd.FnWorld(e1, xb1, ss, n, w, a_idx, r_idx, ns),
    K.P2(St.CodeSame(xb1, Mc.Env.m0(e)),
         Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195163)))))))))))>>

def session.read_hdr.of4.pack(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +inp: Bs(), +rbp: Word(64n), +ku: U32,
  +ers: {rs == MkRs(XE.Regs.get(rs, 0), XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), XEl.Stack.rsp(), rbp, XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11), H.W64(0, 4195061), XE.Regs.flags(rs)) : XE.Regs},
  +eku: {ku == U32.from_nat(List.length(&2, Word(8n), inp)) : U32},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  pgo: K.P2(
    XSt.Steps(27n,
      Mc.StateOf(e, MkRs(XE.Regs.get(rs, 0), XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), XEl.Stack.rsp(), rbp, XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11), H.W64(0, 4195061), XE.Regs.flags(rs)), xb, bits),
      Mc.StateOf(Stb.Env.with_io(e, inp, Env.stdout(e), Env.mode(e)),
        ReadHdr.rs_end(XE.Regs.get(rs, 3), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)),
    Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
      Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195163))),
  pw4: K.P2(Wd.StoreRel(e, XM.Bytes.write_list([b0, b1, b2, b3], xb, Stb.StackHdr.va()), s, nf, argc, tab),
            Wd.FnWorld(e, XM.Bytes.write_list([b0, b1, b2, b3], xb, Stb.StackHdr.va()), ss, n, w, a_idx, r_idx, ns))) ->
  ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp):
  (+hst, +hcall) = pgo
  (+sr_w4, +fw_w4) = pw4
  +xb_w4 = XM.Bytes.write_list([b0, b1, b2, b3], xb, Stb.StackHdr.va())
  +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
  +pw8 = Stb.store64_stack.preserves(e, xb_w4, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, rsp8, H.W64(0, ku), ({==}, ({==}, {==})), ({==}, {==}), sr_w4, fw_w4)
  +sr_w8 = K.p2.fst(Wd.StoreRel(e, St.Bytes.store64(xb_w4, rsp8, H.W64(0, ku)), s, nf, argc, tab), Wd.FnWorld(e, St.Bytes.store64(xb_w4, rsp8, H.W64(0, ku)), ss, n, w, a_idx, r_idx, ns), pw8)
  +fw_w8 = K.p2.snd(Wd.StoreRel(e, St.Bytes.store64(xb_w4, rsp8, H.W64(0, ku)), s, nf, argc, tab), Wd.FnWorld(e, St.Bytes.store64(xb_w4, rsp8, H.W64(0, ku)), ss, n, w, a_idx, r_idx, ns), pw8)
  +e1 = Stb.Env.with_io(e, inp, Env.stdout(e), Env.mode(e))
  +sr1 = Stb.store_rel.with_io(e, inp, Env.stdout(e), Env.mode(e), ReadHdr.xb(xb, b0, b1, b2, b3, ku), s, nf, argc, tab, sr_w8)
  +fw1 = Stb.fn_world.with_io(e, inp, Env.stdout(e), Env.mode(e), ReadHdr.xb(xb, b0, b1, b2, b3, ku), ss, n, w, a_idx, r_idx, ns, fw_w8)
  +cs_w4 = St.code_same.set(XM.Bytes.set(XM.Bytes.set(XM.Bytes.set(xb, Stb.StackHdr.va(), b0), Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), b1), Word.add(64n, Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), XW.U64.one()), b2),
    Mc.Env.m0(e), Word.add(64n, Word.add(64n, Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), XW.U64.one()), XW.U64.one()), b3,
    St.code_same.set(XM.Bytes.set(XM.Bytes.set(xb, Stb.StackHdr.va(), b0), Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), b1),
      Mc.Env.m0(e), Word.add(64n, Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), XW.U64.one()), b2,
    St.code_same.set(XM.Bytes.set(xb, Stb.StackHdr.va(), b0), Mc.Env.m0(e), Word.add(64n, Stb.StackHdr.va(), XW.U64.one()), b1,
    St.code_same.set(xb, Mc.Env.m0(e), Stb.StackHdr.va(), b0, cs, {==}), {==}), {==}), {==})
  +cs1 = Iv.code_same.store64.aligned(xb_w4, Mc.Env.m0(e), rsp8, H.W64(0, ku), cs_w4, ({==}, ({==}, {==})), {==})
  +hst_rs: XSt.Steps(27n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e1, ReadHdr.rs_end(XE.Regs.get(rs, 3), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)) =
    (%Equal.sym(XE.Regs, rs, MkRs(XE.Regs.get(rs, 0), XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), XEl.Stack.rsp(), rbp, XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11), H.W64(0, 4195061), XE.Regs.flags(rs)), ers) :
      XSt.Steps(27n, Mc.StateOf(e, _, xb, bits), Mc.StateOf(e1, ReadHdr.rs_end(XE.Regs.get(rs, 3), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), ku), ReadHdr.xb(xb, b0, b1, b2, b3, ku), bits)); hst)
  %eku : Sigma<&2, &2, XE.Regs, rs1 => Sigma<&2, &2, XM.Bytes, xb1 =>
    K.P2(XSt.Steps(27n, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e1, rs1, xb1, bits)),
    K.P2({XE.Regs.rip(rs1) == H.W64(0, 4195163) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 0) == H.W64(0, _) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 11) == H.W64(0, 368) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs1, Stb.StackHdr.va(), Stb.StackHdr.va()),
    K.P2({St.Bytes.load64(xb1, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, _) : Word(64n)},
    K.P2(Wd.StoreRel(e1, xb1, s, nf, argc, tab),
    K.P2(Wd.FnWorld(e1, xb1, ss, n, w, a_idx, r_idx, ns),
    K.P2(St.CodeSame(xb1, Mc.Env.m0(e)),
         Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195163)))))))))))>>
  (ReadHdr.rs_end(XE.Regs.get(rs, 3), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), ku),
  (ReadHdr.xb(xb, b0, b1, b2, b3, ku),
  (hst_rs, ({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))),
    (St.load64.store64.eq(xb_w4, rsp8, H.W64(0, ku)), (sr1, (fw1, (cs1, hcall)))))))))))

def session.read_hdr.of4(bs4: Bs(), +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +inp: Bs(), +rbp: Word(64n),
  +ebs4: {XW.U64.to_bytes4(XW.U64.lo32(XW.U64.from_nat(List.length(&2, Word(8n), inp)))) == bs4 : Bs()},
  +e4len: {List.length(&2, Word(8n), bs4) == 4n : Nat},
  +h4of: OfBytes4Eq(bs4, H.bits(U32.from_nat(List.length(&2, Word(8n), inp)))),
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +ein: {Env.stdin(e) == List.append(&2, Word(8n), bs4, inp) : Bs()},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195061) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, XEl.Stack.rsp(), rbp),
  +sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  +fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb1: Mc.CodeSpan(Session.b1(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195061))) ->
  ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp):
  match bs4 e4len h4of ein:
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Nil{}}}}} _ hof ei:
      +ku = U32.from_nat(List.length(&2, Word(8n), inp))
      +ers = rs_of_pinned(rs, XEl.Stack.rsp(), rbp, H.W64(0, 4195061), erip, hpin)
      +pgo = session.read_hdr.go(e, xb, bits,
        XE.Regs.get(rs, 0), XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), rbp,
        XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11), XE.Regs.flags(rs),
        b0, b1, b2, b3, inp, ku, edep, ebatch, ei, hof, cs, hb1)
      +pw4 = Stb.write4_stack.preserves(e, xb, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, b0, b1, b2, b3, sr, fw)
      session.read_hdr.of4.pack(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, b0, b1, b2, b3, inp, rbp, ku, ers, {==}, cs, pgo, pw4)
    case Nil{} el _ _: K.zero.succ(ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp), 3n, el)
    case Con{_, Nil{}} el _ _: K.zero.succ(ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp), 2n, K.succ.inj(0n, 3n, el))
    case Con{_, Con{_, Nil{}}} el _ _: K.zero.succ(ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp), 1n, K.succ.inj(0n, 2n, K.succ.inj(1n, 3n, el)))
    case Con{_, Con{_, Con{_, Nil{}}}} el _ _: K.zero.succ(ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp), 0n, K.succ.inj(0n, 1n, K.succ.inj(1n, 2n, K.succ.inj(2n, 3n, el))))
    case Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}} el _ _:
      K.zero.succ(ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp), List.length(&2, Word(8n), rest),
        Equal.sym(Nat, 1n+List.length(&2, Word(8n), rest), 0n, K.succ.inj(1n+List.length(&2, Word(8n), rest), 0n, K.succ.inj(2n+List.length(&2, Word(8n), rest), 1n, K.succ.inj(3n+List.length(&2, Word(8n), rest), 2n, K.succ.inj(4n+List.length(&2, Word(8n), rest), 3n, el))))))

def session.read_hdr.of_lo(+w32: Word(32n), +ku: U32, ew: {w32 == H.bits(ku) : Word(32n)}) ->
  OfBytes4Eq(XW.U64.to_bytes4(w32), H.bits(ku)):
  %Equal.sym(Word(32n), w32, H.bits(ku), ew) : OfBytes4Eq(XW.U64.to_bytes4(_), H.bits(ku))
  of_bytes4.to_bytes4(H.bits(ku))

def session.read_hdr(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +argc: Word(64n), +tab: Ex.Wasm.Tab,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +inp: Bs(), +rbp: Word(64n),
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +ein: {Env.stdin(e) == XE.Frame.encode(inp) : Bs()},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195061) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, XEl.Stack.rsp(), rbp),
  +sr: Wd.StoreRel(e, xb, s, nf, argc, tab),
  +fw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb1: Mc.CodeSpan(Session.b1(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195061))) ->
  ReadHdrRes(e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp):
  +w32 = XW.U64.lo32(XW.U64.from_nat(List.length(&2, Word(8n), inp)))
  +bs4 = XW.U64.to_bytes4(w32)
  session.read_hdr.of4(bs4, e, rs, xb, bits, s, nf, argc, tab, ss, n, w, a_idx, r_idx, ns, inp, rbp,
    {==}, X.to_bytes4.len(w32),
    session.read_hdr.of_lo(w32, U32.from_nat(List.length(&2, Word(8n), inp)), lo32.from_nat(List.length(&2, Word(8n), inp))),
    edep, ebatch, ein, erip, hpin, sr, fw, cs, hb1)

# ---------------------------------------------------------------------------
# 2. Block 2: session.after_alloc (0x40035f -> OOM exit_1 / trap / 0x4003b0 Rt.run)
# ---------------------------------------------------------------------------

def jcc_oom_eq(oom: Bool, +q3: XE.State, +rs3: XE.Regs, +mem: XM.Mem, +pages: Word(64n), +grows: List<&2, Bool>,
  +calls: List<&2, Nat>, +bits: List<&2, Bool>, +sin: Bs(), +sout: Bs(), +mode: XE.Mode,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r3: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +ku: U32, +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl3: XW.Flags,
  +eq3: {q3 == XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode} : XE.State},
  +ers3: {rs3 == MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3) : XE.Regs}) ->
  {XE.Exec.jcc.if(oom, q3, XE.Regs.set_rip(rs3, H.W64(0, 4195183)), H.W64(0, 147)) ==
   XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, Bool.pick(Word(64n), oom, H.W64(0, 4195330), H.W64(0, 4195183)), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} : XE.Step}:
  match oom:
    case True{}:
      %Equal.sym(XE.State, q3, XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}, eq3) :
        {XE.Exec.jcc.if(True{}, _, XE.Regs.set_rip(rs3, H.W64(0, 4195183)), H.W64(0, 147)) ==
        XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195330), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} : XE.Step}
      %Equal.sym(XE.Regs, rs3, MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), ers3) :
        {XE.Exec.jcc.if(True{}, XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}, XE.Regs.set_rip(_, H.W64(0, 4195183)), H.W64(0, 147)) ==
        XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195330), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} : XE.Step}
      {==}
    case False{}:
      %Equal.sym(XE.State, q3, XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}, eq3) :
        {XE.Exec.jcc.if(False{}, _, XE.Regs.set_rip(rs3, H.W64(0, 4195183)), H.W64(0, 147)) ==
        XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195183), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} : XE.Step}
      %Equal.sym(XE.Regs, rs3, MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), ers3) :
        {XE.Exec.jcc.if(False{}, XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}, XE.Regs.set_rip(_, H.W64(0, 4195183)), H.W64(0, 147)) ==
        XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195183), fl3), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} : XE.Step}
      {==}

# Phase 2A (4 steps, 0x40035f..0x40036e): add rsp,8; pop r8; cmp rax,-1; je 0x400402
def AfterAlloc4.rs(+rs: XE.Regs, ku: U32, rip: Word(64n)) -> XE.Regs:
  +rax = XE.Regs.get(rs, 0)
  +neg1 = XW.U64.sext8(Sd.Byte.from_u32(255))
  MkRs(rax, XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), XE.Regs.get(rs, 3), XEl.Stack.rsp(), Stb.StackHdr.va(),
    XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), H.W64(0, ku), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
    rip, XW.Flags.sub(64n, rax, neg1, Word.sub(64n, rax, neg1)))

def session.after_alloc.head(+oom: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ku: U32,
  +eoom: {XW.U64.eq(XE.Regs.get(rs, 0), XW.U64.sext8(Sd.Byte.from_u32(255))) == oom : Bool},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195167) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, Stb.StackHdr.va(), Stb.StackHdr.va()),
  +hpop: {St.Bytes.load64(xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, ku) : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb2: Mc.CodeSpan(Session.b2(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195167))) ->
  XSt.Steps(4n, Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, AfterAlloc4.rs(rs, ku, Bool.pick(Word(64n), oom, H.W64(0, 4195330), H.W64(0, 4195183))), xb, bits)):
  match e edep ebatch cs hb2:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb cs0 hb20:
      +ers = rs_of_pinned(rs, Stb.StackHdr.va(), Stb.StackHdr.va(), H.W64(0, 4195167), erip, hpin)
      +r0 = XE.Regs.get(rs, 0)
      +r1 = XE.Regs.get(rs, 1)
      +r2 = XE.Regs.get(rs, 2)
      +r3 = XE.Regs.get(rs, 3)
      +r6 = XE.Regs.get(rs, 6)
      +r7 = XE.Regs.get(rs, 7)
      +r8 = XE.Regs.get(rs, 8)
      +r9 = XE.Regs.get(rs, 9)
      +r10 = XE.Regs.get(rs, 10)
      +r11 = XE.Regs.get(rs, 11)
      +fl = XE.Regs.flags(rs)
      +rsp0 = XEl.Stack.rsp()
      +rsp16 = Stb.StackHdr.va()
      +rsp8 = Word.sub(64n, rsp0, H.W64(0, 8))
      +neg1 = XW.U64.sext8(Sd.Byte.from_u32(255))
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +i0 = By.Puts([72, 131, 196, 8], Nil{})
      +i1 = By.Puts([65, 88], Nil{})
      +i2 = By.Puts([72, 131, 248, 255], Nil{})
      +i3 = By.Puts([15, 132, 147, 0, 0, 0], Nil{})
      +rest = By.Puts([
        65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218,
        49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99,
        72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30
      ], Nil{})
      +t2 = K.app(Word(8n), i3, rest)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195167), hb20)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195167), H.W64(0, 4195171), {==}, hb20)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195171), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195171), H.W64(0, 4195173), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195173), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195173), H.W64(0, 4195177), {==}, c2)
      +h3 = XS0.cs.l(i3, rest, bss, lo, hi, m0, H.W64(0, 4195177), c3)
      +fl1 = XW.Flags.add(64n, rsp16, H.W64(0, 8), rsp8)
      +fl3 = XW.Flags.sub(64n, r0, neg1, Word.sub(64n, r0, neg1))
      +rip4 = Bool.pick(Word(64n), oom, H.W64(0, 4195330), H.W64(0, 4195183))
      +rs0 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195167), fl)
      +rs1 = MkRs(r0, r1, r2, r3, rsp8, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195171), fl1)
      +rs2 = MkRs(r0, r1, r2, r3, rsp0, rsp16, r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195173), fl1)
      +rs3 = MkRs(r0, r1, r2, r3, rsp0, rsp16, r6, r7, H.W64(0, ku), r9, r10, r11, H.W64(0, 4195177), fl3)
      +rs4 = MkRs(r0, r1, r2, r3, rsp0, rsp16, r6, r7, H.W64(0, ku), r9, r10, r11, rip4, fl3)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +hcan_l8 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp8, H.W64(0, 8), True{}, False{}, {==})
      +hld8: {XM.Mem.load_u64(mem, rsp8) == Some{H.W64(0, ku)} : Maybe<&2, Word(64n)>} =
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp8, H.W64(0, 8), True{}, False{}, False{}), True{}, hcan_l8) :
          {XM.Mem.load_u64.if(_, xb, rsp8) == Some{H.W64(0, ku)} : Maybe<&2, Word(64n)>};
         Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z}, St.Bytes.load64(xb, rsp8), H.W64(0, ku), hpop))
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 196, 8], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 8)}, {==}, cs0, h0, +t => {==}, {==})
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(65), By.Puts([88], Nil{}), 13n, 2n,
        XS.Instr.pop{8}, {==}, cs0, h1, +t => {==},
        (%Equal.sym(Maybe<&2, Word(64n)>, XM.Mem.load_u64(mem, rsp8), Some{H.W64(0, ku)}, hld8) :
          {XE.Exec.pop.of(q1, XE.Regs.set_rip(rs1, H.W64(0, 4195173)), mem, 8, rsp0, _) == XE.Step.next{q2} : XE.Step}; {==}))
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 248, 255], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, neg1}, {==}, cs0, h2, +t => {==}, {==})
      +econd: {XW.Cond.holds(XW.Cond.e{}, fl3) == oom : Bool} =
        Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, fl3), XW.U64.eq(r0, neg1), oom, u64_cmp_eq_bool(r0, neg1), eoom)
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(15), By.Puts([132, 147, 0, 0, 0], Nil{}), 9n, 6n,
        XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 147)}, {==}, cs0, h3, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, fl3), oom, econd) :
          {XE.Exec.jcc.if(_, q3, XE.Regs.set_rip(rs3, H.W64(0, 4195183)), H.W64(0, 147)) == XE.Step.next{q4} : XE.Step};
         jcc_oom_eq(oom, q3, rs3, mem, pages, grows, calls, bits, sin, sout, mode, r0, r1, r2, r3, r6, r7, ku, r9, r10, r11, fl3, {==}, {==})))
      +hst4 = XSt.steps.trans(1n, 3n, q0, q1, q4, s0, XSt.steps.trans(1n, 2n, q1, q2, q4, s1, XSt.steps.trans(1n, 1n, q2, q3, q4, s2, s3)))
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : XSt.Steps(4n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits),
        Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, AfterAlloc4.rs(rs, ku, rip4), xb, bits))
      %Equal.sym(Nat, depth, 0n, ed) : XSt.Steps(4n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits),
        Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, AfterAlloc4.rs(rs, ku, rip4), xb, bits))
      %Equal.sym(XE.Regs, rs, rs0, ers) : XSt.Steps(4n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}, _, xb, bits),
        Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}, AfterAlloc4.rs(rs, ku, rip4), xb, bits))
      hst4

# Phase 2B (OOM): 7 steps from 0x40035f to Step.exit{1}
def session.after_alloc.oom(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>, +ku: U32,
  +eoom: {XW.U64.eq(XE.Regs.get(rs, 0), XW.U64.sext8(Sd.Byte.from_u32(255))) == True{} : Bool},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195167) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, Stb.StackHdr.va(), Stb.StackHdr.va()),
  +hpop: {St.Bytes.load64(xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, ku) : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb2: Mc.CodeSpan(Session.b2(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195167)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195326))) ->
  XS0.ExitRes(7n, Mc.StateOf(e, rs, xb, bits), XW.U64.one(), Env.stdout(e), Env.mode(e)):
  match e edep ebatch cs hb2 hc_ex:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb cs0 hb20 hex0:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : XS0.ExitRes(7n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits), XW.U64.one(), sout, mode)
      %Equal.sym(Nat, depth, 0n, ed) : XS0.ExitRes(7n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits), XW.U64.one(), sout, mode)
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}
      +h41: XSt.Steps(4n, Mc.StateOf(e0, rs, xb, bits), Mc.StateOf(e0, AfterAlloc4.rs(rs, ku, H.W64(0, 4195330)), xb, bits)) =
        session.after_alloc.head(True{}, e0, rs, xb, bits, ku, eoom, {==}, {==}, erip, hpin, hpop, cs0, hb20)
      +ex = XS0.exit_1(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi, m0, AfterAlloc4.rs(rs, ku, H.W64(0, 4195330)), xb, nxt, 0n, pages, grows, calls, bits, sin, sout, mode, {==}, cs0, hex0)
      exit_res.prepend(4n, 3n, Mc.StateOf(e0, rs, xb, bits), Mc.StateOf(e0, AfterAlloc4.rs(rs, ku, H.W64(0, 4195330)), xb, bits), XW.U64.one(), sout, mode, h41, ex)

# Phase 2C (tail at 0x4003a4 -> 0x4003b0, 3 steps): mov rax,r9; mov rcx,r8; mov r11d,0x180
def session.after_alloc.tail(+vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r3: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +ku: U32, +addr_lo: U32, +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sin: Bs(), +sout: Bs(), +mode: XE.Mode,
  +cs: St.CodeSame(xb, m0),
  +hb2: Mc.CodeSpan(Session.b2(), bss, lo, hi, m0, H.W64(0, 4195167))) ->
  K.P2(
    XSt.Steps(3n,
      XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, r11, H.W64(0, 4195236), fl),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode},
      XE.State{MkRs(H.W64(0, addr_lo), H.W64(0, ku), r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, H.W64(0, 384), H.W64(0, 4195248), fl),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}),
    Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195248))):
  +pre = By.Puts([
    72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0,
    65, 137, 193, 49, 219, 76, 57, 195, 115, 43, 49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218,
    49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99,
    72, 1, 195, 235, 208
  ], Nil{})
  +i0 = By.Puts([76, 137, 200], Nil{})
  +i1 = By.Puts([76, 137, 193], Nil{})
  +i2 = By.Puts([65, 187, 128, 1, 0, 0], Nil{})
  +icall = By.Puts([67, 255, 20, 30], Nil{})
  +t1 = K.app(Word(8n), i2, icall)
  +t0 = K.app(Word(8n), i1, t1)
  +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195167), H.W64(0, 4195236), {==}, hb2)
  +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195236), c0)
  +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195236), H.W64(0, 4195239), {==}, c0)
  +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195239), c1)
  +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195239), H.W64(0, 4195242), {==}, c1)
  +h2 = XS0.cs.l(i2, icall, bss, lo, hi, m0, H.W64(0, 4195242), c2)
  +hcall = XS0.cs.r(i2, icall, bss, lo, hi, m0, H.W64(0, 4195242), H.W64(0, 4195248), {==}, c2)
  +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +rs0 = MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, r11, H.W64(0, 4195236), fl)
  +rs1 = MkRs(H.W64(0, addr_lo), r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, r11, H.W64(0, 4195239), fl)
  +rs2 = MkRs(H.W64(0, addr_lo), H.W64(0, ku), r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, r11, H.W64(0, 4195242), fl)
  +rs3 = MkRs(H.W64(0, addr_lo), H.W64(0, ku), r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, H.W64(0, ku), H.W64(0, addr_lo), r10, H.W64(0, 384), H.W64(0, 4195248), fl)
  +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(76), By.Puts([137, 200], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{0}, XS.Op.reg{9}}, {==}, cs, h0, +t => {==}, {==})
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(76), By.Puts([137, 193], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{1}, XS.Op.reg{8}}, {==}, cs, h1, +t => {==}, {==})
  +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(65), By.Puts([187, 128, 1, 0, 0], Nil{}), 9n, 6n, XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{11}, H.W64(0, 384)}, {==}, cs, h2, +t => {==}, {==})
  (XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2)), hcall)

# Phase 2D: from 0x40036f (after head, rax != -1) to 0x4003b0 (empty input: 7 steps, total 11 steps)
def AfterAllocRunRes(+steps: Nat, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +addr_lo: U32, +ku: U32, +xb_end: XM.Bytes) -> Data:
  +e1 = Stb.Env.with_io(e, Nil{}, Env.stdout(e), Env.mode(e))
  Sigma<&2, &2, XE.Regs, rs1 =>
    K.P2(XSt.Steps(steps, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e1, rs1, xb_end, bits)),
    K.P2({XE.Regs.rip(rs1) == H.W64(0, 4195248) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 0) == H.W64(0, addr_lo) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 1) == H.W64(0, ku) : Word(64n)},
    K.P2({XE.Regs.get(rs1, 11) == H.W64(0, 384) : Word(64n)},
    K.P2(Iv.PinnedRegs(rs1, XEl.Stack.rsp(), Stb.StackHdr.va()),
         Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
           Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195248))))))))>

def session.after_alloc.empty(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +addr_hi: U32, +addr_lo: U32,
  +er0: {XE.Regs.get(rs, 0) == H.W64(addr_hi, addr_lo) : Word(64n)},
  +eoom: {XW.U64.eq(XE.Regs.get(rs, 0), XW.U64.sext8(Sd.Byte.from_u32(255))) == False{} : Bool},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +ein: {Env.stdin(e) == Nil{} : Bs()},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195167) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, Stb.StackHdr.va(), Stb.StackHdr.va()),
  +hpop: {St.Bytes.load64(xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, 0) : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb2: Mc.CodeSpan(Session.b2(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195167))) ->
  AfterAllocRunRes(11n, e, rs, xb, bits, addr_lo, 0, xb):
  match e edep ebatch ein cs hb2:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb ei cs0 hb20:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : AfterAllocRunRes(11n, Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits, addr_lo, 0, xb)
      %Equal.sym(Nat, depth, 0n, ed) : AfterAllocRunRes(11n, Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits, addr_lo, 0, xb)
      %Equal.sym(Bs(), sin, Nil{}, ei) : AfterAllocRunRes(11n, Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, _, sout, mode}, rs, xb, bits, addr_lo, 0, xb)
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, Nil{}, sout, mode}
      +h41: XSt.Steps(4n, Mc.StateOf(e0, rs, xb, bits), Mc.StateOf(e0, AfterAlloc4.rs(rs, 0, H.W64(0, 4195183)), xb, bits)) =
        session.after_alloc.head(False{}, e0, rs, xb, bits, 0, eoom, {==}, {==}, erip, hpin, hpop, cs0, hb20)
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
      +z = XW.U64.zero()
      +r0 = XE.Regs.get(rs, 0)
      +r1 = XE.Regs.get(rs, 1)
      +r2 = XE.Regs.get(rs, 2)
      +r3 = XE.Regs.get(rs, 3)
      +r6 = XE.Regs.get(rs, 6)
      +r7 = XE.Regs.get(rs, 7)
      +r9 = XE.Regs.get(rs, 9)
      +r10 = XE.Regs.get(rs, 10)
      +r11 = XE.Regs.get(rs, 11)
      +pre = By.Puts([72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0], Nil{})
      +i0 = By.Puts([65, 137, 193], Nil{})
      +i1 = By.Puts([49, 219], Nil{})
      +i2 = By.Puts([76, 57, 195], Nil{})
      +i3 = By.Puts([115, 43], Nil{})
      +rest = By.Puts([
        49, 255, 75, 141, 52, 12, 72, 1, 222, 76, 137, 194, 72, 41, 218,
        49, 192, 15, 5, 72, 133, 192, 116, 113, 72, 131, 248, 252, 116, 221, 72, 61, 1, 240, 255, 255, 115, 99,
        72, 1, 195, 235, 208, 76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30
      ], Nil{})
      +t2 = K.app(Word(8n), i3, rest)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195167), H.W64(0, 4195183), {==}, hb20)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195183), c0)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195183), H.W64(0, 4195186), {==}, c0)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195186), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195186), H.W64(0, 4195188), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195188), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195188), H.W64(0, 4195191), {==}, c2)
      +h3 = XS0.cs.l(i3, rest, bss, lo, hi, m0, H.W64(0, 4195191), c3)
      +fl0 = XW.Flags.sub(64n, r0, XW.U64.sext8(Sd.Byte.from_u32(255)), Word.sub(64n, r0, XW.U64.sext8(Sd.Byte.from_u32(255))))
      +fl2 = XW.Flags.logic(32n, Word.zero(32n))
      +fl3 = XW.Flags.sub(64n, z, z, z)
      +rs0 = AfterAlloc4.rs(rs, 0, H.W64(0, 4195183))
      +rs1 = MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195186), fl0)
      +rs2 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195188), fl2)
      +rs3 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195191), fl3)
      +rs4 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195236), fl3)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +ezext: {XW.U64.zext32(r0) == H.W64(0, addr_lo) : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.zext32(r0), XW.U64.zext32(H.W64(addr_hi, addr_lo)), H.W64(0, addr_lo),
          Equal.cong(Word(64n), Word(64n), x => XW.U64.zext32(x), r0, H.W64(addr_hi, addr_lo), er0), u64_zext32_lo(addr_hi, addr_lo))
      +ezext2: {XW.U64.zext32(XW.U64.zext32(r0)) == H.W64(0, addr_lo) : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.zext32(XW.U64.zext32(r0)), XW.U64.zext32(H.W64(0, addr_lo)), H.W64(0, addr_lo),
          Equal.cong(Word(64n), Word(64n), x => XW.U64.zext32(x), XW.U64.zext32(r0), H.W64(0, addr_lo), ezext), u64_zext32_lo(0, addr_lo))
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(65), By.Puts([137, 193], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{9}, XS.Op.reg{0}}, {==}, cs0, h0, +t => {==},
        (%Equal.sym(Word(64n), XW.U64.zext32(XW.U64.zext32(r0)), H.W64(0, addr_lo), ezext2) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, _, r10, r11, H.W64(0, 4195186), fl0), mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q1} : XE.Step}; {==}))
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([219], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs0, h1, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r3)), XW.U64.lo32(XW.U64.zext32(r3))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r3)))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195188), XW.Flags.logic(32n, _)), mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q2} : XE.Step}; {==}))
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([57, 195], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{8}}, {==}, cs0, h2, +t => {==}, {==})
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([43], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 43)}, {==}, cs0, h3, +t => {==}, {==})
      +rs_end = MkRs(H.W64(0, addr_lo), z, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, z, H.W64(0, addr_lo), r10, H.W64(0, 384), H.W64(0, 4195248), fl3)
      +q_end: XE.State = XE.State{rs_end, mem, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +pt = session.after_alloc.tail(vk, bss, lo, hi, m0, r0, r1, r2, z, r6, r7, 0, addr_lo, r10, r11, fl3, xb, nxt, pages, grows, calls, bits, Nil{}, sout, mode, cs0, hb20)
      +hst_t = K.p2.fst(XSt.Steps(3n, q4, q_end), Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195248)), pt)
      +hcall = K.p2.snd(XSt.Steps(3n, q4, q_end), Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195248)), pt)
      +hst_mid = XSt.steps.trans(1n, 6n, q0, q1, q_end, s0, XSt.steps.trans(1n, 5n, q1, q2, q_end, s1, XSt.steps.trans(1n, 4n, q2, q3, q_end, s2, XSt.steps.trans(1n, 3n, q3, q4, q_end, s3, hst_t))))
      (rs_end, (XSt.steps.trans(4n, 7n, Mc.StateOf(e0, rs, xb, bits), q0, q_end, h41, hst_mid),
        ({==}, ({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), hcall)))))))

def session.after_alloc.nonempty.split(can: Bool,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0: Word(64n), +p1: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sout: Bs(), +mode: XE.Mode, +rs: XE.Regs, +xb: XM.Bytes, +addr_lo: U32, +inp: Bs(), +ku: U32,
  +r10: Word(64n), +fl2: XW.Flags,
  +hfit: {N.fits(32n, List.length(&2, Word(8n), inp)) == True{} : Bool},
  +hne0: {U32.is_eq(ku, 0) == False{} : Bool},
  +ew64_len: {XW.U64.from_nat(List.length(&2, Word(8n), inp)) == H.W64(0, ku) : Word(64n)},
  +cs0: St.CodeSame(xb, m0),
  +hb20: Mc.CodeSpan(Session.b2(), bss, lo, hi, m0, H.W64(0, 4195167)),
  +h2: Mc.CodeSpan(By.Puts([76, 57, 195], Nil{}), bss, lo, hi, m0, H.W64(0, 4195188)),
  +h3: Mc.CodeSpan(By.Puts([115, 43], Nil{}), bss, lo, hi, m0, H.W64(0, 4195191)),
  +h11: Mc.CodeSpan(By.Puts([72, 133, 192], Nil{}), bss, lo, hi, m0, H.W64(0, 4195212)),
  +h12: Mc.CodeSpan(By.Puts([116, 113], Nil{}), bss, lo, hi, m0, H.W64(0, 4195215)),
  +h13: Mc.CodeSpan(By.Puts([72, 131, 248, 252], Nil{}), bss, lo, hi, m0, H.W64(0, 4195217)),
  +h14: Mc.CodeSpan(By.Puts([116, 221], Nil{}), bss, lo, hi, m0, H.W64(0, 4195221)),
  +h15: Mc.CodeSpan(By.Puts([72, 61, 1, 240, 255, 255], Nil{}), bss, lo, hi, m0, H.W64(0, 4195223)),
  +h16: Mc.CodeSpan(By.Puts([115, 99], Nil{}), bss, lo, hi, m0, H.W64(0, 4195229)),
  +h17: Mc.CodeSpan(By.Puts([72, 1, 195], Nil{}), bss, lo, hi, m0, H.W64(0, 4195231)),
  +h18: Mc.CodeSpan(By.Puts([235, 208], Nil{}), bss, lo, hi, m0, H.W64(0, 4195234)),
  +hst14: XSt.Steps(14n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode}, rs, xb, bits),
    XE.State{MkRs(XW.U64.zero(), XE.Regs.get(rs, 1), H.W64(0, ku), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, addr_lo), XW.U64.zero(), H.W64(0, ku), H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2),
      XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, inp, sout, mode}),
  +e_sys10: {XE.Exec.step(XE.State{MkRs(XW.U64.zero(), XE.Regs.get(rs, 1), H.W64(0, ku), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, addr_lo), XW.U64.zero(), H.W64(0, ku), H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2),
      XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, inp, sout, mode}) ==
    XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}), XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), xb, nxt, H.W64(512, addr_lo), inp),
      XE.State{XE.Regs.set_rip(MkRs(XW.U64.zero(), XE.Regs.get(rs, 1), H.W64(0, ku), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, addr_lo), XW.U64.zero(), H.W64(0, ku), H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2), H.W64(0, 4195212)),
        XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, inp, sout, mode},
      XE.Regs.set_rip(MkRs(XW.U64.zero(), XE.Regs.get(rs, 1), H.W64(0, ku), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, addr_lo), XW.U64.zero(), H.W64(0, ku), H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2), H.W64(0, 4195212)),
      List.length(&2, Word(8n), inp), Nil{}) : XE.Step},
  +ecan1: {XM.Vmas.can(XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0, p1}, bss, lo, hi), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == can : Bool}) ->
  Bool.pick(Data, can,
    AfterAllocRunRes(28n, Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode}, rs, xb, bits, addr_lo, ku, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))),
    Sigma<&2, &2, XE.State, s_pre => K.P2(XSt.Steps(14n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode}, rs, xb, bits), s_pre), {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>):
  match can ecan1:
    case False{} ecan_f:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +z = XW.U64.zero()
      +kw = H.W64(0, ku)
      +hva = H.W64(512, addr_lo)
      +rs10 = MkRs(z, XE.Regs.get(rs, 1), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2)
      +q10: XE.State = XE.State{rs10, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      (q10, (hst14, Equal.trans(XE.Step, XE.Exec.step(q10),
        XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}),
        XE.Step.trap{}, e_sys10,
        (%Equal.sym(Bool, XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), False{}, ecan_f) :
          {XE.Sys.read.done(XM.Mem.store_bytes.if(_, vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) == XE.Step.trap{} : XE.Step}; {==}))))
    case True{} ecan_t:
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode}
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +z = XW.U64.zero()
      +kw = H.W64(0, ku)
      +hva = H.W64(512, addr_lo)
      +rs10 = MkRs(z, XE.Regs.get(rs, 1), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, XE.Regs.get(rs, 11), H.W64(0, 4195210), fl2)
      +q10: XE.State = XE.State{rs10, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +xb1 = XM.Bytes.write_list(inp, xb, hva)
      +cs1: St.CodeSame(xb1, m0) = code_same.write_list_512(inp, addr_lo, xb, m0, hfit, cs0)
      +m1: XM.Mem = XM.Mem{vs, xb1, nxt}
      +fl12 = XW.Flags.logic(64n, kw)
      +fl14 = XW.Flags.sub(64n, kw, XW.U64.sext8(Sd.Byte.from_u32(252)), Word.sub(64n, kw, XW.U64.sext8(Sd.Byte.from_u32(252))))
      +fl16 = XW.Flags.sub(64n, kw, XW.U64.sext32(H.bits(4294963201)), Word.sub(64n, kw, XW.U64.sext32(H.bits(4294963201))))
      +fl18 = XW.Flags.add(64n, z, kw, kw)
      +fl20 = XW.Flags.sub(64n, kw, kw, z)
      +rs11 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195212), fl2)
      +rs12 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195215), fl12)
      +rs13 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195217), fl12)
      +rs14 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195221), fl14)
      +rs15 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195223), fl14)
      +rs16 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195229), fl16)
      +rs17 = MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195231), fl16)
      +rs18 = MkRs(kw, H.W64(0, 4195212), kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195234), fl18)
      +rs19 = MkRs(kw, H.W64(0, 4195212), kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195188), fl18)
      +rs20 = MkRs(kw, H.W64(0, 4195212), kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195191), fl20)
      +rs21 = MkRs(kw, H.W64(0, 4195212), kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195236), fl20)
      +q11: XE.State = XE.State{rs11, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q12: XE.State = XE.State{rs12, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q13: XE.State = XE.State{rs13, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q14: XE.State = XE.State{rs14, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q15: XE.State = XE.State{rs15, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q16: XE.State = XE.State{rs16, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q17: XE.State = XE.State{rs17, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q18: XE.State = XE.State{rs18, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q19: XE.State = XE.State{rs19, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q20: XE.State = XE.State{rs20, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +q21: XE.State = XE.State{rs21, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +s10 = XSt.steps.one(q10, q11,
        Equal.trans(XE.Step, XE.Exec.step(q10),
          XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}),
          XE.Step.next{q11}, e_sys10,
          (%Equal.sym(Bool, XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), True{}, ecan_t) :
            {XE.Sys.read.done(XM.Mem.store_bytes.if(_, vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) == XE.Step.next{q11} : XE.Step};
           %Equal.sym(Word(64n), XW.U64.from_nat(List.length(&2, Word(8n), inp)), kw, ew64_len) :
            {XE.Step.next{XE.State{MkRs(_, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195212), fl2), m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q11} : XE.Step}; {==})))
      +s11 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs11, xb1, nxt, 0n, rs12, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([133, 192], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{0}, XS.Op.reg{0}}, {==}, cs1, h11, +t => {==},
        (%Equal.sym(Word(64n), Word.and(64n, kw, kw), kw, X.and.self(64n, kw)) :
          {XE.Step.next{XE.State{MkRs(kw, H.W64(0, 4195212), kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195215), XW.Flags.logic(64n, _)), m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q12} : XE.Step}; {==}))
      +s12 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs12, xb1, nxt, 0n, rs13, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([113], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 113)}, {==}, cs1, h12, +t => {==},
        (%Equal.sym(Bool, Sd.Word.is_zero(64n, kw), False{}, XS0.is_zero.w64_lo(ku, hne0)) :
          {XE.Exec.jcc.if(_, q12, rs13, H.W64(0, 113)) == XE.Step.next{q13} : XE.Step}; {==}))
      +s13 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs13, xb1, nxt, 0n, rs14, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 248, 252], Nil{}), 11n, 4n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext8(Sd.Byte.from_u32(252))}, {==}, cs1, h13, +t => {==}, {==})
      +s14 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs14, xb1, nxt, 0n, rs15, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([221], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.e{}, XW.U64.sext8(Sd.Byte.from_u32(221))}, {==}, cs1, h14, +t => {==},
        (%Equal.sym(Bool, Sd.Word.is_zero(64n, Word.sub(64n, kw, XW.U64.sext8(Sd.Byte.from_u32(252)))), False{}, XS0.sub_neg4_nz(ku)) :
          {XE.Exec.jcc.if(_, q14, rs15, XW.U64.sext8(Sd.Byte.from_u32(221))) == XE.Step.next{q15} : XE.Step}; {==}))
      +s15 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs15, xb1, nxt, 0n, rs16, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([61, 1, 240, 255, 255], Nil{}), 9n, 6n,
        XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{0}, XW.U64.sext32(H.bits(4294963201))}, {==}, cs1, h15, +t => {==}, {==})
      +s16 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs16, xb1, nxt, 0n, rs17, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([99], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 99)}, {==}, cs1, h16, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ae{}, fl16), False{}, w64_lt_neg4095(ku)) :
          {XE.Exec.jcc.if(_, q16, rs17, H.W64(0, 99)) == XE.Step.next{q17} : XE.Step}; {==}))
      +s17 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs17, xb1, nxt, 0n, rs18, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([1, 195], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{0}}, {==}, cs1, h17, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, z, kw), kw, u64_add_zero_l(kw)) :
          {XE.Step.next{XE.State{MkRs(kw, H.W64(0, 4195212), kw, _, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195234), XW.Flags.add(64n, z, kw, _)), m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q18} : XE.Step}; {==}))
      +s18 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs18, xb1, nxt, 0n, rs19, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(235), By.Puts([208], Nil{}), 13n, 2n,
        XS.Instr.jmp_rel{XW.U64.sext8(Sd.Byte.from_u32(208))}, {==}, cs1, h18, +t => {==}, {==})
      +s19 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs19, xb1, nxt, 0n, rs20, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([57, 195], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{8}}, {==}, cs1, h2, +t => {==},
        (%Equal.sym(Word(64n), Word.sub(64n, kw, kw), z, XS0.word.sub.self(64n, kw)) :
          {XE.Step.next{XE.State{MkRs(kw, H.W64(0, 4195212), kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, z, H.W64(0, 4195191), XW.Flags.sub(64n, kw, kw, _)), m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}} == XE.Step.next{q20} : XE.Step}; {==}))
      +s20 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs20, xb1, nxt, 0n, rs21, xb1, nxt, 0n, vk, pages, grows, calls, bits, Nil{}, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([43], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 43)}, {==}, cs1, h3, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ae{}, fl20), True{},
          (%Equal.sym(Word(64n), Word.sub(64n, kw, kw), z, XS0.word.sub.self(64n, kw)) : {XW.Cond.holds(XW.Cond.ae{}, XW.Flags.sub(64n, kw, kw, _)) == True{} : Bool}; u64_cmp_self_ae(kw))) :
          {XE.Exec.jcc.if(_, q20, XE.Regs.set_rip(rs20, H.W64(0, 4195193)), H.W64(0, 43)) == XE.Step.next{q21} : XE.Step}; {==}))
      +rs_end = MkRs(H.W64(0, addr_lo), kw, kw, kw, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, H.W64(0, 384), H.W64(0, 4195248), fl20)
      +q_end: XE.State = XE.State{rs_end, m1, 0n, pages, grows, calls, bits, Nil{}, sout, mode}
      +pt = session.after_alloc.tail(vk, bss, lo, hi, m0, kw, H.W64(0, 4195212), kw, kw, hva, z, ku, addr_lo, r10, z, fl20, xb1, nxt, pages, grows, calls, bits, Nil{}, sout, mode, cs1, hb20)
      +hst_t = K.p2.fst(XSt.Steps(3n, q21, q_end), Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195248)), pt)
      +hcall = K.p2.snd(XSt.Steps(3n, q21, q_end), Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)], bss, lo, hi, m0, H.W64(0, 4195248)), pt)
      +hst_post =
        XSt.steps.trans(1n, 13n, q10, q11, q_end, s10,
        XSt.steps.trans(1n, 12n, q11, q12, q_end, s11,
        XSt.steps.trans(1n, 11n, q12, q13, q_end, s12,
        XSt.steps.trans(1n, 10n, q13, q14, q_end, s13,
        XSt.steps.trans(1n, 9n, q14, q15, q_end, s14,
        XSt.steps.trans(1n, 8n, q15, q16, q_end, s15,
        XSt.steps.trans(1n, 7n, q16, q17, q_end, s16,
        XSt.steps.trans(1n, 6n, q17, q18, q_end, s17,
        XSt.steps.trans(1n, 5n, q18, q19, q_end, s18,
        XSt.steps.trans(1n, 4n, q19, q20, q_end, s19,
        XSt.steps.trans(1n, 3n, q20, q21, q_end, s20, hst_t)))))))))))
      (rs_end, (XSt.steps.trans(14n, 14n, Mc.StateOf(e0, rs, xb, bits), q10, q_end, hst14, hst_post),
        ({==}, ({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), hcall)))))))

# Phase 2E (non-empty input, k > 0): splits on Vmas.can(vs, H.W64(512, addr_lo), H.W64(0, ku), F, T, F):
#   False -> 14 steps to Step.trap{}
#   True  -> 28 steps to 0x4003b0 with xb_end = XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))
def session.after_alloc.nonempty(can: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +addr_hi: U32, +addr_lo: U32, +inp: Bs(), +ku: U32,
  +ecan: {XM.Vmas.can(Mc.Env.vmas(e), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == can : Bool},
  +eku: {U32.from_nat(List.length(&2, Word(8n), inp)) == ku : U32},
  +hfit: {N.fits(32n, List.length(&2, Word(8n), inp)) == True{} : Bool},
  +hne0: {U32.is_eq(ku, 0) == False{} : Bool},
  +er0: {XE.Regs.get(rs, 0) == H.W64(addr_hi, addr_lo) : Word(64n)},
  +eoom: {XW.U64.eq(XE.Regs.get(rs, 0), XW.U64.sext8(Sd.Byte.from_u32(255))) == False{} : Bool},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +ein: {Env.stdin(e) == inp : Bs()},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195167) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, Stb.StackHdr.va(), Stb.StackHdr.va()),
  +hpop: {St.Bytes.load64(xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == H.W64(0, ku) : Word(64n)},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb2: Mc.CodeSpan(Session.b2(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195167))) ->
  Bool.pick(Data, can,
    AfterAllocRunRes(28n, e, rs, xb, bits, addr_lo, ku, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))),
    Sigma<&2, &2, XE.State, s_pre => K.P2(XSt.Steps(14n, Mc.StateOf(e, rs, xb, bits), s_pre), {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>):
  match e ecan edep ebatch ein cs hb2:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ec0 ed eb ei cs0 hb20:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : Bool.pick(Data, can,
        AfterAllocRunRes(28n, Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits, addr_lo, ku, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))),
        Sigma<&2, &2, XE.State, s_pre => K.P2(XSt.Steps(14n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits), s_pre), {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>)
      %Equal.sym(Nat, depth, 0n, ed) : Bool.pick(Data, can,
        AfterAllocRunRes(28n, Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits, addr_lo, ku, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))),
        Sigma<&2, &2, XE.State, s_pre => K.P2(XSt.Steps(14n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits), s_pre), {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>)
      %Equal.sym(Bs(), sin, inp, ei) : Bool.pick(Data, can,
        AfterAllocRunRes(28n, Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, _, sout, mode}, rs, xb, bits, addr_lo, ku, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo))),
        Sigma<&2, &2, XE.State, s_pre => K.P2(XSt.Steps(14n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, _, sout, mode}, rs, xb, bits), s_pre), {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step})>)
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, inp, sout, mode}
      +h41: XSt.Steps(4n, Mc.StateOf(e0, rs, xb, bits), Mc.StateOf(e0, AfterAlloc4.rs(rs, ku, H.W64(0, 4195183)), xb, bits)) =
        session.after_alloc.head(False{}, e0, rs, xb, bits, ku, eoom, {==}, {==}, erip, hpin, hpop, cs0, hb20)
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +ecan1: {XM.Vmas.can(vs, H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == can : Bool} =
        (%eb : {XM.Vmas.can(XMm.Vmas.of(_, p0, p1, bss, lo, hi), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == can : Bool}; ec0)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +z = XW.U64.zero()
      +kw = H.W64(0, ku)
      +hva = H.W64(512, addr_lo)
      +r0 = XE.Regs.get(rs, 0)
      +r1 = XE.Regs.get(rs, 1)
      +r2 = XE.Regs.get(rs, 2)
      +r3 = XE.Regs.get(rs, 3)
      +r6 = XE.Regs.get(rs, 6)
      +r7 = XE.Regs.get(rs, 7)
      +r10 = XE.Regs.get(rs, 10)
      +r11 = XE.Regs.get(rs, 11)
      +pre = By.Puts([72, 131, 196, 8, 65, 88, 72, 131, 248, 255, 15, 132, 147, 0, 0, 0], Nil{})
      +i0 = By.Puts([65, 137, 193], Nil{})
      +i1 = By.Puts([49, 219], Nil{})
      +i2 = By.Puts([76, 57, 195], Nil{})
      +i3 = By.Puts([115, 43], Nil{})
      +i4 = By.Puts([49, 255], Nil{})
      +i5 = By.Puts([75, 141, 52, 12], Nil{})
      +i6 = By.Puts([72, 1, 222], Nil{})
      +i7 = By.Puts([76, 137, 194], Nil{})
      +i8 = By.Puts([72, 41, 218], Nil{})
      +i9 = By.Puts([49, 192], Nil{})
      +i10 = By.Puts([15, 5], Nil{})
      +i11 = By.Puts([72, 133, 192], Nil{})
      +i12 = By.Puts([116, 113], Nil{})
      +i13 = By.Puts([72, 131, 248, 252], Nil{})
      +i14 = By.Puts([116, 221], Nil{})
      +i15 = By.Puts([72, 61, 1, 240, 255, 255], Nil{})
      +i16 = By.Puts([115, 99], Nil{})
      +i17 = By.Puts([72, 1, 195], Nil{})
      +i18 = By.Puts([235, 208], Nil{})
      +tail_bs = By.Puts([76, 137, 200, 76, 137, 193, 65, 187, 128, 1, 0, 0, 67, 255, 20, 30], Nil{})
      +t18 = tail_bs
      +t17 = K.app(Word(8n), i18, t18)
      +t16 = K.app(Word(8n), i17, t17)
      +t15 = K.app(Word(8n), i16, t16)
      +t14 = K.app(Word(8n), i15, t15)
      +t13 = K.app(Word(8n), i14, t14)
      +t12 = K.app(Word(8n), i13, t13)
      +t11 = K.app(Word(8n), i12, t12)
      +t10 = K.app(Word(8n), i11, t11)
      +t9 = K.app(Word(8n), i10, t10)
      +t8 = K.app(Word(8n), i9, t9)
      +t7 = K.app(Word(8n), i8, t8)
      +t6 = K.app(Word(8n), i7, t7)
      +t5 = K.app(Word(8n), i6, t6)
      +t4 = K.app(Word(8n), i5, t5)
      +t3 = K.app(Word(8n), i4, t4)
      +t2 = K.app(Word(8n), i3, t3)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195167), H.W64(0, 4195183), {==}, hb20)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195183), c0)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195183), H.W64(0, 4195186), {==}, c0)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195186), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195186), H.W64(0, 4195188), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195188), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195188), H.W64(0, 4195191), {==}, c2)
      +h3 = XS0.cs.l(i3, t3, bss, lo, hi, m0, H.W64(0, 4195191), c3)
      +c4 = XS0.cs.r(i3, t3, bss, lo, hi, m0, H.W64(0, 4195191), H.W64(0, 4195193), {==}, c3)
      +h4s = XS0.cs.l(i4, t4, bss, lo, hi, m0, H.W64(0, 4195193), c4)
      +c5 = XS0.cs.r(i4, t4, bss, lo, hi, m0, H.W64(0, 4195193), H.W64(0, 4195195), {==}, c4)
      +h5 = XS0.cs.l(i5, t5, bss, lo, hi, m0, H.W64(0, 4195195), c5)
      +c6 = XS0.cs.r(i5, t5, bss, lo, hi, m0, H.W64(0, 4195195), H.W64(0, 4195199), {==}, c5)
      +h6 = XS0.cs.l(i6, t6, bss, lo, hi, m0, H.W64(0, 4195199), c6)
      +c7 = XS0.cs.r(i6, t6, bss, lo, hi, m0, H.W64(0, 4195199), H.W64(0, 4195202), {==}, c6)
      +h7 = XS0.cs.l(i7, t7, bss, lo, hi, m0, H.W64(0, 4195202), c7)
      +c8 = XS0.cs.r(i7, t7, bss, lo, hi, m0, H.W64(0, 4195202), H.W64(0, 4195205), {==}, c7)
      +h8 = XS0.cs.l(i8, t8, bss, lo, hi, m0, H.W64(0, 4195205), c8)
      +c9 = XS0.cs.r(i8, t8, bss, lo, hi, m0, H.W64(0, 4195205), H.W64(0, 4195208), {==}, c8)
      +h9 = XS0.cs.l(i9, t9, bss, lo, hi, m0, H.W64(0, 4195208), c9)
      +c10 = XS0.cs.r(i9, t9, bss, lo, hi, m0, H.W64(0, 4195208), H.W64(0, 4195210), {==}, c9)
      +h10 = XS0.cs.l(i10, t10, bss, lo, hi, m0, H.W64(0, 4195210), c10)
      +c11 = XS0.cs.r(i10, t10, bss, lo, hi, m0, H.W64(0, 4195210), H.W64(0, 4195212), {==}, c10)
      +h11 = XS0.cs.l(i11, t11, bss, lo, hi, m0, H.W64(0, 4195212), c11)
      +c12 = XS0.cs.r(i11, t11, bss, lo, hi, m0, H.W64(0, 4195212), H.W64(0, 4195215), {==}, c11)
      +h12 = XS0.cs.l(i12, t12, bss, lo, hi, m0, H.W64(0, 4195215), c12)
      +c13 = XS0.cs.r(i12, t12, bss, lo, hi, m0, H.W64(0, 4195215), H.W64(0, 4195217), {==}, c12)
      +h13 = XS0.cs.l(i13, t13, bss, lo, hi, m0, H.W64(0, 4195217), c13)
      +c14 = XS0.cs.r(i13, t13, bss, lo, hi, m0, H.W64(0, 4195217), H.W64(0, 4195221), {==}, c13)
      +h14 = XS0.cs.l(i14, t14, bss, lo, hi, m0, H.W64(0, 4195221), c14)
      +c15 = XS0.cs.r(i14, t14, bss, lo, hi, m0, H.W64(0, 4195221), H.W64(0, 4195223), {==}, c14)
      +h15 = XS0.cs.l(i15, t15, bss, lo, hi, m0, H.W64(0, 4195223), c15)
      +c16 = XS0.cs.r(i15, t15, bss, lo, hi, m0, H.W64(0, 4195223), H.W64(0, 4195229), {==}, c15)
      +h16 = XS0.cs.l(i16, t16, bss, lo, hi, m0, H.W64(0, 4195229), c16)
      +c17 = XS0.cs.r(i16, t16, bss, lo, hi, m0, H.W64(0, 4195229), H.W64(0, 4195231), {==}, c16)
      +h17 = XS0.cs.l(i17, t17, bss, lo, hi, m0, H.W64(0, 4195231), c17)
      +c18 = XS0.cs.r(i17, t17, bss, lo, hi, m0, H.W64(0, 4195231), H.W64(0, 4195234), {==}, c17)
      +h18 = XS0.cs.l(i18, t18, bss, lo, hi, m0, H.W64(0, 4195234), c18)
      +fl0 = XW.Flags.sub(64n, r0, XW.U64.sext8(Sd.Byte.from_u32(255)), Word.sub(64n, r0, XW.U64.sext8(Sd.Byte.from_u32(255))))
      +fl2 = XW.Flags.logic(32n, Word.zero(32n))
      +fl3 = XW.Flags.sub(64n, z, kw, Word.sub(64n, z, kw))
      +fl7 = XW.Flags.add(64n, hva, z, hva)
      +fl9 = XW.Flags.sub(64n, kw, z, kw)
      +rs0 = AfterAlloc4.rs(rs, ku, H.W64(0, 4195183))
      +rs1 = MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195186), fl0)
      +rs2 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195188), fl2)
      +rs3 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195191), fl3)
      +rs4 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195193), fl3)
      +rs5 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195195), fl2)
      +rs6 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195199), fl2)
      +rs7 = MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195202), fl7)
      +rs8 = MkRs(r0, r1, kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195205), fl7)
      +rs9 = MkRs(r0, r1, kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195208), fl9)
      +rs10 = MkRs(z, r1, kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195210), fl2)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q5: XE.State = XE.State{rs5, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q6: XE.State = XE.State{rs6, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q7: XE.State = XE.State{rs7, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q8: XE.State = XE.State{rs8, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q9: XE.State = XE.State{rs9, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +q10: XE.State = XE.State{rs10, mem, 0n, pages, grows, calls, bits, inp, sout, mode}
      +ezext: {XW.U64.zext32(r0) == H.W64(0, addr_lo) : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.zext32(r0), XW.U64.zext32(H.W64(addr_hi, addr_lo)), H.W64(0, addr_lo),
          Equal.cong(Word(64n), Word(64n), x => XW.U64.zext32(x), r0, H.W64(addr_hi, addr_lo), er0), u64_zext32_lo(addr_hi, addr_lo))
      +ezext2: {XW.U64.zext32(XW.U64.zext32(r0)) == H.W64(0, addr_lo) : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.zext32(XW.U64.zext32(r0)), XW.U64.zext32(H.W64(0, addr_lo)), H.W64(0, addr_lo),
          Equal.cong(Word(64n), Word(64n), x => XW.U64.zext32(x), XW.U64.zext32(r0), H.W64(0, addr_lo), ezext), u64_zext32_lo(0, addr_lo))
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(65), By.Puts([137, 193], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{9}, XS.Op.reg{0}}, {==}, cs0, h0, +t => {==},
        (%Equal.sym(Word(64n), XW.U64.zext32(XW.U64.zext32(r0)), H.W64(0, addr_lo), ezext2) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, _, r10, r11, H.W64(0, 4195186), fl0), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q1} : XE.Step}; {==}))
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([219], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs0, h1, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r3)), XW.U64.lo32(XW.U64.zext32(r3))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r3)))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195188), XW.Flags.logic(32n, _)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q2} : XE.Step}; {==}))
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([57, 195], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{8}}, {==}, cs0, h2, +t => {==}, {==})
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(115), By.Puts([43], Nil{}), 13n, 2n,
        XS.Instr.jcc_rel{XW.Cond.ae{}, H.W64(0, 43)}, {==}, cs0, h3, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ae{}, fl3), False{}, u64_cmp_zero_lt(ku, hne0)) :
          {XE.Exec.jcc.if(_, q3, rs4, H.W64(0, 43)) == XE.Step.next{q4} : XE.Step}; {==}))
      +s4 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs4, xb, nxt, 0n, rs5, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([255], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{7}, XS.Op.reg{7}}, {==}, cs0, h4s, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r7)), XW.U64.lo32(XW.U64.zext32(r7))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r7)))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195195), XW.Flags.logic(32n, _)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q5} : XE.Step}; {==}))
      +s5 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs5, xb, nxt, 0n, rs6, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(75), By.Puts([141, 52, 12], Nil{}), 11n, 4n,
        XS.Instr.lea{6, XS.Ea.mem{Some{12}, Some{9}, 1, z}}, {==}, cs0, h5, +t => {==},
        (%Equal.sym(Word(64n), Word.mul(64n, H.W64(0, addr_lo), XW.U64.of_u32(1)), H.W64(0, addr_lo), Mc.mul.one(64n, H.W64(0, addr_lo))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), Word.add(64n, Word.add(64n, St.Heap.va(), _), z), z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195199), fl2), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q6} : XE.Step};
         %Equal.sym(Word(64n), Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, addr_lo)), z), hva,
          Equal.trans(Word(64n), Word.add(64n, Word.add(64n, St.Heap.va(), H.W64(0, addr_lo)), z), Word.add(64n, St.Heap.va(), H.W64(0, addr_lo)), hva,
            X.adc.zero(64n, Word.add(64n, St.Heap.va(), H.W64(0, addr_lo))), add_heap_lo(addr_lo))) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), _, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195199), fl2), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q6} : XE.Step}; {==}))
      +s6 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs6, xb, nxt, 0n, rs7, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([1, 222], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{6}, XS.Op.reg{3}}, {==}, cs0, h6, +t => {==},
        (%Equal.sym(Word(64n), Word.add(64n, hva, z), hva, X.adc.zero(64n, hva)) :
          {XE.Step.next{XE.State{MkRs(r0, r1, r2, z, XEl.Stack.rsp(), Stb.StackHdr.va(), _, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195202), XW.Flags.add(64n, hva, z, _)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q7} : XE.Step}; {==}))
      +s7 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs7, xb, nxt, 0n, rs8, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(76), By.Puts([137, 194], Nil{}), 12n, 3n,
        XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{8}}, {==}, cs0, h7, +t => {==}, {==})
      +s8 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs8, xb, nxt, 0n, rs9, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([41, 218], Nil{}), 12n, 3n,
        XS.Instr.alu{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{2}, XS.Op.reg{3}}, {==}, cs0, h8, +t => {==},
        (%Equal.sym(Word(64n), Word.sub(64n, kw, z), kw, XS0.word.sub.zero(64n, kw)) :
          {XE.Step.next{XE.State{MkRs(r0, r1, _, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195208), XW.Flags.sub(64n, kw, z, _)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q9} : XE.Step}; {==}))
      +s9 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs9, xb, nxt, 0n, rs10, xb, nxt, 0n, vk, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(49), By.Puts([192], Nil{}), 13n, 2n,
        XS.Instr.alu{XS.AluOp.xor{}, XS.Width.w32{}, XS.Op.reg{0}, XS.Op.reg{0}}, {==}, cs0, h9, +t => {==},
        (%Equal.sym(Word(32n), Word.xor(32n, XW.U64.lo32(XW.U64.zext32(r0)), XW.U64.lo32(XW.U64.zext32(r0))), Word.zero(32n), Op.xor.self(32n, XW.U64.lo32(XW.U64.zext32(r0)))) :
          {XE.Step.next{XE.State{MkRs(XW.U64.zext32(Sd.Word.pad(32n, 32n, _)), r1, kw, z, XEl.Stack.rsp(), Stb.StackHdr.va(), hva, z, kw, H.W64(0, addr_lo), r10, r11, H.W64(0, 4195210), XW.Flags.logic(32n, _)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}} == XE.Step.next{q10} : XE.Step}; {==}))
      +hst14 = XSt.steps.trans(4n, 10n, Mc.StateOf(e0, rs, xb, bits), q0, q10, h41,
        XSt.steps.trans(1n, 9n, q0, q1, q10, s0,
        XSt.steps.trans(1n, 8n, q1, q2, q10, s1,
        XSt.steps.trans(1n, 7n, q2, q3, q10, s2,
        XSt.steps.trans(1n, 6n, q3, q4, q10, s3,
        XSt.steps.trans(1n, 5n, q4, q5, q10, s4,
        XSt.steps.trans(1n, 4n, q5, q6, q10, s5,
        XSt.steps.trans(1n, 3n, q6, q7, q10, s6,
        XSt.steps.trans(1n, 2n, q7, q8, q10, s7,
        XSt.steps.trans(1n, 1n, q8, q9, q10, s8, s9))))))))))
      +ek_nat: {Word.to_nat(64n, kw) == List.length(&2, Word(8n), inp) : Nat} =
        Equal.trans(Nat, Word.to_nat(64n, kw), U32.to_nat(ku), List.length(&2, Word(8n), inp), w64_to_nat.zero_hi(ku),
          Equal.trans(Nat, U32.to_nat(ku), U32.to_nat(U32.from_nat(List.length(&2, Word(8n), inp))), List.length(&2, Word(8n), inp),
            Equal.cong(U32, Nat, u => U32.to_nat(u), ku, U32.from_nat(List.length(&2, Word(8n), inp)), Equal.sym(U32, U32.from_nat(List.length(&2, Word(8n), inp)), ku, eku)),
            Equal.trans(Nat, U32.to_nat(U32.from_nat(List.length(&2, Word(8n), inp))), N.to(32n, N.from(32n, List.length(&2, Word(8n), inp))), List.length(&2, Word(8n), inp),
              Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(List.length(&2, Word(8n), inp)), U32{N.from(32n, List.length(&2, Word(8n), inp))}, N.u32.from(List.length(&2, Word(8n), inp))),
              N.fits.eq(32n, List.length(&2, Word(8n), inp), hfit))))
      +ew64_len: {XW.U64.from_nat(List.length(&2, Word(8n), inp)) == kw : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.from_nat(List.length(&2, Word(8n), inp)), H.W64(0, U32.from_nat(List.length(&2, Word(8n), inp))), kw,
          u64_from_nat.of_u32(List.length(&2, Word(8n), inp), hfit),
          Equal.cong(U32, Word(64n), u => H.W64(0, u), U32.from_nat(List.length(&2, Word(8n), inp)), ku, eku))
      +hraw10 = XS0.step.raw(vk, bss, lo, hi, m0, rs10, xb, nxt, 0n, pages, grows, calls, bits, inp, sout, mode,
        Sd.Byte.from_u32(15), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.syscall{}, {==}, cs0, h10, +t => {==})
      +e_sys10: {XE.Exec.step(q10) == XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(q10),
          XE.Sys.read.if(True{}, XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, inp, hva, Word.to_nat(64n, kw)),
          XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}),
          hraw10,
          (%Equal.sym(Nat, Word.to_nat(64n, kw), List.length(&2, Word(8n), inp), ek_nat) :
            {XE.Sys.read.if(True{}, XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, inp, hva, _) ==
             XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) : XE.Step};
           %Equal.sym(Bs(), List.take(&2, Word(8n), inp, List.length(&2, Word(8n), inp)), inp, list.take_self(~Word(8n), inp)) :
            {XE.Sys.read.done(XM.Mem.write_bytes(mem, hva, _), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), _), List.drop(&2, Word(8n), inp, List.length(&2, Word(8n), _))) ==
             XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) : XE.Step};
           %Equal.sym(Bs(), List.drop(&2, Word(8n), inp, List.length(&2, Word(8n), inp)), Nil{}, list.drop_self(~Word(8n), inp)) :
            {XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, XW.U64.from_nat(List.length(&2, Word(8n), inp)), False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), _) ==
             XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) : XE.Step};
           %Equal.sym(Word(64n), XW.U64.from_nat(List.length(&2, Word(8n), inp)), kw, ew64_len) :
            {XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, _, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) ==
             XE.Sys.read.done(XM.Mem.store_bytes.if(XM.Vmas.can(vs, hva, kw, False{}, True{}, False{}), vs, xb, nxt, hva, inp), XE.State{XE.Regs.set_rip(rs10, H.W64(0, 4195212)), mem, 0n, pages, grows, calls, bits, inp, sout, mode}, XE.Regs.set_rip(rs10, H.W64(0, 4195212)), List.length(&2, Word(8n), inp), Nil{}) : XE.Step}; {==}))
      session.after_alloc.nonempty.split(can, bss, lo, hi, m0, p0, p1, nxt, pages, grows, calls, bits, sout, mode, rs, xb, addr_lo, inp, ku, r10, fl2, hfit, hne0, ew64_len, cs0, hb20, h2, h3, h11, h12, h13, h14, h15, h16, h17, h18, hst14, e_sys10, ecan1)

# ---------------------------------------------------------------------------
# 3. Block 3: session.after_run (0x4003b4 -> exit_rbx / write_all / exit_0 / yield / loop)
# ---------------------------------------------------------------------------

# Phase 3A: status dispatch (0x4003b4 -> 0x4003c2 for 0/3, or 0x400409 -> exit_rbx for other)
def AfterRunDisp.rs(+rs: XE.Regs, rip: Word(64n), fl: XW.Flags) -> XE.Regs:
  +rax = XE.Regs.get(rs, 0)
  MkRs(rax, XE.Regs.get(rs, 1), XE.Regs.get(rs, 2), rax, XEl.Stack.rsp(), Stb.StackHdr.va(),
    XE.Regs.get(rs, 6), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
    rip, fl)

def session.after_run.other(+e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +en0: {XW.U64.eq(XE.Regs.get(rs, 0), XW.U64.zero()) == False{} : Bool},
  +en3: {XW.U64.eq(XE.Regs.get(rs, 0), H.W64(0, 3)) == False{} : Bool},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195252) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, XEl.Stack.rsp(), Stb.StackHdr.va()),
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb3: Mc.CodeSpan(Session.b3(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195252)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195326))) ->
  XS0.ExitRes(8n, Mc.StateOf(e, rs, xb, bits), XE.Regs.get(rs, 0), Env.stdout(e), Env.mode(e)):
  match e edep ebatch cs hb3 hc_ex:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb cs0 hb30 hex0:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : XS0.ExitRes(8n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits), XE.Regs.get(rs, 0), sout, mode)
      %Equal.sym(Nat, depth, 0n, ed) : XS0.ExitRes(8n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits), XE.Regs.get(rs, 0), sout, mode)
      +ers = rs_of_pinned(rs, XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(0, 4195252), erip, hpin)
      +r0 = XE.Regs.get(rs, 0)
      +r1 = XE.Regs.get(rs, 1)
      +r2 = XE.Regs.get(rs, 2)
      +r3 = XE.Regs.get(rs, 3)
      +r6 = XE.Regs.get(rs, 6)
      +r7 = XE.Regs.get(rs, 7)
      +r8 = XE.Regs.get(rs, 8)
      +r9 = XE.Regs.get(rs, 9)
      +r10 = XE.Regs.get(rs, 10)
      +r11 = XE.Regs.get(rs, 11)
      +fl = XE.Regs.flags(rs)
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
      +i0 = By.Puts([72, 137, 195], Nil{})
      +i1 = By.Puts([72, 133, 219], Nil{})
      +i2 = By.Puts([116, 6], Nil{})
      +i3 = By.Puts([72, 131, 251, 3], Nil{})
      +i4 = By.Puts([117, 71], Nil{})
      +rest = By.Puts([
        72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
        137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16,
        65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
      ], Nil{})
      +t3 = K.app(Word(8n), i4, rest)
      +t2 = K.app(Word(8n), i3, t3)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195252), hb30)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195255), {==}, hb30)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195255), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195255), H.W64(0, 4195258), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195258), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195258), H.W64(0, 4195260), {==}, c2)
      +h3 = XS0.cs.l(i3, t3, bss, lo, hi, m0, H.W64(0, 4195260), c3)
      +c4 = XS0.cs.r(i3, t3, bss, lo, hi, m0, H.W64(0, 4195260), H.W64(0, 4195264), {==}, c3)
      +h4 = XS0.cs.l(i4, rest, bss, lo, hi, m0, H.W64(0, 4195264), c4)
      +fl2 = XW.Flags.logic(64n, Word.and(64n, r0, r0))
      +fl4 = XW.Flags.sub(64n, r0, H.W64(0, 3), Word.sub(64n, r0, H.W64(0, 3)))
      +rs0 = MkRs(r0, r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl)
      +rs1 = MkRs(r0, r1, r2, r0, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195255), fl)
      +rs2 = MkRs(r0, r1, r2, r0, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195258), fl2)
      +rs3 = MkRs(r0, r1, r2, r0, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195260), fl2)
      +rs4 = MkRs(r0, r1, r2, r0, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195264), fl4)
      +rs5 = MkRs(r0, r1, r2, r0, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195337), fl4)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q5: XE.State = XE.State{rs5, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 195], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{0}}, {==}, cs0, h0, +t => {==}, {==})
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([133, 219], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs0, h1, +t => {==}, {==})
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([6], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 6)}, {==}, cs0, h2, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.e{}, fl2), False{},
          Equal.trans(Bool, XW.Cond.holds(XW.Cond.e{}, fl2), XW.U64.eq(r0, XW.U64.zero()), False{}, u64_test_e_bool(r0), en0)) :
          {XE.Exec.jcc.if(_, q2, rs3, H.W64(0, 6)) == XE.Step.next{q3} : XE.Step}; {==}))
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 251, 3], Nil{}), 11n, 4n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{3}, H.W64(0, 3)}, {==}, cs0, h3, +t => {==}, {==})
      +s4 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs4, xb, nxt, 0n, rs5, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(117), By.Puts([71], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, H.W64(0, 71)}, {==}, cs0, h4, +t => {==},
        (%Equal.sym(Bool, XW.Cond.holds(XW.Cond.ne{}, fl4), True{},
          Equal.trans(Bool, XW.Cond.holds(XW.Cond.ne{}, fl4), Bool.not(XW.U64.eq(r0, H.W64(0, 3))), True{}, u64_cmp_ne_bool(r0, H.W64(0, 3)),
            Equal.cong(Bool, Bool, x => Bool.not(x), XW.U64.eq(r0, H.W64(0, 3)), False{}, en3))) :
          {XE.Exec.jcc.if(_, q4, XE.Regs.set_rip(rs4, H.W64(0, 4195266)), H.W64(0, 71)) == XE.Step.next{q5} : XE.Step}; {==}))
      +ex = XS0.exit_rbx(vk, bss, lo, hi, m0, rs5, xb, nxt, 0n, pages, grows, calls, bits, sin, sout, mode, {==}, cs0, hex0)
      +hst5: XSt.Steps(5n, q0, q5) =
        XSt.steps.trans(1n, 4n, q0, q1, q5, s0,
        XSt.steps.trans(1n, 3n, q1, q2, q5, s1,
        XSt.steps.trans(1n, 2n, q2, q3, q5, s2,
        XSt.steps.trans(1n, 1n, q3, q4, q5, s3, s4))))
      %Equal.sym(XE.Regs, rs, rs0, ers) : XS0.ExitRes(8n, Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}, _, xb, bits), r0, sout, mode)
      exit_res.prepend(5n, 3n, q0, q5, r0, sout, mode, hst5, ex)

# Status 0 or 3: 0x4003b4 -> 0x4003da (call __write_all for 5-byte header)
# Steps: 9n if st=0 (is3=False), 11n if st=3 (is3=True).
def EmitHdr.steps(is3: Bool) -> Nat:
  Bool.pick(Nat, is3, 11n, 9n)

def EmitHdr.st_u32(is3: Bool) -> U32:
  Bool.pick(U32, is3, 3, 0)

def EmitHdr.rs_call(+rs: XE.Regs, is3: Bool) -> XE.Regs:
  +st = H.W64(0, EmitHdr.st_u32(is3))
  +rsp16 = Stb.StackHdr.va()
  +fl = XW.Flags.sub(64n, XEl.Stack.rsp(), H.W64(0, 16), rsp16)
  MkRs(st, XE.Regs.get(rs, 1), H.W64(0, 5), st, rsp16, Stb.StackHdr.va(),
    rsp16, XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
    H.W64(0, 4195290), fl)

def load_u32_set_ne(can: Bool, +xb: XM.Bytes, +a_set: Word(64n), +b_set: Word(8n), +a0: Word(64n),
  hne0: {a_set == a0 : Word(64n)} -> Empty,
  hne1: {a_set == Word.add(64n, a0, XW.U64.one()) : Word(64n)} -> Empty,
  hne2: {a_set == Word.add(64n, a0, XW.U64.from_nat(2n)) : Word(64n)} -> Empty,
  hne3: {a_set == Word.add(64n, a0, XW.U64.from_nat(3n)) : Word(64n)} -> Empty) ->
  {XM.Mem.load_u32.if(can, XM.Bytes.set(xb, a_set, b_set), a0) == XM.Mem.load_u32.if(can, xb, a0) : Maybe<&2, Word(32n)>}:
  match can:
    case False{}: {==}
    case True{}:
      +xb1 = XM.Bytes.set(xb, a_set, b_set)
      +a1 = Word.add(64n, a0, XW.U64.one())
      +a2 = Word.add(64n, a0, XW.U64.from_nat(2n))
      +a3 = Word.add(64n, a0, XW.U64.from_nat(3n))
      +e0 = Xm.bytes.get.set.ne(xb, a_set, a0, b_set, hne0)
      +e1 = Xm.bytes.get.set.ne(xb, a_set, a1, b_set, hne1)
      +e2 = Xm.bytes.get.set.ne(xb, a_set, a2, b_set, hne2)
      +e3 = Xm.bytes.get.set.ne(xb, a_set, a3, b_set, hne3)
      %Equal.sym(Word(8n), XM.Bytes.get(xb1, a0), XM.Bytes.get(xb, a0), e0) :
        {Some{XW.U64.of_bytes4(_, XM.Bytes.get(xb1, a1), XM.Bytes.get(xb1, a2), XM.Bytes.get(xb1, a3))} ==
         Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, a2), XM.Bytes.get(xb, a3))} : Maybe<&2, Word(32n)>}
      %Equal.sym(Word(8n), XM.Bytes.get(xb1, a1), XM.Bytes.get(xb, a1), e1) :
        {Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), _, XM.Bytes.get(xb1, a2), XM.Bytes.get(xb1, a3))} ==
         Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, a2), XM.Bytes.get(xb, a3))} : Maybe<&2, Word(32n)>}
      %Equal.sym(Word(8n), XM.Bytes.get(xb1, a2), XM.Bytes.get(xb, a2), e2) :
        {Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), _, XM.Bytes.get(xb1, a3))} ==
         Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, a2), XM.Bytes.get(xb, a3))} : Maybe<&2, Word(32n)>}
      %Equal.sym(Word(8n), XM.Bytes.get(xb1, a3), XM.Bytes.get(xb, a3), e3) :
        {Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, a2), _)} ==
         Some{XW.U64.of_bytes4(XM.Bytes.get(xb, a0), XM.Bytes.get(xb, a1), XM.Bytes.get(xb, a2), XM.Bytes.get(xb, a3))} : Maybe<&2, Word(32n)>}
      {==}

def lo8_st_eq(is3: Bool) -> {XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(H.W64(0, EmitHdr.st_u32(is3))))) == Sd.Byte.from_u32(EmitHdr.st_u32(is3)) : Word(8n)}:
  match is3:
    case False{}: {==}
    case True{}: {==}

def lo32_w64_zero(u: U32) -> {XW.U64.lo32(H.W64(0, u)) == H.bits(u) : Word(32n)}:
  match u:
    case U32{+w}: W.low.cat(32n, 32n, w, Word.zero(32n))

def prep_hdr.disp(is3: Bool, +vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +r1: Word(64n), +r2: Word(64n), +r3: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sin: Bs(), +sout: Bs(), +mode: XE.Mode, +q_end: XE.State,
  +cs0: St.CodeSame(xb, m0),
  +h0: Mc.CodeSpan(By.Puts([72, 137, 195], Nil{}), bss, lo, hi, m0, H.W64(0, 4195252)),
  +h1: Mc.CodeSpan(By.Puts([72, 133, 219], Nil{}), bss, lo, hi, m0, H.W64(0, 4195255)),
  +h2: Mc.CodeSpan(By.Puts([116, 6], Nil{}), bss, lo, hi, m0, H.W64(0, 4195258)),
  +h3: Mc.CodeSpan(By.Puts([72, 131, 251, 3], Nil{}), bss, lo, hi, m0, H.W64(0, 4195260)),
  +h4: Mc.CodeSpan(By.Puts([117, 71], Nil{}), bss, lo, hi, m0, H.W64(0, 4195264)),
  go_c2: @+fl_in: XW.Flags -> XSt.Steps(6n,
    XE.State{MkRs(H.W64(0, EmitHdr.st_u32(is3)), r1, r2, H.W64(0, EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195266), fl_in),
      XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}, q_end)) ->
  XSt.Steps(EmitHdr.steps(is3),
    XE.State{MkRs(H.W64(0, EmitHdr.st_u32(is3)), r1, r2, r3, XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl),
      XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}, q_end):
  match is3 go_c2:
    case False{} go0:
      +st = H.W64(0, 0)
      +rsp0 = XEl.Stack.rsp()
      +rsp16 = Stb.StackHdr.va()
      +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
      +fl2 = XW.Flags.logic(64n, Word.and(64n, st, st))
      +rs0 = MkRs(st, r1, r2, r3, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl)
      +rs1 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195255), fl)
      +rs2 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195258), fl2)
      +rs3 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195266), fl2)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 195], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{0}}, {==}, cs0, h0, +t => {==}, {==})
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([133, 219], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs0, h1, +t => {==}, {==})
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([6], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 6)}, {==}, cs0, h2, +t => {==}, {==})
      XSt.steps.trans(1n, 8n, q0, q1, q_end, s0, XSt.steps.trans(1n, 7n, q1, q2, q_end, s1, XSt.steps.trans(1n, 6n, q2, q3, q_end, s2, go0(fl2))))
    case True{} go1:
      +st = H.W64(0, 3)
      +rsp0 = XEl.Stack.rsp()
      +rsp16 = Stb.StackHdr.va()
      +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
      +fl2 = XW.Flags.logic(64n, Word.and(64n, st, st))
      +fl4 = XW.Flags.sub(64n, H.W64(0, 3), H.W64(0, 3), XW.U64.zero())
      +rs0 = MkRs(st, r1, r2, r3, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl)
      +rs1 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195255), fl)
      +rs2 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195258), fl2)
      +rs3 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195260), fl2)
      +rs4 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195264), fl4)
      +rs5 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195266), fl4)
      +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +q5: XE.State = XE.State{rs5, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
      +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([137, 195], Nil{}), 12n, 3n, XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{0}}, {==}, cs0, h0, +t => {==}, {==})
      +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([133, 219], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs0, h1, +t => {==}, {==})
      +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(116), By.Puts([6], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 6)}, {==}, cs0, h2, +t => {==}, {==})
      +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(72), By.Puts([131, 251, 3], Nil{}), 11n, 4n, XS.Instr.alu_imm{XS.AluOp.cmp{}, XS.Width.w64{}, XS.Op.reg{3}, H.W64(0, 3)}, {==}, cs0, h3, +t => {==}, {==})
      +s4 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs4, xb, nxt, 0n, rs5, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
        Sd.Byte.from_u32(117), By.Puts([71], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.ne{}, H.W64(0, 71)}, {==}, cs0, h4, +t => {==}, {==})
      XSt.steps.trans(1n, 10n, q0, q1, q_end, s0, XSt.steps.trans(1n, 9n, q1, q2, q_end, s1, XSt.steps.trans(1n, 8n, q2, q3, q_end, s2, XSt.steps.trans(1n, 7n, q3, q4, q_end, s3, XSt.steps.trans(1n, 6n, q4, q5, q_end, s4, go1(fl4))))))

def code_same.write4_rsp15.bytes(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +xb: XM.Bytes, +m0: XM.Bytes, cs: St.CodeSame(xb, m0)) ->
  St.CodeSame(XM.Bytes.write_list([b0, b1, b2, b3], xb, Stb.StackHdr.va1()), m0):
  +a0 = Stb.StackHdr.va1()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +xb1 = XM.Bytes.set(xb, a0, b0)
  +xb2 = XM.Bytes.set(xb1, a1, b1)
  +xb3 = XM.Bytes.set(xb2, a2, b2)
  St.code_same.set(xb3, m0, a3, b3,
    St.code_same.set(xb2, m0, a2, b2,
      St.code_same.set(xb1, m0, a1, b1,
        St.code_same.set(xb, m0, a0, b0, cs, {==}), {==}), {==}), {==})

def code_same.write4_rsp15.p2(p: Word(8n) & Word(8n), b0: Word(8n), b1: Word(8n),
  +xb: XM.Bytes, +m0: XM.Bytes, cs: St.CodeSame(xb, m0)) ->
  St.CodeSame(XM.Bytes.write_list(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, xb, Stb.StackHdr.va1()), m0):
  match p:
    case (+b2, +b3): code_same.write4_rsp15.bytes(b0, b1, b2, b3, xb, m0, cs)

def code_same.write4_rsp15.p3(p: Word(8n) & Word(16n), b0: Word(8n),
  +xb: XM.Bytes, +m0: XM.Bytes, cs: St.CodeSame(xb, m0)) ->
  St.CodeSame(XM.Bytes.write_list(Con{b0, XW.U64.to_bytes3(p)}, xb, Stb.StackHdr.va1()), m0):
  match p:
    case (+b1, +r2): code_same.write4_rsp15.p2(Sd.Word.split(8n, 8n, r2), b0, b1, xb, m0, cs)

def code_same.write4_rsp15.p4(p: Word(8n) & Word(24n),
  +xb: XM.Bytes, +m0: XM.Bytes, cs: St.CodeSame(xb, m0)) ->
  St.CodeSame(XM.Bytes.write_list(XW.U64.to_bytes4.of(p), xb, Stb.StackHdr.va1()), m0):
  match p:
    case (+b0, +r1): code_same.write4_rsp15.p3(Sd.Word.split(8n, 16n, r1), b0, xb, m0, cs)

def code_same.write4_rsp15(w: Word(32n), +xb: XM.Bytes, +m0: XM.Bytes, cs: St.CodeSame(xb, m0)) ->
  St.CodeSame(XM.Bytes.write_list(XW.U64.to_bytes4(w), xb, Stb.StackHdr.va1()), m0):
  code_same.write4_rsp15.p4(Sd.Word.split(8n, 24n, w), xb, m0, cs)

def session.after_run.prep_hdr(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +out_len: U32,
  +er0: {XE.Regs.get(rs, 0) == H.W64(0, EmitHdr.st_u32(is3)) : Word(64n)},
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +ebatch: {Env.batch(e) == None{} : Maybe<&2, Word(64n)>},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195252) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, XEl.Stack.rsp(), Stb.StackHdr.va()),
  +hld4: {XM.Mem.load_u32(Mc.Env.mem(e, xb), H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +cs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb3: Mc.CodeSpan(Session.b3(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195252))) ->
  XSt.Steps(EmitHdr.steps(is3), Mc.StateOf(e, rs, xb, bits),
    Mc.StateOf(e, EmitHdr.rs_call(rs, is3), Stb.Write5.xb(xb, Sd.Byte.from_u32(EmitHdr.st_u32(is3)), H.bits(out_len)), bits)):
  match e edep ebatch hld4 cs hb3:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0, +p1, +nxt, +depth, +pages, +grows, +calls, +sin, +sout, +mode} ed eb hld40 cs0 hb30:
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : XSt.Steps(EmitHdr.steps(is3), Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, rs, xb, bits),
        Mc.StateOf(Mc.Env{bss, lo, hi, m0, _, p0, p1, nxt, depth, pages, grows, calls, sin, sout, mode}, EmitHdr.rs_call(rs, is3), Stb.Write5.xb(xb, Sd.Byte.from_u32(EmitHdr.st_u32(is3)), H.bits(out_len)), bits))
      %Equal.sym(Nat, depth, 0n, ed) : XSt.Steps(EmitHdr.steps(is3), Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, rs, xb, bits),
        Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, _, pages, grows, calls, sin, sout, mode}, EmitHdr.rs_call(rs, is3), Stb.Write5.xb(xb, Sd.Byte.from_u32(EmitHdr.st_u32(is3)), H.bits(out_len)), bits))
      +ers = rs_of_pinned(rs, XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(0, 4195252), erip, hpin)
      +r0 = XE.Regs.get(rs, 0)
      +r1 = XE.Regs.get(rs, 1)
      +r2 = XE.Regs.get(rs, 2)
      +r3 = XE.Regs.get(rs, 3)
      +r6 = XE.Regs.get(rs, 6)
      +r7 = XE.Regs.get(rs, 7)
      +r8 = XE.Regs.get(rs, 8)
      +r9 = XE.Regs.get(rs, 9)
      +r10 = XE.Regs.get(rs, 10)
      +r11 = XE.Regs.get(rs, 11)
      +fl = XE.Regs.flags(rs)
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0, p1}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem: XM.Mem = XM.Mem{vs, xb, nxt}
      +hld41: {XM.Mem.load_u32(mem, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>} =
        (%eb : {XM.Mem.load_u32(XM.Mem{XMm.Vmas.of(_, p0, p1, bss, lo, hi), xb, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>}; hld40)
      +st = H.W64(0, EmitHdr.st_u32(is3))
      +stb = Sd.Byte.from_u32(EmitHdr.st_u32(is3))
      +rsp0 = XEl.Stack.rsp()
      +rsp16 = Stb.StackHdr.va()
      +rsp15 = Stb.StackHdr.va1()
      +xb1 = XM.Bytes.set(xb, rsp16, stb)
      +xb2 = Stb.Write5.xb(xb, stb, H.bits(out_len))
      +m1: XM.Mem = XM.Mem{vs, xb1, nxt}
      +m2: XM.Mem = XM.Mem{vs, xb2, nxt}
      +cs1: St.CodeSame(xb1, m0) = St.code_same.set(xb, m0, rsp16, stb, cs0, {==})
      +cs2: St.CodeSame(xb2, m0) = code_same.write4_rsp15(H.bits(out_len), xb1, m0, cs1)
      +hcan_w1 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp16, XW.U64.one(), False{}, True{}, {==})
      +hcan_w4 = Stb.vmas_can.stack_concrete(None{}, p0, p1, bss, lo, hi, rsp15, H.W64(0, 4), False{}, True{}, {==})
      +a512_4 = H.W64(512, 4)
      +hld4_m1: {XM.Mem.load_u32(m1, a512_4) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>} =
        Equal.trans(Maybe<&2, Word(32n)>, XM.Mem.load_u32(m1, a512_4), XM.Mem.load_u32(mem, a512_4), Some{H.bits(out_len)},
          load_u32_set_ne(XM.Vmas.can(vs, a512_4, H.W64(0, 4), True{}, False{}, False{}), xb, rsp16, stb, a512_4,
            Stb.w64_ne(rsp16, a512_4, {==}, {==}),
            Stb.w64_ne(rsp16, Word.add(64n, a512_4, XW.U64.one()), {==}, {==}),
            Stb.w64_ne(rsp16, Word.add(64n, a512_4, XW.U64.from_nat(2n)), {==}, {==}),
            Stb.w64_ne(rsp16, Word.add(64n, a512_4, XW.U64.from_nat(3n)), {==}, {==})),
          hld41)
      +i0 = By.Puts([72, 137, 195], Nil{})
      +i1 = By.Puts([72, 133, 219], Nil{})
      +i2 = By.Puts([116, 6], Nil{})
      +i3 = By.Puts([72, 131, 251, 3], Nil{})
      +i4 = By.Puts([117, 71], Nil{})
      +i5 = By.Puts([72, 131, 236, 16], Nil{})
      +i6 = By.Puts([136, 28, 36], Nil{})
      +i7 = By.Puts([65, 139, 84, 36, 4], Nil{})
      +i8 = By.Puts([137, 84, 36, 1], Nil{})
      +i9 = By.Puts([72, 137, 230], Nil{})
      +i10 = By.Puts([186, 5, 0, 0, 0], Nil{})
      +rest = By.Puts([
        232, 57, 0, 0, 0, 72, 131, 196, 16,
        65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
      ], Nil{})
      +t9 = K.app(Word(8n), i10, rest)
      +t8 = K.app(Word(8n), i9, t9)
      +t7 = K.app(Word(8n), i8, t8)
      +t6 = K.app(Word(8n), i7, t7)
      +t5 = K.app(Word(8n), i6, t6)
      +t4 = K.app(Word(8n), i5, t5)
      +t3 = K.app(Word(8n), i4, t4)
      +t2 = K.app(Word(8n), i3, t3)
      +t1 = K.app(Word(8n), i2, t2)
      +t0 = K.app(Word(8n), i1, t1)
      +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195252), hb30)
      +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195255), {==}, hb30)
      +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195255), c1)
      +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195255), H.W64(0, 4195258), {==}, c1)
      +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195258), c2)
      +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195258), H.W64(0, 4195260), {==}, c2)
      +h3 = XS0.cs.l(i3, t3, bss, lo, hi, m0, H.W64(0, 4195260), c3)
      +c4 = XS0.cs.r(i3, t3, bss, lo, hi, m0, H.W64(0, 4195260), H.W64(0, 4195264), {==}, c3)
      +h4 = XS0.cs.l(i4, t4, bss, lo, hi, m0, H.W64(0, 4195264), c4)
      +c5 = XS0.cs.r(i4, t4, bss, lo, hi, m0, H.W64(0, 4195264), H.W64(0, 4195266), {==}, c4)
      +h5 = XS0.cs.l(i5, t5, bss, lo, hi, m0, H.W64(0, 4195266), c5)
      +c6 = XS0.cs.r(i5, t5, bss, lo, hi, m0, H.W64(0, 4195266), H.W64(0, 4195270), {==}, c5)
      +h6 = XS0.cs.l(i6, t6, bss, lo, hi, m0, H.W64(0, 4195270), c6)
      +c7 = XS0.cs.r(i6, t6, bss, lo, hi, m0, H.W64(0, 4195270), H.W64(0, 4195273), {==}, c6)
      +h7 = XS0.cs.l(i7, t7, bss, lo, hi, m0, H.W64(0, 4195273), c7)
      +c8 = XS0.cs.r(i7, t7, bss, lo, hi, m0, H.W64(0, 4195273), H.W64(0, 4195278), {==}, c7)
      +h8 = XS0.cs.l(i8, t8, bss, lo, hi, m0, H.W64(0, 4195278), c8)
      +c9 = XS0.cs.r(i8, t8, bss, lo, hi, m0, H.W64(0, 4195278), H.W64(0, 4195282), {==}, c8)
      +h9 = XS0.cs.l(i9, t9, bss, lo, hi, m0, H.W64(0, 4195282), c9)
      +c10 = XS0.cs.r(i9, t9, bss, lo, hi, m0, H.W64(0, 4195282), H.W64(0, 4195285), {==}, c9)
      +h10 = XS0.cs.l(i10, rest, bss, lo, hi, m0, H.W64(0, 4195285), c10)
      +fl_sub = XW.Flags.sub(64n, rsp0, H.W64(0, 16), rsp16)
      +ra6 = MkRs(st, r1, H.W64(0, 5), st, rsp16, rsp16, rsp16, r7, r8, r9, r10, r11, H.W64(0, 4195290), fl_sub)
      +q_end: XE.State = XE.State{ra6, m2, 0n, pages, grows, calls, bits, sin, sout, mode}
      +hst_all = prep_hdr.disp(is3, vk, bss, lo, hi, m0, r1, r2, r3, r6, r7, r8, r9, r10, r11, fl, xb, nxt, pages, grows, calls, bits, sin, sout, mode, q_end, cs0, h0, h1, h2, h3, h4,
        +fl_in => (
          +ra0 = MkRs(st, r1, r2, st, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195266), fl_in)
          +ra1 = MkRs(st, r1, r2, st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195270), fl_sub)
          +ra2 = MkRs(st, r1, r2, st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195273), fl_sub)
          +ra3 = MkRs(st, r1, H.W64(0, out_len), st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195278), fl_sub)
          +ra4 = MkRs(st, r1, H.W64(0, out_len), st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195282), fl_sub)
          +ra5 = MkRs(st, r1, H.W64(0, out_len), st, rsp16, rsp16, rsp16, r7, r8, r9, r10, r11, H.W64(0, 4195285), fl_sub)
          +qa0: XE.State = XE.State{ra0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
          +qa1: XE.State = XE.State{ra1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
          +qa2: XE.State = XE.State{ra2, m1, 0n, pages, grows, calls, bits, sin, sout, mode}
          +qa3: XE.State = XE.State{ra3, m1, 0n, pages, grows, calls, bits, sin, sout, mode}
          +qa4: XE.State = XE.State{ra4, m2, 0n, pages, grows, calls, bits, sin, sout, mode}
          +qa5: XE.State = XE.State{ra5, m2, 0n, pages, grows, calls, bits, sin, sout, mode}
          +sa0 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra0, xb, nxt, 0n, ra1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(72), By.Puts([131, 236, 16], Nil{}), 11n, 4n,
            XS.Instr.alu_imm{XS.AluOp.sub{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 16)}, {==}, cs0, h5, +t => {==}, {==})
          +sa1 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra1, xb, nxt, 0n, ra2, xb1, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(136), By.Puts([28, 36], Nil{}), 12n, 3n,
            XS.Instr.mov{XS.Width.w8{}, XS.Op.mem{XS.Ea.mem{Some{4}, None{}, 1, XW.U64.zero()}}, XS.Op.reg{3}}, {==}, cs0, h6, +t => {==},
            (%Equal.sym(Bool, XM.Vmas.can(vs, rsp16, XW.U64.one(), False{}, True{}, False{}), True{}, hcan_w1) :
              {XE.Step.of_write(qa1, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{XE.Regs.set_rip(ra1, H.W64(0, 4195273)), m}, XM.Mem.store_bytes.if(_, vs, xb, nxt, rsp16, [XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(st)))]))) == XE.Step.next{qa2} : XE.Step};
             %Equal.sym(Word(8n), XW.U64.lo8(XW.U64.of_u8(XW.U64.lo8(st))), stb, lo8_st_eq(is3)) :
              {XE.Step.of_write(qa1, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{XE.Regs.set_rip(ra1, H.W64(0, 4195273)), m}, Some{XM.Mem{vs, XM.Bytes.set(xb, rsp16, _), nxt}})) == XE.Step.next{qa2} : XE.Step}; {==}))
          +sa2 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra2, xb1, nxt, 0n, ra3, xb1, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(65), By.Puts([139, 84, 36, 4], Nil{}), 10n, 5n,
            XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{2}, XS.Op.mem{XS.Ea.mem{Some{12}, None{}, 1, H.W64(0, 4)}}}, {==}, cs1, h7, +t => {==},
            (%Equal.sym(Maybe<&2, Word(32n)>, XM.Mem.load_u32(m1, a512_4), Some{H.bits(out_len)}, hld4_m1) :
              {XE.Exec.mov.of(qa2, XE.Regs.set_rip(ra2, H.W64(0, 4195278)), m1, XS.Width.w32{}, XS.Op.reg{2}, Maybe.map(&2, Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w), _)) == XE.Step.next{qa3} : XE.Step};
             %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(out_len)), H.W64(0, out_len), pad_bits_u32(out_len)) :
              {XE.Step.next{XE.State{MkRs(st, r1, XW.U64.zext32(_), st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195278), fl_sub), m1, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{qa3} : XE.Step};
             %Equal.sym(Word(64n), XW.U64.zext32(H.W64(0, out_len)), H.W64(0, out_len), u64_zext32_lo(0, out_len)) :
              {XE.Step.next{XE.State{MkRs(st, r1, _, st, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195278), fl_sub), m1, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{qa3} : XE.Step}; {==}))
          +sa3 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra3, xb1, nxt, 0n, ra4, xb2, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(137), By.Puts([84, 36, 1], Nil{}), 11n, 4n,
            XS.Instr.mov{XS.Width.w32{}, XS.Op.mem{XS.Ea.mem{Some{4}, None{}, 1, XW.U64.one()}}, XS.Op.reg{2}}, {==}, cs1, h8, +t => {==},
            (%Equal.sym(Bool, XM.Vmas.can(vs, rsp15, H.W64(0, 4), False{}, True{}, False{}), True{}, hcan_w4) :
              {XE.Step.of_write(qa3, Maybe.map(&2, XM.Mem, XE.WriteRes, m => XE.WriteRes{XE.Regs.set_rip(ra3, H.W64(0, 4195282)), m}, XM.Mem.store_bytes.if(_, vs, xb1, nxt, rsp15, XW.U64.to_bytes4(XW.U64.lo32(XW.U64.zext32(H.W64(0, out_len))))))) == XE.Step.next{qa4} : XE.Step};
             %Equal.sym(Word(64n), XW.U64.zext32(H.W64(0, out_len)), H.W64(0, out_len), u64_zext32_lo(0, out_len)) :
              {XE.Step.next{XE.State{ra4, XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes4(XW.U64.lo32(_)), xb1, rsp15), nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{qa4} : XE.Step};
             %Equal.sym(Word(32n), XW.U64.lo32(H.W64(0, out_len)), H.bits(out_len), lo32_w64_zero(out_len)) :
              {XE.Step.next{XE.State{ra4, XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes4(_), xb1, rsp15), nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{qa4} : XE.Step}; {==}))
          +sa4 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra4, xb2, nxt, 0n, ra5, xb2, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(72), By.Puts([137, 230], Nil{}), 12n, 3n,
            XS.Instr.mov{XS.Width.w64{}, XS.Op.reg{6}, XS.Op.reg{4}}, {==}, cs2, h9, +t => {==}, {==})
          +sa5 = XS0.step_vk.next(vk, bss, lo, hi, m0, ra5, xb2, nxt, 0n, ra6, xb2, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
            Sd.Byte.from_u32(186), By.Puts([5, 0, 0, 0], Nil{}), 10n, 5n,
            XS.Instr.mov_imm{XS.Width.w32{}, XS.Op.reg{2}, H.W64(0, 5)}, {==}, cs2, h10, +t => {==}, {==})
          XSt.steps.trans(1n, 5n, qa0, qa1, q_end, sa0,
          XSt.steps.trans(1n, 4n, qa1, qa2, q_end, sa1,
          XSt.steps.trans(1n, 3n, qa2, qa3, q_end, sa2,
          XSt.steps.trans(1n, 2n, qa3, qa4, q_end, sa3,
          XSt.steps.trans(1n, 1n, qa4, qa5, q_end, sa4, sa5)))))))
      %Equal.sym(XE.Regs, rs, MkRs(r0, r1, r2, r3, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl), ers) : XSt.Steps(EmitHdr.steps(is3), Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}, _, xb, bits), q_end)
      %Equal.sym(Word(64n), r0, st, er0) : XSt.Steps(EmitHdr.steps(is3), Mc.StateOf(Mc.Env{bss, lo, hi, m0, None{}, p0, p1, nxt, 0n, pages, grows, calls, sin, sout, mode}, MkRs(_, r1, r2, r3, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195252), fl), xb, bits), q_end)
      hst_all

# Phase 3B: 4 steps from 0x4003df (after first __write_all returns) to 0x4003ef (call __write_all for payload):
#   add rsp, 16; mov esi, [r12]; mov edx, [r12+4]; add rsi, r12
def session.after_run.prep_pay(+vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r3: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sin: Bs(), +sout: Bs(), +mode: XE.Mode, +out_ptr: U32, +out_len: U32,
  +hld0: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, H.W64(512, 0)) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +cs: St.CodeSame(xb, m0),
  +hb3: Mc.CodeSpan(Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252))) ->
  K.P2(
    XSt.Steps(4n,
      XE.State{MkRs(r0, r1, r2, r3, Stb.StackHdr.va(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195295), fl),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode},
      XE.State{MkRs(r0, r1, H.W64(0, out_len), r3, XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195311),
        XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}),
    Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311))):
  +pre = By.Puts([
    72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0
  ], Nil{})
  +i0 = By.Puts([72, 131, 196, 16], Nil{})
  +i1 = By.Puts([65, 139, 52, 36], Nil{})
  +i2 = By.Puts([65, 139, 84, 36, 4], Nil{})
  +i3 = By.Puts([76, 1, 230], Nil{})
  +i4 = By.Puts([232, 36, 0, 0, 0], Nil{})
  +rest = By.Puts([72, 133, 219, 116, 5, 233, 247, 254, 255, 255], Nil{})
  +t3 = K.app(Word(8n), i4, rest)
  +t2 = K.app(Word(8n), i3, t3)
  +t1 = K.app(Word(8n), i2, t2)
  +t0 = K.app(Word(8n), i1, t1)
  +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195295), {==}, hb3)
  +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195295), c0)
  +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195295), H.W64(0, 4195299), {==}, c0)
  +h1 = XS0.cs.l(i1, t1, bss, lo, hi, m0, H.W64(0, 4195299), c1)
  +c2 = XS0.cs.r(i1, t1, bss, lo, hi, m0, H.W64(0, 4195299), H.W64(0, 4195303), {==}, c1)
  +h2 = XS0.cs.l(i2, t2, bss, lo, hi, m0, H.W64(0, 4195303), c2)
  +c3 = XS0.cs.r(i2, t2, bss, lo, hi, m0, H.W64(0, 4195303), H.W64(0, 4195308), {==}, c2)
  +h3 = XS0.cs.l(i3, t3, bss, lo, hi, m0, H.W64(0, 4195308), c3)
  +c4 = XS0.cs.r(i3, t3, bss, lo, hi, m0, H.W64(0, 4195308), H.W64(0, 4195311), {==}, c3)
  +h4 = XS0.cs.l(i4, rest, bss, lo, hi, m0, H.W64(0, 4195311), c4)
  +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +rsp0 = XEl.Stack.rsp()
  +rsp16 = Stb.StackHdr.va()
  +fl1 = XW.Flags.add(64n, rsp16, H.W64(0, 16), rsp0)
  +fl4 = XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))
  +rs0 = MkRs(r0, r1, r2, r3, rsp16, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195295), fl)
  +rs1 = MkRs(r0, r1, r2, r3, rsp0, rsp16, r6, r7, r8, r9, r10, r11, H.W64(0, 4195299), fl1)
  +rs2 = MkRs(r0, r1, r2, r3, rsp0, rsp16, H.W64(0, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195303), fl1)
  +rs3 = MkRs(r0, r1, H.W64(0, out_len), r3, rsp0, rsp16, H.W64(0, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195308), fl1)
  +rs4 = MkRs(r0, r1, H.W64(0, out_len), r3, rsp0, rsp16, H.W64(512, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195311), fl4)
  +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q4: XE.State = XE.State{rs4, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(72), By.Puts([131, 196, 16], Nil{}), 11n, 4n,
    XS.Instr.alu_imm{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{4}, H.W64(0, 16)}, {==}, cs, h0, +t => {==}, {==})
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(65), By.Puts([139, 52, 36], Nil{}), 11n, 4n,
    XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{6}, XS.Op.mem{XS.Ea.mem{Some{12}, None{}, 1, XW.U64.zero()}}}, {==}, cs, h1, +t => {==},
    (%Equal.sym(Maybe<&2, Word(32n)>, XM.Mem.load_u32(mem, H.W64(512, 0)), Some{H.bits(out_ptr)}, hld0) :
      {XE.Exec.mov.of(q1, XE.Regs.set_rip(rs1, H.W64(0, 4195303)), mem, XS.Width.w32{}, XS.Op.reg{6}, Maybe.map(&2, Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w), _)) == XE.Step.next{q2} : XE.Step};
     %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(out_ptr)), H.W64(0, out_ptr), pad_bits_u32(out_ptr)) :
      {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, rsp0, rsp16, XW.U64.zext32(_), r7, r8, r9, r10, r11, H.W64(0, 4195303), fl1), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{q2} : XE.Step};
     %Equal.sym(Word(64n), XW.U64.zext32(H.W64(0, out_ptr)), H.W64(0, out_ptr), u64_zext32_lo(0, out_ptr)) :
      {XE.Step.next{XE.State{MkRs(r0, r1, r2, r3, rsp0, rsp16, _, r7, r8, r9, r10, r11, H.W64(0, 4195303), fl1), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{q2} : XE.Step}; {==}))
  +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(65), By.Puts([139, 84, 36, 4], Nil{}), 10n, 5n,
    XS.Instr.mov{XS.Width.w32{}, XS.Op.reg{2}, XS.Op.mem{XS.Ea.mem{Some{12}, None{}, 1, H.W64(0, 4)}}}, {==}, cs, h2, +t => {==},
    (%Equal.sym(Maybe<&2, Word(32n)>, XM.Mem.load_u32(mem, H.W64(512, 4)), Some{H.bits(out_len)}, hld4) :
      {XE.Exec.mov.of(q2, XE.Regs.set_rip(rs2, H.W64(0, 4195308)), mem, XS.Width.w32{}, XS.Op.reg{2}, Maybe.map(&2, Word(32n), Word(64n), w => Sd.Word.pad(32n, 32n, w), _)) == XE.Step.next{q3} : XE.Step};
     %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(out_len)), H.W64(0, out_len), pad_bits_u32(out_len)) :
      {XE.Step.next{XE.State{MkRs(r0, r1, XW.U64.zext32(_), r3, rsp0, rsp16, H.W64(0, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195308), fl1), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{q3} : XE.Step};
     %Equal.sym(Word(64n), XW.U64.zext32(H.W64(0, out_len)), H.W64(0, out_len), u64_zext32_lo(0, out_len)) :
      {XE.Step.next{XE.State{MkRs(r0, r1, _, r3, rsp0, rsp16, H.W64(0, out_ptr), r7, r8, r9, r10, r11, H.W64(0, 4195308), fl1), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{q3} : XE.Step}; {==}))
  +s3 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs3, xb, nxt, 0n, rs4, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(76), By.Puts([1, 230], Nil{}), 12n, 3n,
    XS.Instr.alu{XS.AluOp.add{}, XS.Width.w64{}, XS.Op.reg{6}, XS.Op.reg{12}}, {==}, cs, h3, +t => {==},
    (%Equal.sym(Word(64n), Word.add(64n, H.W64(0, out_ptr), St.Heap.va()), H.W64(512, out_ptr), add_lo_heap(out_ptr)) :
      {XE.Step.next{XE.State{MkRs(r0, r1, H.W64(0, out_len), r3, rsp0, rsp16, _, r7, r8, r9, r10, r11, H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), _)), mem, 0n, pages, grows, calls, bits, sin, sout, mode}} == XE.Step.next{q4} : XE.Step}; {==}))
  (XSt.steps.trans(1n, 3n, q0, q1, q4, s0, XSt.steps.trans(1n, 2n, q1, q2, q4, s1, XSt.steps.trans(1n, 1n, q2, q3, q4, s2, s3))), h4)

# Phase 3C: tail at 0x4003f4 (after second __write_all returns):
#   is3=False (rbx=0): 2 steps to 0x4003fe + 3 steps exit_0 = 5 steps to Step.exit{0}
#   is3=True  (rbx=3): 3 steps to 0x4002f5 (next turn!)
def session.after_run.done_halt(+vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sin: Bs(), +sout: Bs(), +mode: XE.Mode,
  +cs: St.CodeSame(xb, m0),
  +hb3: Mc.CodeSpan(Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  XS0.ExitRes(5n,
    XE.State{MkRs(r0, r1, r2, XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195316), fl),
      XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode},
    XW.U64.zero(), sout, mode):
  +pre = By.Puts([
    72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16,
    65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0
  ], Nil{})
  +i0 = By.Puts([72, 133, 219], Nil{})
  +i1 = By.Puts([116, 5], Nil{})
  +i2 = By.Puts([233, 247, 254, 255, 255], Nil{})
  +t0 = K.app(Word(8n), i1, i2)
  +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195316), {==}, hb3)
  +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195316), c0)
  +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195316), H.W64(0, 4195319), {==}, c0)
  +h1 = XS0.cs.l(i1, i2, bss, lo, hi, m0, H.W64(0, 4195319), c1)
  +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +fl1 = XW.Flags.logic(64n, XW.U64.zero())
  +rs0 = MkRs(r0, r1, r2, XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195316), fl)
  +rs1 = MkRs(r0, r1, r2, XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195319), fl1)
  +rs2 = MkRs(r0, r1, r2, XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195326), fl1)
  +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(72), By.Puts([133, 219], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs, h0, +t => {==}, {==})
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(116), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 5)}, {==}, cs, h1, +t => {==}, {==})
  +ex = XS0.exit_0(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, pages, grows, calls, bits, sin, sout, mode, {==}, cs, hc_ex)
  exit_res.prepend(2n, 3n, q0, q2, XW.U64.zero(), sout, mode, XSt.steps.trans(1n, 1n, q0, q1, q2, s0, s1), ex)

def session.after_run.done_loop(+vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +r0: Word(64n), +r1: Word(64n), +r2: Word(64n), +r6: Word(64n), +r7: Word(64n),
  +r8: Word(64n), +r9: Word(64n), +r10: Word(64n), +r11: Word(64n), +fl: XW.Flags,
  +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>,
  +sin: Bs(), +sout: Bs(), +mode: XE.Mode,
  +cs: St.CodeSame(xb, m0),
  +hb3: Mc.CodeSpan(Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252))) ->
  XSt.Steps(3n,
    XE.State{MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195316), fl),
      XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode},
    XE.State{MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), XW.Flags.logic(64n, H.W64(0, 3))),
      XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}, 0n, pages, grows, calls, bits, sin, sout, mode}):
  +pre = By.Puts([
    72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0, 232, 57, 0, 0, 0, 72, 131, 196, 16,
    65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0
  ], Nil{})
  +i0 = By.Puts([72, 133, 219], Nil{})
  +i1 = By.Puts([116, 5], Nil{})
  +i2 = By.Puts([233, 247, 254, 255, 255], Nil{})
  +t0 = K.app(Word(8n), i1, i2)
  +c0 = XS0.cs.r(pre, K.app(Word(8n), i0, t0), bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195316), {==}, hb3)
  +h0 = XS0.cs.l(i0, t0, bss, lo, hi, m0, H.W64(0, 4195316), c0)
  +c1 = XS0.cs.r(i0, t0, bss, lo, hi, m0, H.W64(0, 4195316), H.W64(0, 4195319), {==}, c0)
  +h1 = XS0.cs.l(i1, i2, bss, lo, hi, m0, H.W64(0, 4195319), c1)
  +h2 = XS0.cs.r(i1, i2, bss, lo, hi, m0, H.W64(0, 4195319), H.W64(0, 4195321), {==}, c1)
  +mem: XM.Mem = XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb, nxt}
  +fl1 = XW.Flags.logic(64n, H.W64(0, 3))
  +rs0 = MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195316), fl)
  +rs1 = MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195319), fl1)
  +rs2 = MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195321), fl1)
  +rs3 = MkRs(r0, r1, r2, H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(), r6, r7, r8, r9, r10, r11, H.W64(0, 4195061), fl1)
  +q0: XE.State = XE.State{rs0, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q1: XE.State = XE.State{rs1, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q2: XE.State = XE.State{rs2, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +q3: XE.State = XE.State{rs3, mem, 0n, pages, grows, calls, bits, sin, sout, mode}
  +s0 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs0, xb, nxt, 0n, rs1, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(72), By.Puts([133, 219], Nil{}), 12n, 3n, XS.Instr.alu{XS.AluOp.test{}, XS.Width.w64{}, XS.Op.reg{3}, XS.Op.reg{3}}, {==}, cs, h0, +t => {==}, {==})
  +s1 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs1, xb, nxt, 0n, rs2, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(116), By.Puts([5], Nil{}), 13n, 2n, XS.Instr.jcc_rel{XW.Cond.e{}, H.W64(0, 5)}, {==}, cs, h1, +t => {==}, {==})
  +s2 = XS0.step_vk.next(vk, bss, lo, hi, m0, rs2, xb, nxt, 0n, rs3, xb, nxt, 0n, vk, pages, grows, calls, bits, sin, sout, mode,
    Sd.Byte.from_u32(233), By.Puts([247, 254, 255, 255], Nil{}), 10n, 5n, XS.Instr.jmp_rel{XW.U64.sext32(H.bits(4294967031))}, {==}, cs, h2, +t => {==}, {==})
  XSt.steps.trans(1n, 2n, q0, q1, q3, s0, XSt.steps.trans(1n, 1n, q1, q2, q3, s1, s2))

# CodeSpan extractor for the first `call __write_all` (0x4003da, bytes [232, 57, 0, 0, 0])
def b3.call_hdr_span(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  +hb3: Mc.CodeSpan(Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252))) ->
  Mc.CodeSpan(By.Puts([232, 57, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195290)):
  +pre = By.Puts([
    72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0
  ], Nil{})
  +i = By.Puts([232, 57, 0, 0, 0], Nil{})
  +rest = By.Puts([
    72, 131, 196, 16, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
  ], Nil{})
  XS0.cs.l(i, rest, bss, lo, hi, m0, H.W64(0, 4195290), XS0.cs.r(pre, K.app(Word(8n), i, rest), bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195290), {==}, hb3))
