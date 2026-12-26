# Link: end-to-end X86 session proofs (Laws 1, 2, 3 of Link/spec.bend)
# ====================================================================
#
# Proves:
#   - ends_only  (Law 1: a_session_ends_only_as_its_program_does)
#   - ends_when  (Law 2: a_session_ends_when_its_program_does)
#   - in_subset  (Law 3: a_session_is_in_the_subset)
#
# Architecture:
#   0. Utilities: End.prepend, Frame.fits, limit17, read5_hdr, XEnded combinators
#   1. write_hdr_and_pay: unified concrete X86 transition for Stub.session status 0/3
#   2. Direct & Subset call wrappers for Rt.alloc (slot 23) and Rt.run (slot 24)
#   3. Laws 1 & 2: session.turn -> session.turns -> session.of_linked -> ends_only/when
#   4. Law 3: subset.loop -> in_subset

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X8
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as X
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/limits.bend as Lm
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/calls.bend as WCa
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/grow.bend as Gw
import ../../shared/wasm/host.bend as Hs
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/inst.bend as InW
import ../../shared/wasm/table.bend as Tb
import ../../shared/wasm/frag.bend as Fg
import ../../shared/wasm/array.bend as Ar
import ../../shared/x86/word.bend as Xw
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/elf.bend as El
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./low.bend as Lo
import ./valid.bend as Va
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./world.bend as Wl
import ./does.bend as Do
import ./ins_exps.bend as Ie
import ./ins_call.bend as Ic
import ./calls.bend as Cs
import ./fine.bend as Fi
import ./fits.bend as Ft
import ./source.bend as So
import ./world_of.bend as Wo
import ./laid_bytes.bend as Lb
import ./start.bend as St0
import ./turn_size.bend as Tz
import ./turn_put.bend as Tp
import ./turn_get.bend as Tg
import ./turn_call.bend as Tc
import ./turn.bend as Tu
import ./x86_state.bend as St
import ./x86_mem.bend as XMm
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_ctrl.bend as Ct
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_step.bend as Xs
import ./x86_sim.bend as Sm
import ./x86_init.bend as Xi
import ./x86_start.bend as XS0
import ./x86_depth.bend as Dp
import ./x86_stub.bend as Stb
import ./x86_session_blocks.bend as Sb

def Bs() -> Data:
  List<&2, Word(8n)>

def Out() -> Data:
  X8.X86.SessionOutcome

# ---------------------------------------------------------------------------
# 0. Utilities: End.prepend, Frame.fits, limit17, read5_hdr, XEnded combinators
# ---------------------------------------------------------------------------

def list.app_snoc(~A: Data, xs: List<&2, A>, +x: A, +ys: List<&2, A>) ->
  {List.append(&2, A, XE.List.snoc(~A, xs, x), ys) == List.append(&2, A, xs, Con{x, ys}) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+h, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{h, z},
        List.append(&2, A, XE.List.snoc(~A, rest, x), ys),
        List.append(&2, A, rest, Con{x, ys}),
        list.app_snoc(~A, rest, x, ys))

def End.prepend(acc: List<&2, Bs()>, e: Nt.End) -> Nt.End:
  match e:
    case Nt.End.halt{reqs, out}: Nt.End.halt{List.append(&2, Bs(), acc, reqs), out}
    case Nt.End.yield{reqs}: Nt.End.yield{List.append(&2, Bs(), acc, reqs)}
    case Nt.End.memory{}: Nt.End.memory{}
    case Nt.End.none{}: Nt.End.none{}
    case Nt.End.trap{}: Nt.End.trap{}
    case Nt.End.wrong{}: Nt.End.wrong{}
    case Nt.End.more{}: Nt.End.more{}

def end_prepend.nil(e: Nt.End) -> {End.prepend(Nil{}, e) == e : Nt.End}:
  match e:
    case Nt.End.halt{_, _}: {==}
    case Nt.End.yield{_}: {==}
    case Nt.End.memory{}: {==}
    case Nt.End.none{}: {==}
    case Nt.End.trap{}: {==}
    case Nt.End.wrong{}: {==}
    case Nt.End.more{}: {==}

def end_prepend.snoc(+acc: List<&2, Bs()>, +req: Bs(), e: Nt.End) ->
  {End.prepend(XE.List.snoc(~Bs(), acc, req), e) == End.prepend(acc, Nt.End.after(req, e)) : Nt.End}:
  match e:
    case Nt.End.halt{+reqs, +out}:
      Equal.cong(List<&2, Bs()>, Nt.End, z => Nt.End.halt{z, out},
        List.append(&2, Bs(), XE.List.snoc(~Bs(), acc, req), reqs),
        List.append(&2, Bs(), acc, Con{req, reqs}),
        list.app_snoc(~Bs(), acc, req, reqs))
    case Nt.End.yield{+reqs}:
      Equal.cong(List<&2, Bs()>, Nt.End, z => Nt.End.yield{z},
        List.append(&2, Bs(), XE.List.snoc(~Bs(), acc, req), reqs),
        List.append(&2, Bs(), acc, Con{req, reqs}),
        list.app_snoc(~Bs(), acc, req, reqs))
    case Nt.End.memory{}: {==}
    case Nt.End.none{}: {==}
    case Nt.End.trap{}: {==}
    case Nt.End.wrong{}: {==}
    case Nt.End.more{}: {==}

def end_prepend.snoc_yield(+acc: List<&2, Bs()>, +req: Bs()) ->
  {End.prepend(acc, Nt.End.yield{[req]}) == Nt.End.yield{XE.List.snoc(~Bs(), acc, req)} : Nt.End}:
  {==}

def end_prepend.halt_nil(+acc: List<&2, Bs()>, +out: Bs()) ->
  {End.prepend(acc, Nt.End.halt{Nil{}, out}) == Nt.End.halt{acc, out} : Nt.End}:
  Equal.cong(List<&2, Bs()>, Nt.End, z => Nt.End.halt{z, out},
    List.append(&2, Bs(), acc, Nil{}), acc, K.app.nil(Bs(), acc))

# Frame.fits(bs) == N.fits(32n, List.length(bs)) == Nt.Nat.fits(List.length(bs))
def u32_from_to.false(eqb: Bool, +n: Nat, hf: {N.fits(32n, n) == False{} : Bool},
  heq: {Nat.is_eq(U32.to_nat(U32.from_nat(n)), n) == eqb : Bool}) -> {eqb == False{} : Bool}:
  match eqb heq:
    case False{} _: {==}
    case True{} ht:
      +e_nat: {U32.to_nat(U32.from_nat(n)) == n : Nat} = K.eq.nat(U32.to_nat(U32.from_nat(n)), n, ht)
      +e_to: {N.to(32n, N.from(32n, n)) == n : Nat} =
        Equal.trans(Nat, N.to(32n, N.from(32n, n)), U32.to_nat(U32.from_nat(n)), n,
          Equal.cong(U32, Nat, u => U32.to_nat(u), U32{N.from(32n, n)}, U32.from_nat(n), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n))),
          e_nat)
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, N.fits(32n, n), False{}, Equal.sym(Bool, N.fits(32n, n), True{}, N.eq.fits(32n, n, e_to)), hf))

def u32_from_to.fits(b: Bool, +n: Nat, eb: {N.fits(32n, n) == b : Bool}) ->
  {Nat.is_eq(U32.to_nat(U32.from_nat(n)), n) == b : Bool}:
  match b eb:
    case True{} ht:
      +e1: {U32.to_nat(U32.from_nat(n)) == n : Nat} = Dp.u32_to_from_nat(n, ht)
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, e1) : {Nat.is_eq(_, n) == True{} : Bool}
      K.eq.refl(n)
    case False{} hf:
      u32_from_to.false(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), n, hf, {==})

def frame_fits.eq_nfits(+bs: Bs()) ->
  {XE.Frame.fits(bs) == N.fits(32n, List.length(&2, Word(8n), bs)) : Bool}:
  u32_from_to.fits(N.fits(32n, List.length(&2, Word(8n), bs)), List.length(&2, Word(8n), bs), {==})

def frame_fits.eq_nt(+bs: Bs()) ->
  {XE.Frame.fits(bs) == Nt.Nat.fits(List.length(&2, Word(8n), bs)) : Bool}:
  Equal.trans(Bool, XE.Frame.fits(bs), N.fits(32n, List.length(&2, Word(8n), bs)), Nt.Nat.fits(List.length(&2, Word(8n), bs)),
    frame_fits.eq_nfits(bs), Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), bs)), N.fits(32n, List.length(&2, Word(8n), bs)), Lm.fits.eq(List.length(&2, Word(8n), bs))))

# U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, pages), 65536n))
def allow17.eq(+pages: Word(64n)) ->
  {U32.is_le(17, Ex.Wasm.limit32(pages, None{})) == Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, pages), 65536n)) : Bool}:
  Equal.trans(Bool, U32.is_le(17, Ex.Wasm.limit32(pages, None{})),
    Nat.is_le(17n, U32.to_nat(Ex.Wasm.limit32(pages, None{}))),
    Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, pages), 65536n)),
    Wd.u32.le.to_nat_eq(17, Ex.Wasm.limit32(pages, None{})),
    Equal.cong(Nat, Bool, z => Nat.is_le(17n, z), Gw.Limit(pages), Nat.min(Word.to_nat(64n, pages), 65536n),
      Equal.sym(Nat, Nat.min(Word.to_nat(64n, pages), 65536n), Gw.Limit(pages), St0.limit(pages))))

# Length of XM.Bytes.read_list(k, xb, a) is k
def read_list.len(k: Nat, +xb: XM.Bytes, +a: Word(64n)) ->
  {List.length(&2, Word(8n), XM.Bytes.read_list(k, xb, a)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, Word(8n), XM.Bytes.read_list(p, xb, Word.add(64n, a, XW.U64.one()))), p,
        read_list.len(p, xb, Word.add(64n, a, XW.U64.one())))

# Strip store64 at rsp24 (Stack.rsp - 24) when reading a byte at a in StackHdr (rsp16..rsp12)
def get_store64_ne8(+xb: XM.Bytes, +a: Word(64n), +c: Word(64n), +v: Word(64n),
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  et: {XW.U64.to_bytes8(v) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()},
  h0: {a == c : Word(64n)} -> Empty,
  h1: {Word.add(64n, a, XW.U64.one()) == c : Word(64n)} -> Empty,
  h2: {Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty,
  h3: {Word.add(64n, Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty,
  h4: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty,
  h5: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty,
  h6: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty,
  h7: {Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()) == c : Word(64n)} -> Empty) ->
  {XM.Bytes.get(St.Bytes.store64(xb, a, v), c) == XM.Bytes.get(xb, c) : Word(8n)}:
  +a1 = Word.add(64n, a, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +x1 = XM.Bytes.set(xb, a, b0)
  +x2 = XM.Bytes.set(x1, a1, b1)
  +x3 = XM.Bytes.set(x2, a2, b2)
  +x4 = XM.Bytes.set(x3, a3, b3)
  +x5 = XM.Bytes.set(x4, a4, b4)
  +x6 = XM.Bytes.set(x5, a5, b5)
  +x7 = XM.Bytes.set(x6, a6, b6)
  %Equal.sym(Bs(), XW.U64.to_bytes8(v), [b0, b1, b2, b3, b4, b5, b6, b7], et) :
    {XM.Bytes.get(XM.Bytes.write_list(_, xb, a), c) == XM.Bytes.get(xb, c) : Word(8n)}
  Equal.trans(Word(8n), XM.Bytes.get(XM.Bytes.set(x7, a7, b7), c), XM.Bytes.get(x7, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x7, a7, c, b7, h7),
  Equal.trans(Word(8n), XM.Bytes.get(x7, c), XM.Bytes.get(x6, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x6, a6, c, b6, h6),
  Equal.trans(Word(8n), XM.Bytes.get(x6, c), XM.Bytes.get(x5, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x5, a5, c, b5, h5),
  Equal.trans(Word(8n), XM.Bytes.get(x5, c), XM.Bytes.get(x4, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x4, a4, c, b4, h4),
  Equal.trans(Word(8n), XM.Bytes.get(x4, c), XM.Bytes.get(x3, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x3, a3, c, b3, h3),
  Equal.trans(Word(8n), XM.Bytes.get(x3, c), XM.Bytes.get(x2, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x2, a2, c, b2, h2),
  Equal.trans(Word(8n), XM.Bytes.get(x2, c), XM.Bytes.get(x1, c), XM.Bytes.get(xb, c), Xm.bytes.get.set.ne(x1, a1, c, b1, h1),
  Xm.bytes.get.set.ne(xb, a, c, b0, h0))))))))

def StackHdr.rsp24() -> Word(64n):
  Word.sub(64n, Stb.StackHdr.va(), H.W64(0, 8))

def get_store64_rsp24_ret(+xb: XM.Bytes, +c: Word(64n),
  +h0: {XW.U64.eq(StackHdr.rsp24(), c) == False{} : Bool},
  +h1: {XW.U64.eq(Word.add(64n, StackHdr.rsp24(), XW.U64.one()), c) == False{} : Bool},
  +h2: {XW.U64.eq(Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), c) == False{} : Bool},
  +h3: {XW.U64.eq(Word.add(64n, Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), XW.U64.one()), c) == False{} : Bool},
  +h4: {XW.U64.eq(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), c) == False{} : Bool},
  +h5: {XW.U64.eq(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), c) == False{} : Bool},
  +h6: {XW.U64.eq(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), c) == False{} : Bool},
  +h7: {XW.U64.eq(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, StackHdr.rsp24(), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), c) == False{} : Bool}) ->
  {XM.Bytes.get(St.Bytes.store64(xb, StackHdr.rsp24(), H.W64(0, 4195295)), c) == XM.Bytes.get(xb, c) : Word(8n)}:
  +a0 = StackHdr.rsp24()
  +a1 = Word.add(64n, a0, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  get_store64_ne8(xb, a0, c, H.W64(0, 4195295),
    Sd.Byte.from_u32(223), Sd.Byte.from_u32(3), Sd.Byte.from_u32(64), Sd.Byte.from_u32(0),
    Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0),
    {==},
    Stb.w64_ne(a0, c, {==}, h0), Stb.w64_ne(a1, c, {==}, h1),
    Stb.w64_ne(a2, c, {==}, h2), Stb.w64_ne(a3, c, {==}, h3),
    Stb.w64_ne(a4, c, {==}, h4), Stb.w64_ne(a5, c, {==}, h5),
    Stb.w64_ne(a6, c, {==}, h6), Stb.w64_ne(a7, c, {==}, h7))

def read5_hdr.bytes(+xb: XM.Bytes, +st: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {XM.Bytes.read_list(5n, St.Bytes.store64(XM.Bytes.write_list([b0, b1, b2, b3], XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), StackHdr.rsp24(), H.W64(0, 4195295)), Stb.StackHdr.va()) ==
   [st, b0, b1, b2, b3] : Bs()}:
  +a0 = Stb.StackHdr.va()
  +a1 = Stb.StackHdr.va1()
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +x0 = XM.Bytes.set(xb, a0, st)
  +x1 = XM.Bytes.set(x0, a1, b0)
  +x2 = XM.Bytes.set(x1, a2, b1)
  +x3 = XM.Bytes.set(x2, a3, b2)
  +x4 = XM.Bytes.set(x3, a4, b3)
  +x5 = St.Bytes.store64(x4, StackHdr.rsp24(), H.W64(0, 4195295))
  +e0: {XM.Bytes.get(x5, a0) == st : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(x5, a0), XM.Bytes.get(x4, a0), st, get_store64_rsp24_ret(x4, a0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Equal.trans(Word(8n), XM.Bytes.get(x4, a0), XM.Bytes.get(x3, a0), st, Xm.bytes.get.set.ne(x3, a4, a0, b3, Stb.w64_ne(a4, a0, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x3, a0), XM.Bytes.get(x2, a0), st, Xm.bytes.get.set.ne(x2, a3, a0, b2, Stb.w64_ne(a3, a0, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x2, a0), XM.Bytes.get(x1, a0), st, Xm.bytes.get.set.ne(x1, a2, a0, b1, Stb.w64_ne(a2, a0, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x1, a0), XM.Bytes.get(x0, a0), st, Xm.bytes.get.set.ne(x0, a1, a0, b0, Stb.w64_ne(a1, a0, {==}, {==})),
    Xm.bytes.get.set.eq(xb, a0, st))))))
  +e1: {XM.Bytes.get(x5, a1) == b0 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(x5, a1), XM.Bytes.get(x4, a1), b0, get_store64_rsp24_ret(x4, a1, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Equal.trans(Word(8n), XM.Bytes.get(x4, a1), XM.Bytes.get(x3, a1), b0, Xm.bytes.get.set.ne(x3, a4, a1, b3, Stb.w64_ne(a4, a1, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x3, a1), XM.Bytes.get(x2, a1), b0, Xm.bytes.get.set.ne(x2, a3, a1, b2, Stb.w64_ne(a3, a1, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x2, a1), XM.Bytes.get(x1, a1), b0, Xm.bytes.get.set.ne(x1, a2, a1, b1, Stb.w64_ne(a2, a1, {==}, {==})),
    Xm.bytes.get.set.eq(x0, a1, b0)))))
  +e2: {XM.Bytes.get(x5, a2) == b1 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(x5, a2), XM.Bytes.get(x4, a2), b1, get_store64_rsp24_ret(x4, a2, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Equal.trans(Word(8n), XM.Bytes.get(x4, a2), XM.Bytes.get(x3, a2), b1, Xm.bytes.get.set.ne(x3, a4, a2, b3, Stb.w64_ne(a4, a2, {==}, {==})),
    Equal.trans(Word(8n), XM.Bytes.get(x3, a2), XM.Bytes.get(x2, a2), b1, Xm.bytes.get.set.ne(x2, a3, a2, b2, Stb.w64_ne(a3, a2, {==}, {==})),
    Xm.bytes.get.set.eq(x1, a2, b1))))
  +e3: {XM.Bytes.get(x5, a3) == b2 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(x5, a3), XM.Bytes.get(x4, a3), b2, get_store64_rsp24_ret(x4, a3, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Equal.trans(Word(8n), XM.Bytes.get(x4, a3), XM.Bytes.get(x3, a3), b2, Xm.bytes.get.set.ne(x3, a4, a3, b3, Stb.w64_ne(a4, a3, {==}, {==})),
    Xm.bytes.get.set.eq(x2, a3, b2)))
  +e4: {XM.Bytes.get(x5, a4) == b3 : Word(8n)} =
    Equal.trans(Word(8n), XM.Bytes.get(x5, a4), XM.Bytes.get(x4, a4), b3, get_store64_rsp24_ret(x4, a4, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    Xm.bytes.get.set.eq(x3, a4, b3))
  %Equal.sym(Word(8n), XM.Bytes.get(x5, a0), st, e0) : {Con{_, Con{XM.Bytes.get(x5, a1), Con{XM.Bytes.get(x5, a2), Con{XM.Bytes.get(x5, a3), Con{XM.Bytes.get(x5, a4), Nil{}}}}}} == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(x5, a1), b0, e1) : {Con{st, Con{_, Con{XM.Bytes.get(x5, a2), Con{XM.Bytes.get(x5, a3), Con{XM.Bytes.get(x5, a4), Nil{}}}}}} == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(x5, a2), b1, e2) : {Con{st, Con{b0, Con{_, Con{XM.Bytes.get(x5, a3), Con{XM.Bytes.get(x5, a4), Nil{}}}}}} == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(x5, a3), b2, e3) : {Con{st, Con{b0, Con{b1, Con{_, Con{XM.Bytes.get(x5, a4), Nil{}}}}}} == [st, b0, b1, b2, b3] : Bs()}
  %Equal.sym(Word(8n), XM.Bytes.get(x5, a4), b3, e4) : {Con{st, Con{b0, Con{b1, Con{b2, Con{_, Nil{}}}}}} == [st, b0, b1, b2, b3] : Bs()}
  {==}

def read5_hdr.p2(p: Word(8n) & Word(8n), +xb: XM.Bytes, +st: Word(8n), +b0: Word(8n), +b1: Word(8n)) ->
  {XM.Bytes.read_list(5n, St.Bytes.store64(XM.Bytes.write_list(Con{b0, Con{b1, XW.U64.to_bytes2(p)}}, XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), StackHdr.rsp24(), H.W64(0, 4195295)), Stb.StackHdr.va()) ==
   Con{st, Con{b0, Con{b1, XW.U64.to_bytes2(p)}}} : Bs()}:
  match p:
    case (+b2, +b3): read5_hdr.bytes(xb, st, b0, b1, b2, b3)

def read5_hdr.p3(p: Word(8n) & Word(16n), +xb: XM.Bytes, +st: Word(8n), +b0: Word(8n)) ->
  {XM.Bytes.read_list(5n, St.Bytes.store64(XM.Bytes.write_list(Con{b0, XW.U64.to_bytes3(p)}, XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), StackHdr.rsp24(), H.W64(0, 4195295)), Stb.StackHdr.va()) ==
   Con{st, Con{b0, XW.U64.to_bytes3(p)}} : Bs()}:
  match p:
    case (+b1, +r2): read5_hdr.p2(Sd.Word.split(8n, 8n, r2), xb, st, b0, b1)

def read5_hdr.p4(p: Word(8n) & Word(24n), +xb: XM.Bytes, +st: Word(8n)) ->
  {XM.Bytes.read_list(5n, St.Bytes.store64(XM.Bytes.write_list(XW.U64.to_bytes4.of(p), XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), StackHdr.rsp24(), H.W64(0, 4195295)), Stb.StackHdr.va()) ==
   Con{st, XW.U64.to_bytes4.of(p)} : Bs()}:
  match p:
    case (+b0, +r1): read5_hdr.p3(Sd.Word.split(8n, 16n, r1), xb, st, b0)

def read5_hdr(+xb: XM.Bytes, +st: Word(8n), +w: Word(32n)) ->
  {XM.Bytes.read_list(5n, St.Bytes.store64(Stb.Write5.xb(xb, st, w), StackHdr.rsp24(), H.W64(0, 4195295)), Stb.StackHdr.va()) ==
   Con{st, XW.U64.to_bytes4(w)} : Bs()}:
  read5_hdr.p4(Sd.Word.split(8n, 24n, w), xb, st)

# Unpack XW.U64.to_bytes4(H.bits(u)) into 4 bytes whose of_bytes4 equals H.bits(u)
def to_bytes4.unpack.p2(p: Word(8n) & Word(8n), +b0: Word(8n), +b1: Word(8n), +w: Word(32n),
  +ew: {XW.U64.to_bytes4(w) == Con{b0, Con{b1, XW.U64.to_bytes2(p)}} : Bs()}) ->
  Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(w) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == w : Word(32n)})>>>>:
  match p ew:
    case (+b2, +b3) +ew0:
      +heq: {XW.U64.of_bytes4(b0, b1, b2, b3) == w : Word(32n)} =
        (%ew0 : Sb.OfBytes4Eq(_, w); Sb.of_bytes4.to_bytes4(w))
      (b0, (b1, (b2, (b3, (ew0, heq)))))

def to_bytes4.unpack.p3(p: Word(8n) & Word(16n), +b0: Word(8n), +w: Word(32n),
  ew: {XW.U64.to_bytes4(w) == Con{b0, XW.U64.to_bytes3(p)} : Bs()}) ->
  Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(w) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == w : Word(32n)})>>>>:
  match p ew:
    case (+b1, +r2) ew0:
      to_bytes4.unpack.p2(Sd.Word.split(8n, 8n, r2), b0, b1, w, ew0)

def to_bytes4.unpack.p4(p: Word(8n) & Word(24n), +w: Word(32n),
  ew: {XW.U64.to_bytes4(w) == XW.U64.to_bytes4.of(p) : Bs()}) ->
  Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(w) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == w : Word(32n)})>>>>:
  match p ew:
    case (+b0, +r1) ew0:
      to_bytes4.unpack.p3(Sd.Word.split(8n, 16n, r1), b0, w, ew0)

def to_bytes4.unpack(+w: Word(32n)) ->
  Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(w) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == w : Word(32n)})>>>>:
  to_bytes4.unpack.p4(Sd.Word.split(8n, 24n, w), w, {==})

# XEnded: relates X86.session.loop outcome to Nt.End
def XEarly(+g: Nat, +b: Nat, -x: Out()) -> Data:
  K.P2({x == X8.X86.SessionOutcome.not_done{} : Out()}, {Nat.is_lt(g, b) == True{} : Bool})

def XRefused(+e0_cs: List<&2, Nat>, -x: Out()) -> Data:
  K.P2({X8.X86.holds(e0_cs, 16n) == False{} : Bool}, {x == X8.X86.SessionOutcome.out_of_stack{} : Out()})

def XKnown(+e: Nt.End, +g: Nat, +b: Nat, +e0_cs: List<&2, Nat>, -x: Out()) -> Data:
  Either<&2, &2, XEarly(g, b, x), Either<&2, &2, XRefused(e0_cs, x), {x == Ls.End.session(e) : Out()}>>

def XEnded(e: Nt.End, +k: Nat, +g: Nat, +b: Nat, +e0_cs: List<&2, Nat>, -x: Out()) -> Data:
  match e:
    case Nt.End.wrong{}: Unit
    case Nt.End.more{}:
      Either<&2, &2, {Nat.is_le(g, k) == False{} : Bool}, Either<&2, &2, XRefused(e0_cs, x), {x == X8.X86.SessionOutcome.not_done{} : Out()}>>
    case Nt.End.halt{+reqs, +out}: XKnown(Nt.End.halt{reqs, out}, g, b, e0_cs, x)
    case Nt.End.yield{+reqs}: XKnown(Nt.End.yield{reqs}, g, b, e0_cs, x)
    case Nt.End.memory{}: XKnown(Nt.End.memory{}, g, b, e0_cs, x)
    case Nt.End.none{}: XKnown(Nt.End.none{}, g, b, e0_cs, x)
    case Nt.End.trap{}: XKnown(Nt.End.trap{}, g, b, e0_cs, x)

def xended.early(e: Nt.End, -k: Nat, -g: Nat, -b: Nat, -e0_cs: List<&2, Nat>, -x: Out(), h: XEarly(g, b, x)) ->
  XEnded(e, k, g, b, e0_cs, x):
  match e:
    case Nt.End.halt{_, _}: Inl{h}
    case Nt.End.yield{_}: Inl{h}
    case Nt.End.memory{}: Inl{h}
    case Nt.End.none{}: Inl{h}
    case Nt.End.trap{}: Inl{h}
    case Nt.End.wrong{}: Unit{}
    case Nt.End.more{}:
      (ex, _) = h
      Inr{Inr{ex}}

def xended.refused(e: Nt.End, -k: Nat, -g: Nat, -b: Nat, -e0_cs: List<&2, Nat>, -x: Out(), h: XRefused(e0_cs, x)) ->
  XEnded(e, k, g, b, e0_cs, x):
  match e:
    case Nt.End.halt{_, _}: Inr{Inl{h}}
    case Nt.End.yield{_}: Inr{Inl{h}}
    case Nt.End.memory{}: Inr{Inl{h}}
    case Nt.End.none{}: Inr{Inl{h}}
    case Nt.End.trap{}: Inr{Inl{h}}
    case Nt.End.wrong{}: Unit{}
    case Nt.End.more{}: Inr{Inl{h}}

def xended.widen_b(e: Nt.End, +k: Nat, +g: Nat, +b1: Nat, +b2: Nat, +e0_cs: List<&2, Nat>, -x: Out(),
  hle: {Nat.is_le(b1, b2) == True{} : Bool}, h: XEnded(e, k, g, b1, e0_cs, x)) ->
  XEnded(e, k, g, b2, e0_cs, x):
  match e h:
    case Nt.End.wrong{} _: Unit{}
    case Nt.End.more{} hm: hm
    case Nt.End.halt{_, _} Inl{(ex, hl)}: Inl{(ex, K.lt.le.lt(g, b1, b2, hl, hle))}
    case Nt.End.halt{_, _} Inr{hr}: Inr{hr}
    case Nt.End.yield{_} Inl{(ex, hl)}: Inl{(ex, K.lt.le.lt(g, b1, b2, hl, hle))}
    case Nt.End.yield{_} Inr{hr}: Inr{hr}
    case Nt.End.memory{} Inl{(ex, hl)}: Inl{(ex, K.lt.le.lt(g, b1, b2, hl, hle))}
    case Nt.End.memory{} Inr{hr}: Inr{hr}
    case Nt.End.none{} Inl{(ex, hl)}: Inl{(ex, K.lt.le.lt(g, b1, b2, hl, hle))}
    case Nt.End.none{} Inr{hr}: Inr{hr}
    case Nt.End.trap{} Inl{(ex, hl)}: Inl{(ex, K.lt.le.lt(g, b1, b2, hl, hle))}
    case Nt.End.trap{} Inr{hr}: Inr{hr}

def xended.lift_sub(e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +a: Nat, +b: Nat, +e0_cs: List<&2, Nat>, -x: Out(),
  +hc_g: {Nat.is_le(c, g) == True{} : Bool}, +hc_a: {Nat.is_le(c, a) == True{} : Bool},
  h: XEnded(e, k, Nat.sub(g, c), b, e0_cs, x)) ->
  XEnded(e, k, g, Nat.add(a, b), e0_cs, x):
  match e h:
    case Nt.End.wrong{} _: Unit{}
    case Nt.End.more{} Inl{hm}:
      Inl{Tu.fuel.more(Nat.is_le(g, k), k, g, c, {==}, hc_g, hm)}
    case Nt.End.more{} Inr{hr}: Inr{hr}
    case Nt.End.halt{_, _} Inl{(ex, hl)}: Inl{(ex, Tu.fuel.lt(g, c, a, b, hc_g, hc_a, hl))}
    case Nt.End.halt{_, _} Inr{hr}: Inr{hr}
    case Nt.End.yield{_} Inl{(ex, hl)}: Inl{(ex, Tu.fuel.lt(g, c, a, b, hc_g, hc_a, hl))}
    case Nt.End.yield{_} Inr{hr}: Inr{hr}
    case Nt.End.memory{} Inl{(ex, hl)}: Inl{(ex, Tu.fuel.lt(g, c, a, b, hc_g, hc_a, hl))}
    case Nt.End.memory{} Inr{hr}: Inr{hr}
    case Nt.End.none{} Inl{(ex, hl)}: Inl{(ex, Tu.fuel.lt(g, c, a, b, hc_g, hc_a, hl))}
    case Nt.End.none{} Inr{hr}: Inr{hr}
    case Nt.End.trap{} Inl{(ex, hl)}: Inl{(ex, Tu.fuel.lt(g, c, a, b, hc_g, hc_a, hl))}
    case Nt.End.trap{} Inr{hr}: Inr{hr}

def nat_le_false_to_lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n h0: K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h0)
    case 0n 1n++q h0: K.ft({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h0)
    case 1n+_ 0n _: {==}
    case 1n+p 1n+q h0: nat_le_false_to_lt(p, q, h0)

def nat_lt_to_le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n++p 0n h0: K.ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h0)
    case 1n+p 1n+q h0: nat_lt_to_le(p, q, h0)

def xended.steps.go(ok: Bool, +e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +a: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q2: XE.State, +eok: {Nat.is_le(c, g) == ok : Bool},
  +hc_a: {Nat.is_le(c, a) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q2),
  cont: {Nat.is_le(c, g) == True{} : Bool} -> XEnded(e, k, Nat.sub(g, c), b, e0_cs, X8.X86.session.loop(Nat.sub(g, c), q2))) ->
  XEnded(e, k, g, Nat.add(a, b), e0_cs, X8.X86.session.loop(g, q1)):
  match ok eok:
    case False{} hf:
      +hlt_c = nat_le_false_to_lt(c, g, hf)
      +hnd = Dp.session_loop.early(g, c, q1, q2, nat_lt_to_le(g, c, hlt_c), hst)
      +hlt_ab = K.lt.le.lt(g, c, Nat.add(a, b), hlt_c, K.le.trans(c, a, Nat.add(a, b), hc_a, K.le.add(a, b)))
      xended.early(e, k, g, Nat.add(a, b), e0_cs, X8.X86.session.loop(g, q1), (hnd, hlt_ab))
    case True{} ht:
      %Equal.sym(Out(), X8.X86.session.loop(g, q1), X8.X86.session.loop(Nat.sub(g, c), q2),
        Dp.session_loop.sub(g, c, q1, q2, ht, hst)) : XEnded(e, k, g, Nat.add(a, b), e0_cs, _)
      xended.lift_sub(e, k, g, c, a, b, e0_cs, X8.X86.session.loop(Nat.sub(g, c), q2), ht, hc_a, cont(ht))

def xended.steps(+e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +a: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q2: XE.State, +hc_a: {Nat.is_le(c, a) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q2),
  cont: {Nat.is_le(c, g) == True{} : Bool} -> XEnded(e, k, Nat.sub(g, c), b, e0_cs, X8.X86.session.loop(Nat.sub(g, c), q2))) ->
  XEnded(e, k, g, Nat.add(a, b), e0_cs, X8.X86.session.loop(g, q1)):
  xended.steps.go(Nat.is_le(c, g), e, k, g, c, a, b, e0_cs, q1, q2, {==}, hc_a, hst, cont)

def xended.of_term.go(ok: Bool, +e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q_pre: XE.State, +st: XE.Step, +eok: {Nat.is_le(1n+c, g) == ok : Bool},
  +hc_b: {Nat.is_le(1n+c, b) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q_pre),
  +hes: {XE.Exec.step(q_pre) == st : XE.Step},
  cont: XEnded(e, k, g, b, e0_cs, X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(g, 1n+c), z)))) ->
  XEnded(e, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  match ok eok:
    case False{} hf:
      +hlt = nat_le_false_to_lt(1n+c, g, hf)
      +hge = K.lt.le(g, 1n+c, hlt)
      +hnd = Dp.session_loop.early(g, c, q1, q_pre, hge, hst)
      xended.early(e, k, g, b, e0_cs, X8.X86.session.loop(g, q1), (hnd, K.lt.le.lt(g, 1n+c, b, hlt, hc_b)))
    case True{} ht:
      %Equal.sym(Out(), X8.X86.session.loop(g, q1), X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(g, 1n+c), z)),
        Dp.session_loop.step_end(g, c, q1, q_pre, st, ht, hst, hes)) : XEnded(e, k, g, b, e0_cs, _)
      cont

def xended.of_term(+e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q_pre: XE.State, +st: XE.Step,
  +hc_b: {Nat.is_le(1n+c, b) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q_pre),
  +hes: {XE.Exec.step(q_pre) == st : XE.Step},
  cont: XEnded(e, k, g, b, e0_cs, X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(g, 1n+c), z)))) ->
  XEnded(e, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  xended.of_term.go(Nat.is_le(1n+c, g), e, k, g, c, b, e0_cs, q1, q_pre, st, {==}, hc_b, hst, hes, cont)

def xended.of_oos(+e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q_pre: XE.State,
  +hc_b: {Nat.is_le(1n+c, b) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q_pre),
  +hoos: {XE.Exec.step(q_pre) == XE.Step.out_of_stack{} : XE.Step},
  +hhf: {X8.X86.holds(e0_cs, 16n) == False{} : Bool}) ->
  XEnded(e, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  xended.of_term(e, k, g, c, b, e0_cs, q1, q_pre, XE.Step.out_of_stack{}, hc_b, hst, hoos,
    xended.refused(e, k, g, b, e0_cs, X8.X86.SessionOutcome.out_of_stack{}, (hhf, {==})))

def xended.of_oos_more(+k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q_pre: XE.State,
  +hst: XSt.Steps(c, q1, q_pre),
  +hoos: {XE.Exec.step(q_pre) == XE.Step.out_of_stack{} : XE.Step},
  +hhf: {X8.X86.holds(e0_cs, 16n) == False{} : Bool}) ->
  XEnded(Nt.End.more{}, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  xended.of_term(Nt.End.more{}, k, g, c, 1n+c, e0_cs, q1, q_pre, XE.Step.out_of_stack{}, K.le.refl(1n+c), hst, hoos,
    Inr{Inl{(hhf, {==})}})

def xended.of_more_steps.go(ok: Bool, +k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q2: XE.State, +eok: {Nat.is_le(g, k) == ok : Bool},
  +hk_c: {Nat.is_le(k, c) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q2)) ->
  XEnded(Nt.End.more{}, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  match ok eok:
    case False{} hf: Inl{hf}
    case True{} ht:
      Inr{Inr{Dp.session_loop.early(g, c, q1, q2, K.le.trans(g, k, c, ht, hk_c), hst)}}

def xended.of_more_steps(+k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +q2: XE.State, +hk_c: {Nat.is_le(k, c) == True{} : Bool},
  +hst: XSt.Steps(c, q1, q2)) ->
  XEnded(Nt.End.more{}, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  xended.of_more_steps.go(Nat.is_le(g, k), k, g, c, b, e0_cs, q1, q2, {==}, hk_c, hst)

def xended.of_known_exit(+e: Nt.End, +k: Nat, +g: Nat, +c: Nat, +b: Nat, +e0_cs: List<&2, Nat>,
  +q1: XE.State, +code: Word(64n), +sout: Bs(), +mode: XE.Mode,
  +hc_b: {Nat.is_le(1n+c, b) == True{} : Bool},
  +hex: XS0.ExitRes(c, q1, code, sout, mode),
  +eq: {X8.X86.session.exit(XW.U64.eq(code, XW.U64.zero()), XW.U64.eq(code, XW.U64.one()), XW.U64.eq(code, XW.U64.from_nat(2n)), mode) == Ls.End.session(e) : Out()},
  hknown: {X8.X86.session.exit(XW.U64.eq(code, XW.U64.zero()), XW.U64.eq(code, XW.U64.one()), XW.U64.eq(code, XW.U64.from_nat(2n)), mode) == Ls.End.session(e) : Out()} ->
    XEnded(e, k, g, b, e0_cs, X8.X86.session.exit(XW.U64.eq(code, XW.U64.zero()), XW.U64.eq(code, XW.U64.one()), XW.U64.eq(code, XW.U64.from_nat(2n)), mode))) ->
  XEnded(e, k, g, b, e0_cs, X8.X86.session.loop(g, q1)):
  (+q_pre, (hst, hes)) = hex
  xended.of_term(e, k, g, c, b, e0_cs, q1, q_pre, XE.Step.exit{code, sout, mode}, hc_b, hst, hes, hknown(eq))

# Subset (Law 3) loop combinators: X86.session.loop(f, q) != unsupported{}
def out.is_unsup(o: Out()) -> Bool:
  match o:
    case X8.X86.SessionOutcome.unsupported{}: True{}
    case _: False{}

def out.nd_ne_unsup(e: {X8.X86.SessionOutcome.not_done{} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.not_done{}, X8.X86.SessionOutcome.unsupported{}, e))

def out.oos_ne_unsup(e: {X8.X86.SessionOutcome.out_of_stack{} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.out_of_stack{}, X8.X86.SessionOutcome.unsupported{}, e))

def out.trap_ne_unsup(e: {X8.X86.SessionOutcome.trap{} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.trap{}, X8.X86.SessionOutcome.unsupported{}, e))

def out.oom_ne_unsup(e: {X8.X86.SessionOutcome.out_of_memory{} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.out_of_memory{}, X8.X86.SessionOutcome.unsupported{}, e))

def out.nores_ne_unsup(e: {X8.X86.SessionOutcome.no_result{} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.no_result{}, X8.X86.SessionOutcome.unsupported{}, e))

def out.halt_ne_unsup(+rs: List<&2, Bs()>, +out: Bs(),
  e: {X8.X86.SessionOutcome.halt{rs, out} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.halt{rs, out}, X8.X86.SessionOutcome.unsupported{}, e))

def out.yield_ne_unsup(+reqs: List<&2, Bs()>,
  e: {X8.X86.SessionOutcome.yield{reqs} == X8.X86.SessionOutcome.unsupported{} : Out()}) -> Empty:
  K.ff(Empty, Equal.cong(Out(), Bool, z => out.is_unsup(z), X8.X86.SessionOutcome.yield{reqs}, X8.X86.SessionOutcome.unsupported{}, e))

def subset.steps.go(ok: Bool, +f: Nat, +c: Nat, +q1: XE.State, +q2: XE.State,
  +eok: {Nat.is_le(c, f) == ok : Bool}, +hst: XSt.Steps(c, q1, q2),
  cont: {Nat.is_le(c, f) == True{} : Bool} -> {X8.X86.session.loop(Nat.sub(f, c), q2) != X8.X86.SessionOutcome.unsupported{} : Out()}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  match ok eok:
    case False{} hf:
      +hnd = Dp.session_loop.early(f, c, q1, q2, nat_lt_to_le(f, c, nat_le_false_to_lt(c, f, hf)), hst)
      %Equal.sym(Out(), X8.X86.session.loop(f, q1), X8.X86.SessionOutcome.not_done{}, hnd) : {_ != X8.X86.SessionOutcome.unsupported{} : Out()}
      out.nd_ne_unsup
    case True{} ht:
      %Equal.sym(Out(), X8.X86.session.loop(f, q1), X8.X86.session.loop(Nat.sub(f, c), q2),
        Dp.session_loop.sub(f, c, q1, q2, ht, hst)) : {_ != X8.X86.SessionOutcome.unsupported{} : Out()}
      cont(ht)

def subset.steps(+f: Nat, +c: Nat, +q1: XE.State, +q2: XE.State, +hst: XSt.Steps(c, q1, q2),
  cont: {Nat.is_le(c, f) == True{} : Bool} -> {X8.X86.session.loop(Nat.sub(f, c), q2) != X8.X86.SessionOutcome.unsupported{} : Out()}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  subset.steps.go(Nat.is_le(c, f), f, c, q1, q2, {==}, hst, cont)

def subset.of_term.go(ok: Bool, +f: Nat, +c: Nat, +q1: XE.State, +q_pre: XE.State, +st: XE.Step,
  +eok: {Nat.is_le(1n+c, f) == ok : Bool}, +hst: XSt.Steps(c, q1, q_pre), +hes: {XE.Exec.step(q_pre) == st : XE.Step},
  hnu: {X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(f, 1n+c), z)) != X8.X86.SessionOutcome.unsupported{} : Out()}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  match ok eok:
    case False{} hf:
      +hnd = Dp.session_loop.early(f, c, q1, q_pre, K.lt.le(f, 1n+c, nat_le_false_to_lt(1n+c, f, hf)), hst)
      %Equal.sym(Out(), X8.X86.session.loop(f, q1), X8.X86.SessionOutcome.not_done{}, hnd) : {_ != X8.X86.SessionOutcome.unsupported{} : Out()}
      out.nd_ne_unsup
    case True{} ht:
      %Equal.sym(Out(), X8.X86.session.loop(f, q1), X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(f, 1n+c), z)),
        Dp.session_loop.step_end(f, c, q1, q_pre, st, ht, hst, hes)) : {_ != X8.X86.SessionOutcome.unsupported{} : Out()}
      hnu

def subset.of_term(+f: Nat, +c: Nat, +q1: XE.State, +q_pre: XE.State, +st: XE.Step,
  +hst: XSt.Steps(c, q1, q_pre), +hes: {XE.Exec.step(q_pre) == st : XE.Step},
  hnu: {X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(f, 1n+c), z)) != X8.X86.SessionOutcome.unsupported{} : Out()}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  subset.of_term.go(Nat.is_le(1n+c, f), f, c, q1, q_pre, st, {==}, hst, hes, hnu)

def session_exit.ne_unsup(is0: Bool, is1: Bool, is2: Bool, mode: XE.Mode) ->
  {X8.X86.session.exit(is0, is1, is2, mode) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  match is0 is1 is2 mode:
    case True{} _ _ XE.Mode.session{+rs, _, Some{+o}}: out.halt_ne_unsup(rs, o)
    case True{} _ _ XE.Mode.session{_, _, None{}}: out.trap_ne_unsup
    case True{} _ _ XE.Mode.batch{}: out.trap_ne_unsup
    case False{} True{} _ _: out.oom_ne_unsup
    case False{} False{} True{} _: out.nores_ne_unsup
    case False{} False{} False{} _: out.trap_ne_unsup

def subset.of_exit(+f: Nat, +c: Nat, +q1: XE.State, +code: Word(64n), +sout: Bs(), +mode: XE.Mode,
  hex: XS0.ExitRes(c, q1, code, sout, mode)) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  (+q_pre, (hst, hes)) = hex
  subset.of_term(f, c, q1, q_pre, XE.Step.exit{code, sout, mode}, hst, hes,
    session_exit.ne_unsup(XW.U64.eq(code, XW.U64.zero()), XW.U64.eq(code, XW.U64.one()), XW.U64.eq(code, XW.U64.from_nat(2n)), mode))

def subset.of_oos(+f: Nat, +c: Nat, +q1: XE.State, +q_pre: XE.State,
  +hst: XSt.Steps(c, q1, q_pre), +hoos: {XE.Exec.step(q_pre) == XE.Step.out_of_stack{} : XE.Step}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  subset.of_term(f, c, q1, q_pre, XE.Step.out_of_stack{}, hst, hoos, out.oos_ne_unsup)

def subset.of_trap(+f: Nat, +c: Nat, +q1: XE.State, +q_pre: XE.State,
  +hst: XSt.Steps(c, q1, q_pre), +htrap: {XE.Exec.step(q_pre) == XE.Step.trap{} : XE.Step}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  subset.of_term(f, c, q1, q_pre, XE.Step.trap{}, hst, htrap, out.trap_ne_unsup)

def subset.of_yield(+f: Nat, +c: Nat, +q1: XE.State, +q_pre: XE.State, +reqs: List<&2, Bs()>,
  +hst: XSt.Steps(c, q1, q_pre), +hy: {XE.Exec.step(q_pre) == XE.Step.yield{reqs} : XE.Step}) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  subset.of_term(f, c, q1, q_pre, XE.Step.yield{reqs}, hst, hy, out.yield_ne_unsup(reqs))

def subset.of_early(+f: Nat, +c: Nat, +q1: XE.State, +q2: XE.State,
  +hle: {Nat.is_le(f, c) == True{} : Bool}, +hst: XSt.Steps(c, q1, q2)) ->
  {X8.X86.session.loop(f, q1) != X8.X86.SessionOutcome.unsupported{} : Out()}:
  %Equal.sym(Out(), X8.X86.session.loop(f, q1), X8.X86.SessionOutcome.not_done{}, Dp.session_loop.early(f, c, q1, q2, hle, hst)) :
    {_ != X8.X86.SessionOutcome.unsupported{} : Out()}
  out.nd_ne_unsup

# ---------------------------------------------------------------------------
# 1. Unified write_hdr_and_pay for Stub.session status 0 (halt) and 3 (ask)
# ---------------------------------------------------------------------------

def PayCan(+e: Mc.Env, +out_ptr: U32, +out_len: U32) -> Bool:
  XM.Vmas.can(Mc.Env.vmas(e), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{})

def PayBytes(+xb: XM.Bytes, +out_ptr: U32, +out_len: U32) -> Bs():
  XM.Bytes.read_list(U32.to_nat(out_len), xb, H.W64(512, out_ptr))

# Structured outcome of running Stub.session from 0x4003b4 (after Rt.run returns 0 or 3)
type EmitRes<+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32> is Data:
  EmitRes.oos{
    k: Nat, s_pre: XE.State,
    hst: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), s_pre),
    hoos: {XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
    hk_le: {Nat.is_le(1n+k, 64n) == True{} : Bool},
    hhf: {X8.X86.holds(e0_cs, 16n) == False{} : Bool}}
  EmitRes.trap{
    k: Nat, s_pre: XE.State,
    hst: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), s_pre),
    htrap: {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step},
    hcan_f: {PayCan(e, out_ptr, out_len) == False{} : Bool},
    hne0: {U32.is_eq(out_len, 0) == False{} : Bool}}
  EmitRes.halt{
    k: Nat,
    eis0: {is3 == False{} : Bool},
    hk_le: {Nat.is_le(1n+k, 64n) == True{} : Bool},
    hex: XS0.ExitRes(k, Mc.StateOf(e, rs, xb, bits), XW.U64.zero(), Nil{},
      XE.Mode.session{acc, rs_q, Some{PayBytes(xb, out_ptr, out_len)}})}
  EmitRes.yield{
    k: Nat, s_pre: XE.State,
    eis3: {is3 == True{} : Bool},
    ersq: {rs_q == Nil{} : List<&2, Bs()>},
    hk_le: {Nat.is_le(1n+k, 64n) == True{} : Bool},
    hst: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), s_pre),
    hy: {XE.Exec.step(s_pre) == XE.Step.yield{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len))} : XE.Step}}
  EmitRes.next_oom{
    k: Nat, s_pre: XE.State, ni: Bs(), rs_q2: List<&2, Bs()>,
    eis3: {is3 == True{} : Bool},
    ersq: {rs_q == Con{ni, rs_q2} : List<&2, Bs()>},
    hfits_f: {XE.Frame.fits(ni) == False{} : Bool},
    hk_le: {Nat.is_le(1n+k, 64n) == True{} : Bool},
    hst: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), s_pre),
    hex: {XE.Exec.step(s_pre) == XE.Step.exit{XW.U64.one(), Nil{}, XE.Mode.session{acc, rs_q2, None{}}} : XE.Step}}
  EmitRes.next_loop{
    k: Nat, ni: Bs(), rs_q2: List<&2, Bs()>,
    e_end: Mc.Env, rs_end: XE.Regs, xb_end: XM.Bytes,
    eis3: {is3 == True{} : Bool},
    ersq: {rs_q == Con{ni, rs_q2} : List<&2, Bs()>},
    hfits_t: {XE.Frame.fits(ni) == True{} : Bool},
    hk_le: {Nat.is_le(k, 64n) == True{} : Bool},
    hk_pos: {Nat.is_le(1n, k) == True{} : Bool},
    hst: XSt.Steps(k, Mc.StateOf(e, rs, xb, bits), Mc.StateOf(e_end, rs_end, xb_end, bits)),
    erip: {XE.Regs.rip(rs_end) == H.W64(0, 4195061) : Word(64n)},
    hpin: Iv.PinnedRegs(rs_end, XEl.Stack.rsp(), Stb.StackHdr.va()),
    ebss: {Mc.Env.bss(e_end) == Mc.Env.bss(e) : U32},
    elo: {Mc.Env.lo(e_end) == Mc.Env.lo(e) : U32},
    ehi: {Mc.Env.hi(e_end) == Mc.Env.hi(e) : U32},
    em0: {Mc.Env.m0(e_end) == Mc.Env.m0(e) : XM.Bytes},
    epages: {Ct.Env.pages(e_end) == Ct.Env.pages(e) : Word(64n)},
    edep: {Mc.Env.depth(e_end) == 0n : Nat},
    eio: {Sm.Env.io(e_end) == Sm.IoState{None{}, XE.Frame.encode(ni), Nil{}, XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}} : Sm.IoState},
    hcalls: Sm.CallsImp(e0_cs, Ca.Env.calls(e_end)),
    hsr: Wd.StoreRel(e_end, xb_end, s, nf, XW.U64.from_nat(2n), tab),
    hfw: Wd.FnWorld(e_end, xb_end, ss, n, w, a_idx, r_idx, ns),
    hcs: St.CodeSame(xb_end, Mc.Env.m0(e))}

# Helper: reading payload bytes from xb after Write5 + store64(rsp24) + store64(rsp8) equals PayBytes(xb, out_ptr, out_len)
def hi_32767_ne_512(+a_stk: Word(64n), +c: Word(64n),
  +hhi_s: {St.Hi(a_stk) == 32767 : U32}, +hhi_c: {St.Hi(c) == 512 : U32}, h: {a_stk == c : Word(64n)}) -> Empty:
  +e_hi: {32767 == 512 : U32} =
    Equal.trans(U32, 32767, St.Hi(a_stk), 512, Equal.sym(U32, St.Hi(a_stk), 32767, hhi_s),
      Equal.trans(U32, St.Hi(a_stk), St.Hi(c), 512, Equal.cong(Word(64n), U32, z => St.Hi(z), a_stk, c, h), hhi_c))
  K.ft(Empty, (%Equal.sym(U32, 32767, 512, e_hi) : {U32.is_eq(32767, _) == False{} : Bool}; {==}))

def get_stack_ne_512(+xb: XM.Bytes, +a_stk: Word(64n), +b: Word(8n), +c: Word(64n),
  +hhi_s: {St.Hi(a_stk) == 32767 : U32}, +hhi_c: {St.Hi(c) == 512 : U32}) ->
  {XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), c) == XM.Bytes.get(xb, c) : Word(8n)}:
  Xm.bytes.get.set.ne(xb, a_stk, c, b, hi_32767_ne_512(a_stk, c, hhi_s, hhi_c))

def read_list.set_hi_32767.step(kp: Nat, +xb: XM.Bytes, +a_stk: Word(64n), +b: Word(8n),
  +hhi_s: {St.Hi(a_stk) == 32767 : U32}, +lo: U32,
  +eh: {XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), H.W64(512, lo)) == XM.Bytes.get(xb, H.W64(512, lo)) : Word(8n)},
  +hf1: {N.fits(32n, Nat.add(U32.to_nat(lo), kp)) == True{} : Bool},
  rec: @+lo2: U32 -> @+a2: Word(64n) -> {a2 == H.W64(512, lo2) : Word(64n)} ->
    {N.fits(32n, Nat.add(U32.to_nat(lo2), Nat.sub(kp, 1n))) == True{} : Bool} ->
    {XM.Bytes.read_list(kp, XM.Bytes.set(xb, a_stk, b), a2) == XM.Bytes.read_list(kp, xb, a2) : Bs()}) ->
  {Con{XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), H.W64(512, lo)), XM.Bytes.read_list(kp, XM.Bytes.set(xb, a_stk, b), Word.add(64n, H.W64(512, lo), XW.U64.one()))} ==
   Con{XM.Bytes.get(xb, H.W64(512, lo)), XM.Bytes.read_list(kp, xb, Word.add(64n, H.W64(512, lo), XW.U64.one()))} : Bs()}:
  match kp hf1 rec:
    case 0n _ _:
      Equal.cong(Word(8n), Bs(), z => [z], XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), H.W64(512, lo)), XM.Bytes.get(xb, H.W64(512, lo)), eh)
    case 1n+(+kp2) hf2 rec2:
      +hadd_s: {N.fits(32n, 1n+Nat.add(U32.to_nat(lo), kp2)) == True{} : Bool} =
        (%K.add.succ(U32.to_nat(lo), kp2) : {N.fits(32n, _) == True{} : Bool}; hf2)
      +hfit_lo1: {N.fits(32n, 1n+U32.to_nat(lo)) == True{} : Bool} =
        N.fits.add(32n, 1n+U32.to_nat(lo), kp2, hadd_s)
      +hnc1 = Stb.carry1_false.of_lt(lo, 0n, (%Equal.sym(Nat, Nat.add(U32.to_nat(lo), 0n), U32.to_nat(lo), K.add.zero(U32.to_nat(lo))) : {N.fits(32n, 1n+_) == True{} : Bool}; hfit_lo1))
      +e_a1 = Stb.h_w64_add1_no_carry(512, lo, hnc1)
      +e_inc = Wd.u32.inc.to_nat_of_fits(lo, hfit_lo1)
      +hf_next: {N.fits(32n, Nat.add(U32.to_nat(U32.inc(lo)), Nat.sub(kp2, 0n))) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.sub(kp2, 0n), kp2, K.sub.zero(kp2)) : {N.fits(32n, Nat.add(U32.to_nat(U32.inc(lo)), _)) == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.inc(lo)), 1n+U32.to_nat(lo), e_inc) : {N.fits(32n, Nat.add(_, kp2)) == True{} : Bool}; hadd_s)
      +et = rec2(U32.inc(lo), Word.add(64n, H.W64(512, lo), XW.U64.one()), e_a1, hf_next)
      %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), H.W64(512, lo)), XM.Bytes.get(xb, H.W64(512, lo)), eh) :
        {Con{_, XM.Bytes.read_list(1n+kp2, XM.Bytes.set(xb, a_stk, b), Word.add(64n, H.W64(512, lo), XW.U64.one()))} ==
         Con{XM.Bytes.get(xb, H.W64(512, lo)), XM.Bytes.read_list(1n+kp2, xb, Word.add(64n, H.W64(512, lo), XW.U64.one()))} : Bs()}
      Equal.cong(Bs(), Bs(), z => Con{XM.Bytes.get(xb, H.W64(512, lo)), z},
        XM.Bytes.read_list(1n+kp2, XM.Bytes.set(xb, a_stk, b), Word.add(64n, H.W64(512, lo), XW.U64.one())),
        XM.Bytes.read_list(1n+kp2, xb, Word.add(64n, H.W64(512, lo), XW.U64.one())), et)

def read_list.set_hi_32767(k: Nat, +xb: XM.Bytes, +a_stk: Word(64n), +b: Word(8n),
  +hhi_s: {St.Hi(a_stk) == 32767 : U32}, +a: Word(64n), +lo: U32,
  +ea: {a == H.W64(512, lo) : Word(64n)},
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool}) ->
  {XM.Bytes.read_list(k, XM.Bytes.set(xb, a_stk, b), a) == XM.Bytes.read_list(k, xb, a) : Bs()}:
  match k hfit:
    case 0n _: {==}
    case 1n+(+kp) hf1:
      %Equal.sym(Word(64n), a, H.W64(512, lo), ea) :
        {Con{XM.Bytes.get(XM.Bytes.set(xb, a_stk, b), _), XM.Bytes.read_list(kp, XM.Bytes.set(xb, a_stk, b), Word.add(64n, _, XW.U64.one()))} ==
         Con{XM.Bytes.get(xb, _), XM.Bytes.read_list(kp, xb, Word.add(64n, _, XW.U64.one()))} : Bs()}
      +eh = get_stack_ne_512(xb, a_stk, b, H.W64(512, lo), hhi_s, H.hi.of(512, lo))
      +hf1b: {N.fits(32n, Nat.add(U32.to_nat(lo), kp)) == True{} : Bool} =
        (%K.sub.zero(kp) : {N.fits(32n, Nat.add(U32.to_nat(lo), _)) == True{} : Bool}; hf1)
      read_list.set_hi_32767.step(kp, xb, a_stk, b, hhi_s, lo, eh, hf1b,
        lo2 => a2 => ea2 => hf2 => read_list.set_hi_32767(kp, xb, a_stk, b, hhi_s, a2, lo2, ea2, hf2))

def read_list.store64_stack.go(+k: Nat, +xb: XM.Bytes, +a_stk: Word(64n), +v: Word(64n), +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool},
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n),
  et: {XW.U64.to_bytes8(v) == [b0, b1, b2, b3, b4, b5, b6, b7] : Bs()},
  +h0: {St.Hi(a_stk) == 32767 : U32},
  +h1: {St.Hi(Word.add(64n, a_stk, XW.U64.one())) == 32767 : U32},
  +h2: {St.Hi(Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one())) == 32767 : U32},
  +h3: {St.Hi(Word.add(64n, Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one()), XW.U64.one())) == 32767 : U32},
  +h4: {St.Hi(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one())) == 32767 : U32},
  +h5: {St.Hi(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one())) == 32767 : U32},
  +h6: {St.Hi(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one())) == 32767 : U32},
  +h7: {St.Hi(Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, Word.add(64n, a_stk, XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one()), XW.U64.one())) == 32767 : U32}) ->
  {XM.Bytes.read_list(k, St.Bytes.store64(xb, a_stk, v), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  +a1 = Word.add(64n, a_stk, XW.U64.one())
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +a5 = Word.add(64n, a4, XW.U64.one())
  +a6 = Word.add(64n, a5, XW.U64.one())
  +a7 = Word.add(64n, a6, XW.U64.one())
  +x1 = XM.Bytes.set(xb, a_stk, b0)
  +x2 = XM.Bytes.set(x1, a1, b1)
  +x3 = XM.Bytes.set(x2, a2, b2)
  +x4 = XM.Bytes.set(x3, a3, b3)
  +x5 = XM.Bytes.set(x4, a4, b4)
  +x6 = XM.Bytes.set(x5, a5, b5)
  +x7 = XM.Bytes.set(x6, a6, b6)
  +p = H.W64(512, lo)
  %Equal.sym(Bs(), XW.U64.to_bytes8(v), [b0, b1, b2, b3, b4, b5, b6, b7], et) :
    {XM.Bytes.read_list(k, XM.Bytes.write_list(_, xb, a_stk), p) == XM.Bytes.read_list(k, xb, p) : Bs()}
  Equal.trans(Bs(), XM.Bytes.read_list(k, XM.Bytes.set(x7, a7, b7), p), XM.Bytes.read_list(k, x7, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x7, a7, b7, h7, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x7, p), XM.Bytes.read_list(k, x6, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x6, a6, b6, h6, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x6, p), XM.Bytes.read_list(k, x5, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x5, a5, b5, h5, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x5, p), XM.Bytes.read_list(k, x4, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x4, a4, b4, h4, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x4, p), XM.Bytes.read_list(k, x3, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x3, a3, b3, h3, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x3, p), XM.Bytes.read_list(k, x2, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x2, a2, b2, h2, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x2, p), XM.Bytes.read_list(k, x1, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x1, a1, b1, h1, p, lo, {==}, hfit),
  read_list.set_hi_32767(k, xb, a_stk, b0, h0, p, lo, {==}, hfit))))))))

def read_list.write5.bytes(+k: Nat, +xb: XM.Bytes, +st: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool}) ->
  {XM.Bytes.read_list(k, XM.Bytes.write_list([b0, b1, b2, b3], XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), H.W64(512, lo)) ==
   XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  +a0 = Stb.StackHdr.va()
  +a1 = Stb.StackHdr.va1()
  +a2 = Word.add(64n, a1, XW.U64.one())
  +a3 = Word.add(64n, a2, XW.U64.one())
  +a4 = Word.add(64n, a3, XW.U64.one())
  +x0 = XM.Bytes.set(xb, a0, st)
  +x1 = XM.Bytes.set(x0, a1, b0)
  +x2 = XM.Bytes.set(x1, a2, b1)
  +x3 = XM.Bytes.set(x2, a3, b2)
  +p = H.W64(512, lo)
  Equal.trans(Bs(), XM.Bytes.read_list(k, XM.Bytes.set(x3, a4, b3), p), XM.Bytes.read_list(k, x3, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x3, a4, b3, {==}, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x3, p), XM.Bytes.read_list(k, x2, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x2, a3, b2, {==}, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x2, p), XM.Bytes.read_list(k, x1, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x1, a2, b1, {==}, p, lo, {==}, hfit),
  Equal.trans(Bs(), XM.Bytes.read_list(k, x1, p), XM.Bytes.read_list(k, x0, p), XM.Bytes.read_list(k, xb, p), read_list.set_hi_32767(k, x0, a1, b0, {==}, p, lo, {==}, hfit),
  read_list.set_hi_32767(k, xb, a0, st, {==}, p, lo, {==}, hfit)))))

def read_list.write5.go(+k: Nat, +xb: XM.Bytes, +st: Word(8n), +w: Word(32n), +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool},
  u: Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
    K.P2({XW.U64.to_bytes4(w) == [b0, b1, b2, b3] : Bs()}, {XW.U64.of_bytes4(b0, b1, b2, b3) == w : Word(32n)})>>>>) ->
  {XM.Bytes.read_list(k, Stb.Write5.xb(xb, st, w), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  (+b0, (+b1, (+b2, (+b3, (et, _))))) = u
  %Equal.sym(Bs(), XW.U64.to_bytes4(w), [b0, b1, b2, b3], et) :
    {XM.Bytes.read_list(k, XM.Bytes.write_list(_, XM.Bytes.set(xb, Stb.StackHdr.va(), st), Stb.StackHdr.va1()), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}
  read_list.write5.bytes(k, xb, st, b0, b1, b2, b3, lo, hfit)

def read_list.write5(+k: Nat, +xb: XM.Bytes, +st: Word(8n), +w: Word(32n), +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool}) ->
  {XM.Bytes.read_list(k, Stb.Write5.xb(xb, st, w), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  read_list.write5.go(k, xb, st, w, lo, hfit, to_bytes4.unpack(w))

def fits_of_le_top.go(+w: Nat, +a: Nat, k: Nat, +top: Nat, +etop: {top == Q.times2(w, 1n) : Nat},
  +hk: {Nat.is_lt(0n, k) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(a, k), top) == True{} : Bool}) ->
  {N.fits(w, Nat.add(a, Nat.sub(k, 1n))) == True{} : Bool}:
  match k hk hle:
    case 0n h0 _: K.ff({N.fits(w, Nat.add(a, 0n)) == True{} : Bool}, h0)
    case 1n+(+kp) _ hle1:
      +hle_s: {Nat.is_le(1n+Nat.add(a, kp), top) == True{} : Bool} =
        (%K.add.succ(a, kp) : {Nat.is_le(_, top) == True{} : Bool}; hle1)
      +hlt: {Nat.is_lt(Nat.add(a, kp), Q.times2(w, 1n)) == True{} : Bool} =
        (%etop : {Nat.is_lt(Nat.add(a, kp), _) == True{} : Bool};
         K.le.lt(Nat.add(a, kp), top, hle_s))
      %Equal.sym(Nat, Nat.sub(kp, 0n), kp, K.sub.zero(kp)) : {N.fits(w, Nat.add(a, _)) == True{} : Bool}
      A.fits.lt(w, Nat.add(a, kp), hlt)

def fits_of_le_16(+k: Nat, +a: Nat, +n: Nat, +p: Nat,
  +hn: {Nat.is_lt(0n, n) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(a, n), Q.times2(16n, p)) == True{} : Bool},
  +hp: {Nat.is_le(p, Q.times2(k, 1n)) == True{} : Bool}) ->
  {N.fits(Nat.add(k, 16n), Nat.add(a, Nat.sub(n, 1n))) == True{} : Bool}:
  +hle_top: {Nat.is_le(Nat.add(a, n), Hs.Top(k)) == True{} : Bool} =
    K.le.trans(Nat.add(a, n), Q.times2(16n, p), Hs.Top(k), hle,
      (%Equal.sym(Nat, Hs.Top(k), Q.times2(16n, Q.times2(k, 1n)), Hs.top(k)) : {Nat.is_le(Q.times2(16n, p), _) == True{} : Bool};
       A.times2.le(16n, p, Q.times2(k, 1n), hp)))
  fits_of_le_top.go(Nat.add(k, 16n), a, n, Hs.Top(k), {==}, hn, hle_top)

# When XM.Vmas.can(..., H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} with p0 <= 65536 and out_len > 0,
# N.fits(32n, U32.to_nat(out_ptr) + (U32.to_nat(out_len) - 1)) == True{}.
def heap_can_to_fits32(+e: Mc.Env, +p0: U32, +out_ptr: U32, +out_len: U32,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hpos: {Nat.is_lt(0n, U32.to_nat(out_len)) == True{} : Bool},
  +hcan: {PayCan(e, out_ptr, out_len) == True{} : Bool}) ->
  {N.fits(32n, Nat.add(U32.to_nat(out_ptr), Nat.sub(U32.to_nat(out_len), 1n))) == True{} : Bool}:
  match e ep0 hcode hcan:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +ep0w, +p1, _, _, _, _, _, _, _, _} ep00 hc0 hcan0:
      +hcan1: {XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool} =
        (%ep00 : {XM.Vmas.can(XMm.Vmas.of(batch, _, p1, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool}; hcan0)
      +hfits: {WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, out_len)) == True{} : Bool} =
        Equal.trans(Bool, WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, out_len)),
          XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}), True{},
          Equal.sym(Bool, XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}),
            WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, out_len)),
            Stb.heap_vma.can(batch, p0, p1, bss, lo, hi, out_ptr, out_len, True{}, False{}, h0g, h0l, hc0)),
          hcan1)
      +ea = Sb.w64_to_nat.zero_hi(out_ptr)
      +ek = Sb.w64_to_nat.zero_hi(out_len)
      +ew_a: {N.to(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr))) == U32.to_nat(out_ptr) : Nat} =
        Equal.trans(Nat, N.to(80n, Sd.Word.pad(64n, 16n, H.W64(0, out_ptr))), N.to(64n, H.W64(0, out_ptr)), U32.to_nat(out_ptr), N.to.pad(64n, 16n, H.W64(0, out_ptr)), ea)
      +ew_k: {N.to(80n, WmM.Wasm.Mem.wide(H.W64(0, out_len))) == U32.to_nat(out_len) : Nat} =
        Equal.trans(Nat, N.to(80n, Sd.Word.pad(64n, 16n, H.W64(0, out_len))), N.to(64n, H.W64(0, out_len)), U32.to_nat(out_len), N.to.pad(64n, 16n, H.W64(0, out_len)), ek)
      +hz: {Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)), WmM.Wasm.Mem.wide(H.W64(0, 0))) == WmM.Wasm.Mem.wide(H.W64(0, out_ptr)) : Word(80n)} =
        X.adc.zero(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)))
      +hf_sum: {N.fits(80n, Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len))) == True{} : Bool} =
        N.fits.more(64n, 16n, Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)),
          U.fits.sum64(U32.to_nat(out_ptr), U32.to_nat(out_len), A.fits.u32(out_ptr), A.fits.u32(out_len)))
      +wa = WmM.Wasm.Mem.wide(H.W64(0, out_ptr))
      +wk = WmM.Wasm.Mem.wide(H.W64(0, out_len))
      +ewa_from: {wa == N.from(80n, U32.to_nat(out_ptr)) : Word(80n)} =
        (%ew_a : {wa == N.from(80n, _) : Word(80n)}; Equal.sym(Word(80n), N.from(80n, N.to(80n, wa)), wa, Q.inc.to(80n, wa)))
      +ewk_from: {wk == N.from(80n, U32.to_nat(out_len)) : Word(80n)} =
        (%ew_k : {wk == N.from(80n, _) : Word(80n)}; Equal.sym(Word(80n), N.from(80n, N.to(80n, wk)), wk, Q.inc.to(80n, wk)))
      +e_add: {N.to(80n, Word.add(80n, Word.add(80n, wa, WmM.Wasm.Mem.wide(H.W64(0, 0))), wk)) ==
               Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)) : Nat} =
        (%Equal.sym(Word(80n), Word.add(80n, wa, WmM.Wasm.Mem.wide(H.W64(0, 0))), wa, hz) :
          {N.to(80n, Word.add(80n, _, wk)) == Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)) : Nat};
         %Equal.sym(Word(80n), wa, N.from(80n, U32.to_nat(out_ptr)), ewa_from) :
          {N.to(80n, Word.add(80n, _, wk)) == Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)) : Nat};
         %Equal.sym(Word(80n), wk, N.from(80n, U32.to_nat(out_len)), ewk_from) :
          {N.to(80n, Word.add(80n, N.from(80n, U32.to_nat(out_ptr)), _)) == Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)) : Nat};
         %Equal.sym(Word(80n), Word.add(80n, N.from(80n, U32.to_nat(out_ptr)), N.from(80n, U32.to_nat(out_len))),
           N.from(80n, Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len))), N.add(U32.to_nat(out_ptr), U32.to_nat(out_len), 80n)) :
          {N.to(80n, _) == Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)) : Nat};
         N.fits.eq(80n, Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)), hf_sum))
      +ep = Sb.w64_to_nat.zero_hi(p0)
      +ewp_from: {H.W64(0, p0) == N.from(64n, U32.to_nat(p0)) : Word(64n)} =
        (%ep : {H.W64(0, p0) == N.from(64n, _) : Word(64n)}; Equal.sym(Word(64n), N.from(64n, N.to(64n, H.W64(0, p0))), H.W64(0, p0), Q.inc.to(64n, H.W64(0, p0))))
      +hf_lim: {N.fits(80n, Q.times2(16n, U32.to_nat(p0))) == True{} : Bool} =
        N.fits.more(48n, 32n, Q.times2(16n, U32.to_nat(p0)), A.fits.times2(16n, 32n, U32.to_nat(p0), A.fits.u32(p0)))
      +e_lim: {N.to(80n, WmM.Wasm.Mem.size_bytes(H.W64(0, p0))) == Q.times2(16n, U32.to_nat(p0)) : Nat} =
        (%Equal.sym(Word(64n), H.W64(0, p0), N.from(64n, U32.to_nat(p0)), ewp_from) : {N.to(80n, Sd.Word.cat(16n, 64n, Word.zero(16n), _)) == Q.times2(16n, U32.to_nat(p0)) : Nat};
         %Equal.sym(Word(80n), Sd.Word.cat(16n, 64n, Word.zero(16n), N.from(64n, U32.to_nat(p0))), N.from(80n, Q.times2(16n, U32.to_nat(p0))), A.zeros(16n, 64n, U32.to_nat(p0))) :
          {N.to(80n, _) == Q.times2(16n, U32.to_nat(p0)) : Nat};
         N.fits.eq(80n, Q.times2(16n, U32.to_nat(p0)), hf_lim))
      +hle_p: {Nat.is_le(Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool} =
        (%e_add : {Nat.is_le(_, Q.times2(16n, U32.to_nat(p0))) == True{} : Bool};
         %e_lim : {Nat.is_le(N.to(80n, Word.add(80n, Word.add(80n, wa, WmM.Wasm.Mem.wide(H.W64(0, 0))), wk)), _) == True{} : Bool};
         %Q.cmp.to(80n, Word.add(80n, Word.add(80n, wa, WmM.Wasm.Mem.wide(H.W64(0, 0))), wk), WmM.Wasm.Mem.size_bytes(H.W64(0, p0))) : {Cmp.is_le(_) == True{} : Bool}; hfits)
      +hp_le_216: {Nat.is_le(U32.to_nat(p0), Q.times2(16n, 1n)) == True{} : Bool} =
        (%A.most() : {Nat.is_le(U32.to_nat(p0), _) == True{} : Bool};
         %Wd.u32.le.to_nat_eq(p0, 65536) : {_ == True{} : Bool}; h0l)
      fits_of_le_16(16n, U32.to_nat(out_ptr), U32.to_nat(out_len), U32.to_nat(p0), hpos, hle_p, hp_le_216)

# Continuation witness once a full frame (header + payload) has been delivered to Sys.write.session.status
type EmitContDone<+is3: Bool, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +sin2: Bs(), +mode2: XE.Mode, +pay: Bs()> is Data:
  EmitContDone.halt{
    eis0: {is3 == False{} : Bool},
    em2: {mode2 == XE.Mode.session{acc, rs_q, Some{pay}} : XE.Mode}}
  EmitContDone.loop{
    ni: Bs(), rs_q2: List<&2, Bs()>,
    eis3: {is3 == True{} : Bool},
    ersq: {rs_q == Con{ni, rs_q2} : List<&2, Bs()>},
    hfits_t: {XE.Frame.fits(ni) == True{} : Bool},
    esin2: {sin2 == XE.Frame.encode(ni) : Bs()},
    em2: {mode2 == XE.Mode.session{XE.List.snoc(~Bs(), acc, pay), rs_q2, None{}} : XE.Mode}}

# Unified finisher at 0x40031c (after 2nd __write_all returns): runs done_halt (5 steps + exit) or done_loop (3 steps)
def emit.finish(
  +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls2: List<&2, Nat>,
  +xb2: XM.Bytes, +sin2: Bs(), +mode2: XE.Mode,
  +r0_ret: Word(64n), +r6_ret: Word(64n), +fl_ret: XW.Flags,
  +k_ret: Nat, +hk_le: {Nat.is_le(Nat.add(k_ret, 6n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_ret) == True{} : Bool},
  +hst_to_ret: XSt.Steps(k_ret, Mc.StateOf(e, rs, xb, bits),
    XE.State{
      Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
        r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
      XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}),
  +hcalls2: Sm.CallsImp(e0_cs, calls2),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr2: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, sin2, Nil{}, mode2}, xb2, s, nf, XW.U64.from_nat(2n), tab),
  +hfw2: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, sin2, Nil{}, mode2}, xb2, ss, n, w, a_idx, r_idx, ns),
  +cs2: St.CodeSame(xb2, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  cont_done: EmitContDone<is3, acc, rs_q, sin2, mode2, PayBytes(xb, out_ptr, out_len)>) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match cont_done:
    case EmitContDone.halt{+eis0, +em2}:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +ex_h = Sb.session.after_run.done_halt(vk, bss, lo, hi, m0, r0_ret, H.W64(0, 4195369), XW.U64.zero(),
        r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        fl_ret, xb2, nxt, pages, grows, calls2, bits, sin2, Nil{}, mode2, cs2, hb3, hc_ex)
      +hst_to_ret0: XSt.Steps(k_ret, Mc.StateOf(e, rs, xb, bits),
        XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(),
          r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
          XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}) =
        (%eis0 : XSt.Steps(k_ret, Mc.StateOf(e, rs, xb, bits),
          XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(_)), XEl.Stack.rsp(), Stb.StackHdr.va(),
            r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
            XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}); hst_to_ret)
      +ex_all = Sb.exit_res.prepend(k_ret, 5n, Mc.StateOf(e, rs, xb, bits),
        XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), XW.U64.zero(), XEl.Stack.rsp(), Stb.StackHdr.va(),
          r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
          XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2},
        XW.U64.zero(), Nil{}, mode2, hst_to_ret0, ex_h)
      +ex_fin: XS0.ExitRes(Nat.add(k_ret, 5n), Mc.StateOf(e, rs, xb, bits), XW.U64.zero(), Nil{}, XE.Mode.session{acc, rs_q, Some{PayBytes(xb, out_ptr, out_len)}}) =
        (%em2 : XS0.ExitRes(Nat.add(k_ret, 5n), Mc.StateOf(e, rs, xb, bits), XW.U64.zero(), Nil{}, _); ex_all)
      +ek_eq: {1n+Nat.add(k_ret, 5n) == Nat.add(k_ret, 6n) : Nat} =
        Equal.sym(Nat, Nat.add(k_ret, 6n), 1n+Nat.add(k_ret, 5n), K.add.succ(k_ret, 5n))
      EmitRes.halt{Nat.add(k_ret, 5n), eis0,
        (%Equal.sym(Nat, 1n+Nat.add(k_ret, 5n), Nat.add(k_ret, 6n), ek_eq) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le), ex_fin}
    case EmitContDone.loop{+ni, +rs_q2, +eis3, +ersq, +hfits_t, +esin2, +em2}:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +e_end: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, sin2, Nil{}, mode2}
      +hst_lp = Sb.session.after_run.done_loop(vk, bss, lo, hi, m0, r0_ret, H.W64(0, 4195369), XW.U64.zero(),
        r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        fl_ret, xb2, nxt, pages, grows, calls2, bits, sin2, Nil{}, mode2, cs2, hb3)
      +hst_to_ret3: XSt.Steps(k_ret, Mc.StateOf(e, rs, xb, bits),
        XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(),
          r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
          XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}) =
        (%eis3 : XSt.Steps(k_ret, Mc.StateOf(e, rs, xb, bits),
          XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(_)), XEl.Stack.rsp(), Stb.StackHdr.va(),
            r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
            XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}); hst_to_ret)
      +rs_end = Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(),
        r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195061), XW.Flags.logic(64n, H.W64(0, 3)))
      +hst_all = XSt.steps.trans(k_ret, 3n, Mc.StateOf(e, rs, xb, bits),
        XE.State{Sb.MkRs(r0_ret, H.W64(0, 4195369), XW.U64.zero(), H.W64(0, 3), XEl.Stack.rsp(), Stb.StackHdr.va(),
          r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
          XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2},
        Mc.StateOf(e_end, rs_end, xb2, bits), hst_to_ret3, hst_lp)
      +ek_le: {Nat.is_le(Nat.add(k_ret, 3n), 64n) == True{} : Bool} =
        K.le.trans(Nat.add(k_ret, 3n), Nat.add(k_ret, 6n), 64n, K.le.mono(k_ret, 3n, 6n, {==}), hk_le)
      +ek_pos: {Nat.is_le(1n, Nat.add(k_ret, 3n)) == True{} : Bool} =
        K.le.trans(1n, k_ret, Nat.add(k_ret, 3n), hk_pos, K.le.add(k_ret, 3n))
      +eio: {Sm.Env.io(e_end) == Sm.IoState{None{}, XE.Frame.encode(ni), Nil{}, XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}} : Sm.IoState} =
        (%Equal.sym(Bs(), sin2, XE.Frame.encode(ni), esin2) : {Sm.IoState{None{}, _, Nil{}, mode2} == Sm.IoState{None{}, XE.Frame.encode(ni), Nil{}, XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}} : Sm.IoState};
         %Equal.sym(XE.Mode, mode2, XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}, em2) : {Sm.IoState{None{}, XE.Frame.encode(ni), Nil{}, _} == Sm.IoState{None{}, XE.Frame.encode(ni), Nil{}, XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}} : Sm.IoState}; {==})
      EmitRes.next_loop{Nat.add(k_ret, 3n), ni, rs_q2, e_end, rs_end, xb2,
        eis3, ersq, hfits_t, ek_le, ek_pos, hst_all, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))),
        Equal.sym(U32, Mc.Env.bss(e), bss, ebss), Equal.sym(U32, Mc.Env.lo(e), lo, elo),
        Equal.sym(U32, Mc.Env.hi(e), hi, ehi), Equal.sym(XM.Bytes, Mc.Env.m0(e), m0, em0),
        Equal.sym(Word(64n), Ct.Env.pages(e), pages, epages), {==}, eio, hcalls2, hsr2, hfw2,
        (%Equal.sym(XM.Bytes, Mc.Env.m0(e), m0, em0) : St.CodeSame(xb2, _); cs2)}

# Case split after header write syscall (out_len == 0):
#   writes 5-byte header, immediately triggers session status; then prep_pay + call __write_all(0) + emit.finish
def emit_len0.call2.go(gr2: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +rs_p2: XE.Regs, +sin2: Bs(), +mode2: XE.Mode,
  +k_pre: Nat, +hk_le: {Nat.is_le(Nat.add(k_pre, 10n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_pre) == True{} : Bool},
  +egr2: {XE.Calls.grant(calls1, 1n) == gr2 : Bool},
  +step_c: Bool.pick(Data, gr2,
    XSt.Steps(1n,
      Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, sin2, Nil{}, mode2),
      XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs_p2, H.W64(0, 4195316)), 4, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))), H.W64(0, 4195352)),
        XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), St.Bytes.store64(xb_h1, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, 4195316)), nxt},
        1n, pages, grows, XE.Calls.tail(calls1), bits, sin2, Nil{}, mode2}),
    {XE.Exec.step(Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, sin2, Nil{}, mode2)) == XE.Step.out_of_stack{} : XE.Step}),
  +hst_pre: XSt.Steps(k_pre, Mc.StateOf(e, rs, xb, bits),
    XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}),
  +ers_p2: {rs_p2 == Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
    H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311),
    XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))) : XE.Regs},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  +cont_done: EmitContDone<is3, acc, rs_q, sin2, mode2, Nil{}>) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0>:
  match gr2 egr2 step_c:
    case False{} egr_f hoos:
      EmitRes.oos{k_pre, XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2},
        hst_pre, hoos,
        K.le.trans(1n+k_pre, Nat.add(k_pre, 10n), 64n,
          (%Equal.sym(Nat, 1n+k_pre, Nat.add(k_pre, 1n), K.add.comm(1n, k_pre)) : {Nat.is_le(_, Nat.add(k_pre, 10n)) == True{} : Bool}; K.le.mono(k_pre, 1n, 10n, {==})), hk_le),
        Stb.calls_imp.deny(e0_cs, calls1, egr_f, hcalls1)}
    case True{} _ hst_c:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +xb2 = St.Bytes.store64(xb_h1, rsp8, H.W64(0, 4195316))
      +cs2 = Iv.code_same.store64.aligned(xb_h1, m0, rsp8, H.W64(0, 4195316), hcs1, ({==}, ({==}, {==})), {==})
      +calls2 = XE.Calls.tail(calls1)
      +hcalls2 = Stb.calls_imp.tail(e0_cs, calls1, hcalls1)
      +e_mid: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}
      +e_end: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, sin2, Nil{}, mode2}
      +p_sf = Stb.store64_stack.preserves(e_mid, xb_h1, s, nf, XW.U64.from_nat(2n), tab, ss, n, w, a_idx, r_idx, ns, rsp8, H.W64(0, 4195316), ({==}, ({==}, {==})), ({==}, {==}), hsr1, hfw1)
      +hsr2 = Wd.store_rel.with_dc(e_mid, 0n, calls2, xb2, s, nf, XW.U64.from_nat(2n), tab,
        K.p2.fst(Wd.StoreRel(e_mid, xb2, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb2, ss, n, w, a_idx, r_idx, ns), p_sf))
      +hfw2 = Wd.fn_world.with_env(e_mid, e_end, xb2, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==},
        K.p2.snd(Wd.StoreRel(e_mid, xb2, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb2, ss, n, w, a_idx, r_idx, ns), p_sf))
      +hcan_l8 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, rsp8, H.W64(0, 8), True{}, False{}, {==})
      +hret_ld: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, rsp8) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>} =
        (%Equal.sym(Bool, XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), rsp8, H.W64(0, 8), True{}, False{}, False{}), True{}, hcan_l8) :
          {XM.Mem.load_u64.if(_, xb2, rsp8) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>};
         Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z}, St.Bytes.load64(xb2, rsp8), H.W64(0, 4195316), St.load64.store64.eq(xb_h1, rsp8, H.W64(0, 4195316))))
      +fl_p = XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))
      +q_wa0: XE.State = XE.State{
        XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
          H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
          St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195352), fl_p),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2}
      +hst_c1: XSt.Steps(1n,
        XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}, q_wa0) =
        (%ers_p2 :
          XSt.Steps(1n, XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2},
            XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(_, H.W64(0, 4195316)), 4, rsp8), H.W64(0, 4195352)), XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2}); hst_c)
      +hst_wa = XS0.write_all.zero(vk, bss, lo, hi, m0, H.W64(0, 5), H.W64(0, 4195369), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
        H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), fl_p, xb2, nxt, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2, H.W64(0, 4195316),
        hret_ld, cs2, hc_wa)
      +q_ret: XE.State = XE.State{
        Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
          H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), XW.Flags.logic(64n, XW.U64.zero())),
        XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}
      +hst_to_ret = XSt.steps.trans(k_pre, 4n, Mc.StateOf(e, rs, xb, bits),
        XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}, q_ret,
        hst_pre, XSt.steps.trans(1n, 3n,
          XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}, q_wa0, q_ret, hst_c1, hst_wa))
      +hk_le2: {Nat.is_le(Nat.add(Nat.add(k_pre, 4n), 6n), 64n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k_pre, 4n), 6n), Nat.add(k_pre, 10n), K.add.assoc(k_pre, 4n, 6n)) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le)
      +hk_pos2: {Nat.is_le(1n, Nat.add(k_pre, 4n)) == True{} : Bool} =
        K.le.trans(1n, k_pre, Nat.add(k_pre, 4n), hk_pos, K.le.add(k_pre, 4n))
      emit.finish(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls2, xb2, sin2, mode2, H.W64(0, 5), H.W64(512, out_ptr), XW.Flags.logic(64n, XW.U64.zero()),
        Nat.add(k_pre, 4n), hk_le2, hk_pos2, hst_to_ret, hcalls2,
        ebss, elo, ehi, em0, epages, hsr2, hfw2, cs2, hb3, hc_ex, cont_done)

def emit_len0.call2(+gr2: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +rs_p2: XE.Regs, +sin2: Bs(), +mode2: XE.Mode,
  +k_pre: Nat, +hk_le: {Nat.is_le(Nat.add(k_pre, 10n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_pre) == True{} : Bool},
  +egr2: {XE.Calls.grant(calls1, 1n) == gr2 : Bool},
  +hst_pre: XSt.Steps(k_pre, Mc.StateOf(e, rs, xb, bits),
    XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}),
  +ers_p2: {rs_p2 == Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
    H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311),
    XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))) : XE.Regs},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_pay: Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  +cont_done: EmitContDone<is3, acc, rs_q, sin2, mode2, Nil{}>) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0>:
  +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
  +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
  +hcan_s8 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, rsp8, H.W64(0, 8), False{}, True{}, {==})
  +step_c = Stb.call_rel_wa.step(gr2, vk, bss, lo, hi, m0, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, sin2, Nil{}, mode2,
    36, 0, 0, 0, H.W64(0, 36), rsp8, H.W64(0, 4195316), egr2, {==},
    (%Equal.sym(XE.Regs, rs_p2, Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))), ers_p2) :
      {Word.add(64n, XE.Regs.rip(_), H.W64(0, 5)) == H.W64(0, 4195316) : Word(64n)}; {==}),
    {==},
    (%Equal.sym(XE.Regs, rs_p2, Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))), ers_p2) :
      {Word.sub(64n, XE.Regs.get(_, 4), H.W64(0, 8)) == rsp8 : Word(64n)}; {==}),
    hcan_s8, hcs1,
    (%Equal.sym(XE.Regs, rs_p2, Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))), ers_p2) :
      Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, XE.Regs.rip(_)); hc_pay))
  emit_len0.call2.go(gr2, is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr,
    bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, rs_p2, sin2, mode2, k_pre, hk_le, hk_pos, egr2, step_c,
    hst_pre, ers_p2, hcalls1, ebss, elo, ehi, em0, epages, hsr1, hfw1, hcs1, hb3, hc_wa, hc_ex, cont_done)

# ---------------------------------------------------------------------------
# 1b. emit.status_split, emit_len0, emit_len_pos, write_hdr_and_pay
# ---------------------------------------------------------------------------

def u32_ne0_to_nat_pos.go(+u: U32, k: Nat, +ek: {U32.to_nat(u) == k : Nat},
  +hne: {U32.is_eq(u, 0) == False{} : Bool}) -> {Nat.is_lt(0n, k) == True{} : Bool}:
  match k ek:
    case 0n ek0:
      +eb: {H.bits(u) == Word.zero(32n) : Word(32n)} =
        Equal.trans(Word(32n), H.bits(u), N.from(32n, N.to(32n, H.bits(u))), Word.zero(32n),
          Equal.sym(Word(32n), N.from(32n, N.to(32n, H.bits(u))), H.bits(u), Q.inc.to(32n, H.bits(u))),
          Equal.cong(Nat, Word(32n), z => N.from(32n, z), N.to(32n, H.bits(u)), 0n,
            Equal.trans(Nat, N.to(32n, H.bits(u)), U32.to_nat(u), 0n, Hs.to.bits(u), ek0)))
      +eu0: {u == 0 : U32} =
        Equal.trans(U32, u, U32{H.bits(u)}, 0, Equal.sym(U32, U32{H.bits(u)}, u, H.bits.eta(u)),
          Equal.cong(Word(32n), U32, z => U32{z}, H.bits(u), Word.zero(32n), eb))
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, (%eu0 : {U32.is_eq(_, 0) == False{} : Bool}; hne)))
    case 1n+_ _: {==}

def u32_ne0_to_nat_pos(+u: U32, +hne: {U32.is_eq(u, 0) == False{} : Bool}) ->
  {Nat.is_lt(0n, U32.to_nat(u)) == True{} : Bool}:
  u32_ne0_to_nat_pos.go(u, U32.to_nat(u), {==}, hne)

def nat_le_0_of_pos(k: Nat, +hk: {Nat.is_lt(0n, k) == True{} : Bool}) -> {Nat.is_le(k, 0n) == False{} : Bool}:
  match k hk:
    case 0n h0: K.ff({True{} == False{} : Bool}, h0)
    case 1n+_ _: {==}

def u64_from_to_u32(+u: U32) -> {XW.U64.from_nat(U32.to_nat(u)) == H.W64(0, u) : Word(64n)}:
  +eu = Sb.w64_to_nat.zero_hi(u)
  %eu : {N.from(64n, _) == H.W64(0, u) : Word(64n)}
  Q.inc.to(64n, H.W64(0, u))

def u32_eq_to_eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, X.eq.word(32n, x, y, X.is_eq.cmp(Word.cmp(32n, x, y), h)))

def read_list.store64_rsp24(+k: Nat, +xb: XM.Bytes, +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool}) ->
  {XM.Bytes.read_list(k, St.Bytes.store64(xb, StackHdr.rsp24(), H.W64(0, 4195295)), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  read_list.store64_stack.go(k, xb, StackHdr.rsp24(), H.W64(0, 4195295), lo, hfit,
    Sd.Byte.from_u32(223), Sd.Byte.from_u32(3), Sd.Byte.from_u32(64), Sd.Byte.from_u32(0),
    Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def read_list.store64_rsp8(+k: Nat, +xb: XM.Bytes, +lo: U32,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(lo), Nat.sub(k, 1n))) == True{} : Bool}) ->
  {XM.Bytes.read_list(k, St.Bytes.store64(xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, 4195316)), H.W64(512, lo)) == XM.Bytes.read_list(k, xb, H.W64(512, lo)) : Bs()}:
  read_list.store64_stack.go(k, xb, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, 4195316), lo, hfit,
    Sd.Byte.from_u32(244), Sd.Byte.from_u32(3), Sd.Byte.from_u32(64), Sd.Byte.from_u32(0),
    Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), Sd.Byte.from_u32(0),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def of_bytes4_list(bs: Bs()) -> Word(32n):
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}: XW.U64.of_bytes4(b0, b1, b2, b3)
    case _: Word.zero(32n)

def load_u32_512_0.h1(can: Bool, +xb: XM.Bytes, +st: Word(8n), +w: Word(32n)) ->
  {XM.Mem.load_u32.if(can, St.Bytes.store64(Stb.Write5.xb(xb, st, w), StackHdr.rsp24(), H.W64(0, 4195295)), St.Heap.va()) ==
   XM.Mem.load_u32.if(can, xb, St.Heap.va()) : Maybe<&2, Word(32n)>}:
  match can:
    case False{}: {==}
    case True{}:
      +xb_w = Stb.Write5.xb(xb, st, w)
      +xb_h1 = St.Bytes.store64(xb_w, StackHdr.rsp24(), H.W64(0, 4195295))
      +er: {XM.Bytes.read_list(4n, xb_h1, St.Heap.va()) == XM.Bytes.read_list(4n, xb, St.Heap.va()) : Bs()} =
        Equal.trans(Bs(), XM.Bytes.read_list(4n, xb_h1, St.Heap.va()), XM.Bytes.read_list(4n, xb_w, St.Heap.va()), XM.Bytes.read_list(4n, xb, St.Heap.va()),
          read_list.store64_rsp24(4n, xb_w, 0, {==}),
          read_list.write5(4n, xb, st, w, 0, {==}))
      Equal.cong(Bs(), Maybe<&2, Word(32n)>, z => Some{of_bytes4_list(z)},
        XM.Bytes.read_list(4n, xb_h1, St.Heap.va()), XM.Bytes.read_list(4n, xb, St.Heap.va()), er)

def load_u32_512_4.h1(can: Bool, +xb: XM.Bytes, +st: Word(8n), +w: Word(32n)) ->
  {XM.Mem.load_u32.if(can, St.Bytes.store64(Stb.Write5.xb(xb, st, w), StackHdr.rsp24(), H.W64(0, 4195295)), H.W64(512, 4)) ==
   XM.Mem.load_u32.if(can, xb, H.W64(512, 4)) : Maybe<&2, Word(32n)>}:
  match can:
    case False{}: {==}
    case True{}:
      +xb_w = Stb.Write5.xb(xb, st, w)
      +xb_h1 = St.Bytes.store64(xb_w, StackHdr.rsp24(), H.W64(0, 4195295))
      +er: {XM.Bytes.read_list(4n, xb_h1, H.W64(512, 4)) == XM.Bytes.read_list(4n, xb, H.W64(512, 4)) : Bs()} =
        Equal.trans(Bs(), XM.Bytes.read_list(4n, xb_h1, H.W64(512, 4)), XM.Bytes.read_list(4n, xb_w, H.W64(512, 4)), XM.Bytes.read_list(4n, xb, H.W64(512, 4)),
          read_list.store64_rsp24(4n, xb_w, 4, {==}),
          read_list.write5(4n, xb, st, w, 4, {==}))
      Equal.cong(Bs(), Maybe<&2, Word(32n)>, z => Some{of_bytes4_list(z)},
        XM.Bytes.read_list(4n, xb_h1, H.W64(512, 4)), XM.Bytes.read_list(4n, xb, H.W64(512, 4)), er)

# Shared 4-way split on Sys.write.session.status (halt / yield / next_oom / loop)
type EmitStatusStep<+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +q_sys: XE.State, +s_rs: XE.Regs, +mem_sys: XM.Mem, +pages: Word(64n), +grows: List<&2, Bool>, +calls_sys: List<&2, Nat>> is Data:
  EmitStatusStep.done{
    res: EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>}
  EmitStatusStep.next{
    sin2: Bs(), mode2: XE.Mode,
    hstep: XSt.Steps(1n, q_sys, XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, sin2, Nil{}, mode2}),
    cont: EmitContDone<is3, acc, rs_q, sin2, mode2, PayBytes(xb, out_ptr, out_len)>}

def emit.status_split.next(fits_b: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +ni: Bs(), +rs_q2: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +k_sys: Nat, +q_sys: XE.State, +s_rs: XE.Regs, +mem_sys: XM.Mem, +pages: Word(64n), +grows: List<&2, Bool>, +calls_sys: List<&2, Nat>,
  +eis3: {is3 == True{} : Bool},
  +efits: {XE.Frame.fits(ni) == fits_b : Bool},
  +hk_le: {Nat.is_le(1n+k_sys, 64n) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys, Mc.StateOf(e, rs, xb, bits), q_sys),
  +esys: {XE.Exec.step(q_sys) == XE.Sys.write.session.next(XE.Frame.fits(ni), ni, PayBytes(xb, out_ptr, out_len), Nil{},
    s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q2, None{}) : XE.Step}) ->
  EmitStatusStep<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, Con{ni, rs_q2}, out_ptr, out_len,
    q_sys, s_rs, mem_sys, pages, grows, calls_sys>:
  match fits_b efits:
    case False{} ef_f:
      +hex: {XE.Exec.step(q_sys) == XE.Step.exit{XW.U64.one(), Nil{}, XE.Mode.session{acc, rs_q2, None{}}} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(q_sys),
          XE.Sys.write.session.next(XE.Frame.fits(ni), ni, PayBytes(xb, out_ptr, out_len), Nil{}, s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q2, None{}),
          XE.Step.exit{XW.U64.one(), Nil{}, XE.Mode.session{acc, rs_q2, None{}}}, esys,
          (%Equal.sym(Bool, XE.Frame.fits(ni), False{}, ef_f) :
            {XE.Sys.write.session.next(_, ni, PayBytes(xb, out_ptr, out_len), Nil{}, s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q2, None{}) == XE.Step.exit{XW.U64.one(), Nil{}, XE.Mode.session{acc, rs_q2, None{}}} : XE.Step}; {==}))
      EmitStatusStep.done{EmitRes.next_oom{k_sys, q_sys, ni, rs_q2, eis3, {==}, ef_f, hk_le, hst_pre, hex}}
    case True{} ef_t:
      +sin2 = XE.Frame.encode(ni)
      +mode2: XE.Mode = XE.Mode.session{XE.List.snoc(~Bs(), acc, PayBytes(xb, out_ptr, out_len)), rs_q2, None{}}
      +hstep: XSt.Steps(1n, q_sys, XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, sin2, Nil{}, mode2}) =
        XSt.steps.one(q_sys, XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, sin2, Nil{}, mode2},
          Equal.trans(XE.Step, XE.Exec.step(q_sys),
            XE.Sys.write.session.next(XE.Frame.fits(ni), ni, PayBytes(xb, out_ptr, out_len), Nil{}, s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q2, None{}),
            XE.Step.next{XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, sin2, Nil{}, mode2}}, esys,
            (%Equal.sym(Bool, XE.Frame.fits(ni), True{}, ef_t) :
              {XE.Sys.write.session.next(_, ni, PayBytes(xb, out_ptr, out_len), Nil{}, s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q2, None{}) == XE.Step.next{XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, sin2, Nil{}, mode2}} : XE.Step}; {==})))
      EmitStatusStep.next{sin2, mode2, hstep, EmitContDone.loop{ni, rs_q2, eis3, {==}, ef_t, {==}, {==}}}

def emit.status_split(is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +k_sys: Nat, +q_sys: XE.State, +s_rs: XE.Regs, +mem_sys: XM.Mem, +pages: Word(64n), +grows: List<&2, Bool>, +calls_sys: List<&2, Nat>,
  +hk_le: {Nat.is_le(1n+k_sys, 64n) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys, Mc.StateOf(e, rs, xb, bits), q_sys),
  +esys: {XE.Exec.step(q_sys) == XE.Sys.write.session.status(
    U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))), 0),
    U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))), 3),
    PayBytes(xb, out_ptr, out_len), Nil{}, s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, acc, rs_q, None{}) : XE.Step}) ->
  EmitStatusStep<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len,
    q_sys, s_rs, mem_sys, pages, grows, calls_sys>:
  match is3 rs_q esys:
    case False{} +rs_q0 es0:
      +mode2: XE.Mode = XE.Mode.session{acc, rs_q0, Some{PayBytes(xb, out_ptr, out_len)}}
      +hstep = XSt.steps.one(q_sys, XE.State{s_rs, mem_sys, 1n, pages, grows, calls_sys, bits, Nil{}, Nil{}, mode2}, es0)
      EmitStatusStep.next{Nil{}, mode2, hstep, EmitContDone.halt{{==}, {==}}}
    case True{} Nil{} es1:
      EmitStatusStep.done{EmitRes.yield{k_sys, q_sys, {==}, {==}, hk_le, hst_pre, es1}}
    case True{} Con{+ni, +rs_q2} es2:
      emit.status_split.next(XE.Frame.fits(ni), True{}, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, ni, rs_q2, out_ptr, out_len,
        k_sys, q_sys, s_rs, mem_sys, pages, grows, calls_sys, {==}, {==}, hk_le, hst_pre, es2)

# Unpack header bytes + prove syscall #1 step reduces to Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), ...)
def emit.hdr_sys_eq.go(+is3: Bool, +vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32,
  +rs: XE.Regs, +xb: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>, +bits: List<&2, Bool>,
  +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_len: U32,
  +q_sys1: XE.State, +s_rs1: XE.Regs, +mem_h1: XM.Mem,
  +emem: {mem_h1 == XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)), nxt} : XM.Mem},
  +es_rs: {s_rs1 == XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))) : XE.Regs},
  +hcan_r5: {XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), Stb.StackHdr.va(), H.W64(0, 5), True{}, False{}, False{}) == True{} : Bool},
  +esys_raw: {XE.Exec.step(q_sys1) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), Word.to_nat(64n, H.W64(0, 5))),
    XE.State{XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
      Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
      mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}},
    XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
      Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
    mem_h1) : XE.Step},
  +u: Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(H.bits(out_len)) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == H.bits(out_len) : Word(32n)})>>>>) ->
  {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(out_len), Nil{},
    s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{},
    Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step}:
  match u:
    case (+b0, (+b1, (+b2, (+b3, (+et, +ew))))):
      +stb = Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))
      +xb_h1 = St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295))
      +er5: {XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), 5n) == Some{[stb, b0, b1, b2, b3]} : Maybe<&2, Bs()>} =
        (%Equal.sym(XM.Mem, mem_h1, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb_h1, nxt}, emem) :
          {XM.Mem.read_bytes(_, Stb.StackHdr.va(), 5n) == Some{[stb, b0, b1, b2, b3]} : Maybe<&2, Bs()>};
         %Equal.sym(Bool, XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), Stb.StackHdr.va(), H.W64(0, 5), True{}, False{}, False{}), True{}, hcan_r5) :
          {XM.Mem.read_bytes.if(_, 5n, xb_h1, Stb.StackHdr.va()) == Some{[stb, b0, b1, b2, b3]} : Maybe<&2, Bs()>};
         Equal.cong(Bs(), Maybe<&2, Bs()>, z => Some{z},
           XM.Bytes.read_list(5n, xb_h1, Stb.StackHdr.va()), [stb, b0, b1, b2, b3],
           Equal.trans(Bs(), XM.Bytes.read_list(5n, xb_h1, Stb.StackHdr.va()), Con{stb, XW.U64.to_bytes4(H.bits(out_len))}, [stb, b0, b1, b2, b3],
             read5_hdr(xb, stb, H.bits(out_len)),
             Equal.cong(Bs(), Bs(), z => Con{stb, z}, XW.U64.to_bytes4(H.bits(out_len)), [b0, b1, b2, b3], et))))
      +eneed: {Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)) == U32.to_nat(out_len) : Nat} =
        Equal.trans(Nat, Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)), Word.to_nat(32n, H.bits(out_len)), U32.to_nat(out_len),
          Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, z), XW.U64.of_bytes4(b0, b1, b2, b3), H.bits(out_len), ew), Hs.to.bits(out_len))
      Equal.trans(XE.Step, XE.Exec.step(q_sys1),
        XE.Sys.write.done(XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), 5n),
          XE.State{XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
            Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
            St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
            mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}},
          XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
            Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
            St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
          mem_h1),
        XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
          s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}),
        esys_raw,
        (%Equal.sym(Maybe<&2, Bs()>, XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), 5n), Some{[stb, b0, b1, b2, b3]}, er5) :
          {XE.Sys.write.done(_,
            XE.State{XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
              Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
              St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
              mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}},
            XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
              Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
              St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
            mem_h1) ==
           XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step};
         %Equal.sym(Nat, Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)), U32.to_nat(out_len), eneed) :
          {XE.Sys.write.session.ready(Nat.is_le(_, 0n), stb, _, Nil{},
             XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
               Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
               St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))),
             mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, [stb, b0, b1, b2, b3]) ==
           XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step};
         %es_rs :
          {XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             _, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, [stb, b0, b1, b2, b3]) ==
           XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step};
         %et :
          {XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, _}) ==
           XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), stb, U32.to_nat(out_len), Nil{},
             s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step};
         {==}))

# Branch out_len == 0: header write completes the frame immediately, then call #2 runs write_all.zero + emit.finish
def emit_len0.cont(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +q_sys1: XE.State, +s_rs1: XE.Regs, +mem_h1: XM.Mem, +k_sys1: Nat,
  +emem: {mem_h1 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt} : XM.Mem},
  +es_rs: {s_rs1 == XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))) : XE.Regs},
  +hk_le: {Nat.is_le(Nat.add(k_sys1, 23n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys1) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys1, Mc.StateOf(e, rs, xb, bits), q_sys1),
  +hret1: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, StackHdr.rsp24()) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>},
  +hld0_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(0)} : Maybe<&2, Word(32n)>},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  st_step: EmitStatusStep<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0,
    q_sys1, s_rs1, mem_h1, pages, grows, calls1>) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0>:
  match st_step:
    case EmitStatusStep.done{res}: res
    case EmitStatusStep.next{+sin2, +mode2, +hstep1, +cont}:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem_c: XM.Mem = XM.Mem{vs, xb_h1, nxt}
      +rs_aft_sys = XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
        Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5)))
      +q_aft_sys: XE.State = XE.State{rs_aft_sys, mem_c, 1n, pages, grows, calls1, bits, sin2, Nil{}, mode2}
      +hstep1_c: XSt.Steps(1n, q_sys1, q_aft_sys) =
        (%es_rs : XSt.Steps(1n, q_sys1, XE.State{_, mem_c, 1n, pages, grows, calls1, bits, sin2, Nil{}, mode2});
         %emem : XSt.Steps(1n, q_sys1, XE.State{s_rs1, _, 1n, pages, grows, calls1, bits, sin2, Nil{}, mode2}); hstep1)
      +hst_wa1 = XS0.write_all.after_syscall(vk, bss, lo, hi, m0, 5, H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
        Stb.StackHdr.va(), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), XW.Flags.logic(64n, H.W64(0, 5)),
        xb_h1, nxt, 1n, pages, grows, calls1, bits, sin2, Nil{}, mode2, H.W64(0, 4195295), {==}, hret1, hcs1, hc_wa)
      +fl_sub5 = XW.Flags.sub(64n, H.W64(0, 5), H.W64(0, 5), XW.U64.zero())
      +rs_ret1 = Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), Stb.StackHdr.va(), Stb.StackHdr.va(),
        Word.add(64n, Stb.StackHdr.va(), H.W64(0, 5)), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        H.W64(0, 4195295), fl_sub5)
      +q_ret1: XE.State = XE.State{rs_ret1, mem_c, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}
      +pp = Sb.session.after_run.prep_pay(vk, bss, lo, hi, m0, H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)),
        Word.add(64n, Stb.StackHdr.va(), H.W64(0, 5)), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        fl_sub5, xb_h1, nxt, pages, grows, calls1, bits, sin2, Nil{}, mode2, out_ptr, 0, hld0_h1, hld4_h1, hcs1, hb3)
      +rs_p2 = Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
        H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr)))
      +q_p2: XE.State = XE.State{rs_p2, mem_c, 0n, pages, grows, calls1, bits, sin2, Nil{}, mode2}
      +hst_pp = K.p2.fst(XSt.Steps(4n, q_ret1, q_p2), Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311)), pp)
      +hc_pay = K.p2.snd(XSt.Steps(4n, q_ret1, q_p2), Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311)), pp)
      +hst_pre2 = XSt.steps.trans(k_sys1, 13n, Mc.StateOf(e, rs, xb, bits), q_sys1, q_p2, hst_pre,
        XSt.steps.trans(1n, 12n, q_sys1, q_aft_sys, q_p2, hstep1_c, XSt.steps.trans(8n, 4n, q_aft_sys, q_ret1, q_p2, hst_wa1, hst_pp)))
      +e_old: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +e_new: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, sin2, Nil{}, mode2}
      +hfw1_n = Wd.fn_world.with_env(e_old, e_new, xb_h1, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==}, hfw1)
      +hk_le2: {Nat.is_le(Nat.add(Nat.add(k_sys1, 13n), 10n), 64n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k_sys1, 13n), 10n), Nat.add(k_sys1, 23n), K.add.assoc(k_sys1, 13n, 10n)) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le)
      +hk_pos2: {Nat.is_le(1n, Nat.add(k_sys1, 13n)) == True{} : Bool} =
        K.le.trans(1n, k_sys1, Nat.add(k_sys1, 13n), hk_pos, K.le.add(k_sys1, 13n))
      emit_len0.call2(XE.Calls.grant(calls1, 1n), is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, rs_p2, sin2, mode2, Nat.add(k_sys1, 13n), hk_le2, hk_pos2, {==},
        hst_pre2, {==}, hcalls1, ebss, elo, ehi, em0, epages, hsr1, hfw1_n, hcs1, hb3, hc_pay, hc_wa, hc_ex, cont)

def emit_len0(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +q_sys1: XE.State, +s_rs1: XE.Regs, +mem_h1: XM.Mem, +k_sys1: Nat,
  +emem: {mem_h1 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt} : XM.Mem},
  +es_rs: {s_rs1 == XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))) : XE.Regs},
  +hk_le: {Nat.is_le(Nat.add(k_sys1, 23n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys1) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys1, Mc.StateOf(e, rs, xb, bits), q_sys1),
  +esys_r: {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(True{}, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), 0n, Nil{},
    s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{},
    Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(0))}) : XE.Step},
  +hret1: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, StackHdr.rsp24()) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>},
  +hld0_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(0)} : Maybe<&2, Word(32n)>},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0>:
  +hk1: {Nat.is_le(1n+k_sys1, 64n) == True{} : Bool} =
    K.le.trans(1n+k_sys1, Nat.add(k_sys1, 23n), 64n,
      (%Equal.sym(Nat, 1n+k_sys1, Nat.add(k_sys1, 1n), K.add.comm(1n, k_sys1)) : {Nat.is_le(_, Nat.add(k_sys1, 23n)) == True{} : Bool}; K.le.mono(k_sys1, 1n, 23n, {==})), hk_le)
  +st_step = emit.status_split(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, 0,
    k_sys1, q_sys1, s_rs1, mem_h1, pages, grows, calls1, hk1, hst_pre, esys_r)
  emit_len0.cont(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr,
    bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, q_sys1, s_rs1, mem_h1, k_sys1, emem, es_rs, hk_le, hk_pos, hst_pre,
    hret1, hld0_h1, hld4_h1, hcalls1, ebss, elo, ehi, em0, epages, hsr1, hfw1, hcs1, hb3, hc_wa, hc_ex, st_step)

# Branch out_len > 0: syscall #2 delivers payload, completes frame, returns from __write_all, calls emit.finish
def emit_len_pos.cont(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls2: List<&2, Nat>,
  +xb2: XM.Bytes, +q_sys2: XE.State, +s_rs2: XE.Regs, +mem_h2: XM.Mem, +k_sys2: Nat,
  +hne0: {U32.is_eq(out_len, 0) == False{} : Bool},
  +emem: {mem_h2 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb2, nxt} : XM.Mem},
  +es_rs: {s_rs2 == XS0.WriteAll.rs(H.W64(0, out_len), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
    Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
    XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))) : XE.Regs},
  +hk_le: {Nat.is_le(Nat.add(k_sys2, 15n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys2) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys2, Mc.StateOf(e, rs, xb, bits), q_sys2),
  +hret2: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb2, nxt}, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>},
  +hcalls2: Sm.CallsImp(e0_cs, calls2),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr2: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb2, s, nf, XW.U64.from_nat(2n), tab),
  +hfw2: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb2, ss, n, w, a_idx, r_idx, ns),
  +hcs2: St.CodeSame(xb2, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326)),
  st_step: EmitStatusStep<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len,
    q_sys2, s_rs2, mem_h2, pages, grows, calls2>) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match st_step:
    case EmitStatusStep.done{res}: res
    case EmitStatusStep.next{+sin2, +mode2, +hstep2, +cont}:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +mem_c: XM.Mem = XM.Mem{vs, xb2, nxt}
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +rs_aft_sys = XS0.WriteAll.rs(H.W64(0, out_len), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
        rsp8, Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
        XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len)))
      +q_aft_sys: XE.State = XE.State{rs_aft_sys, mem_c, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2}
      +hstep2_c: XSt.Steps(1n, q_sys2, q_aft_sys) =
        (%es_rs : XSt.Steps(1n, q_sys2, XE.State{_, mem_c, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2});
         %emem : XSt.Steps(1n, q_sys2, XE.State{s_rs2, _, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2}); hstep2)
      +hst_wa2 = XS0.write_all.after_syscall(vk, bss, lo, hi, m0, out_len, H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
        H.W64(512, out_ptr), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), XW.Flags.logic(64n, H.W64(0, out_len)),
        xb2, nxt, 1n, pages, grows, calls2, bits, sin2, Nil{}, mode2, H.W64(0, 4195316), hne0, hret2, hcs2, hc_wa)
      +fl_ret = XW.Flags.sub(64n, H.W64(0, out_len), H.W64(0, out_len), XW.U64.zero())
      +r6_ret = Word.add(64n, H.W64(512, out_ptr), H.W64(0, out_len))
      +q_ret: XE.State = XE.State{
        Sb.MkRs(H.W64(0, out_len), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
          r6_ret, H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195316), fl_ret),
        mem_c, 0n, pages, grows, calls2, bits, sin2, Nil{}, mode2}
      +hst_to_ret = XSt.steps.trans(k_sys2, 9n, Mc.StateOf(e, rs, xb, bits), q_sys2, q_ret, hst_pre,
        XSt.steps.trans(1n, 8n, q_sys2, q_aft_sys, q_ret, hstep2_c, hst_wa2))
      +e_old: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +e_new: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, sin2, Nil{}, mode2}
      +hfw2_n = Wd.fn_world.with_env(e_old, e_new, xb2, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==}, hfw2)
      +hk_le2: {Nat.is_le(Nat.add(Nat.add(k_sys2, 9n), 6n), 64n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k_sys2, 9n), 6n), Nat.add(k_sys2, 15n), K.add.assoc(k_sys2, 9n, 6n)) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le)
      +hk_pos2: {Nat.is_le(1n, Nat.add(k_sys2, 9n)) == True{} : Bool} =
        K.le.trans(1n, k_sys2, Nat.add(k_sys2, 9n), hk_pos, K.le.add(k_sys2, 9n))
      emit.finish(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls2, xb2, sin2, mode2, H.W64(0, out_len), r6_ret, fl_ret,
        Nat.add(k_sys2, 9n), hk_le2, hk_pos2, hst_to_ret, hcalls2, ebss, elo, ehi, em0, epages, hsr2, hfw2_n, hcs2, hb3, hc_ex, cont)

def emit_len_pos.pay_sys.go(+is3: Bool, +vk: XS0.VmaKind, +bss: U32, +lo: U32, +hi: U32,
  +rs: XE.Regs, +xb: XM.Bytes, +xb2: XM.Bytes, +nxt: Word(64n), +pages: Word(64n), +grows: List<&2, Bool>, +calls2: List<&2, Nat>, +bits: List<&2, Bool>,
  +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32,
  +q_sys2: XE.State, +s_rs2: XE.Regs, +mem_h2: XM.Mem,
  +emem: {mem_h2 == XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt} : XM.Mem},
  +es_rs: {s_rs2 == XS0.WriteAll.rs(H.W64(0, out_len), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
    Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
    XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))) : XE.Regs},
  +hcan_t: {XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool},
  +eread_eq: {XM.Bytes.read_list(U32.to_nat(out_len), xb2, H.W64(512, out_ptr)) == PayBytes(xb, out_ptr, out_len) : Bs()},
  +esys2_raw: {XE.Exec.step(q_sys2) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
    XE.State{XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
      Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
      XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))),
      mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}},
    XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
      Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
      XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))),
    mem_h2) : XE.Step},
  +u: Sigma<&2, &2, Word(8n), c0 => Sigma<&2, &2, Word(8n), c1 => Sigma<&2, &2, Word(8n), c2 => Sigma<&2, &2, Word(8n), c3 =>
    K.P2({XW.U64.to_bytes4(H.bits(out_len)) == [c0, c1, c2, c3] : Bs()}, {XW.U64.of_bytes4(c0, c1, c2, c3) == H.bits(out_len) : Word(32n)})>>>>) ->
  {XE.Exec.step(q_sys2) == XE.Sys.write.session.status(
    U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))), 0),
    U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))), 3),
    PayBytes(xb, out_ptr, out_len), Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step}:
  match u:
    case (+b0, (+b1, (+b2, (+b3, (+et, +ew))))):
      +stb = Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))
      +pay = PayBytes(xb, out_ptr, out_len)
      +kn = U32.to_nat(out_len)
      +er_b: {XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))) == Some{pay} : Maybe<&2, Bs()>} =
        (%Equal.sym(XM.Mem, mem_h2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, emem) :
          {XM.Mem.read_bytes(_, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))) == Some{pay} : Maybe<&2, Bs()>};
         %Equal.sym(Nat, Word.to_nat(64n, H.W64(0, out_len)), kn, Sb.w64_to_nat.zero_hi(out_len)) :
          {XM.Mem.read_bytes(XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, H.W64(512, out_ptr), _) == Some{pay} : Maybe<&2, Bs()>};
         %Equal.sym(Word(64n), XW.U64.from_nat(kn), H.W64(0, out_len), u64_from_to_u32(out_len)) :
          {XM.Mem.read_bytes.if(XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), _, True{}, False{}, False{}), kn, xb2, H.W64(512, out_ptr)) == Some{pay} : Maybe<&2, Bs()>};
         %Equal.sym(Bool, XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}), True{}, hcan_t) :
          {XM.Mem.read_bytes.if(_, kn, xb2, H.W64(512, out_ptr)) == Some{pay} : Maybe<&2, Bs()>};
         Equal.cong(Bs(), Maybe<&2, Bs()>, z => Some{z}, XM.Bytes.read_list(kn, xb2, H.W64(512, out_ptr)), pay, eread_eq))
      +elen: {List.length(&2, Word(8n), pay) == kn : Nat} = read_list.len(kn, xb, H.W64(512, out_ptr))
      +er0_eq: {XW.U64.from_nat(List.length(&2, Word(8n), pay)) == H.W64(0, out_len) : Word(64n)} =
        Equal.trans(Word(64n), XW.U64.from_nat(List.length(&2, Word(8n), pay)), XW.U64.from_nat(kn), H.W64(0, out_len),
          Equal.cong(Nat, Word(64n), z => XW.U64.from_nat(z), List.length(&2, Word(8n), pay), kn, elen), u64_from_to_u32(out_len))
      +eneed: {Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)) == kn : Nat} =
        Equal.trans(Nat, Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)), Word.to_nat(32n, H.bits(out_len)), kn,
          Equal.cong(Word(32n), Nat, z => Word.to_nat(32n, z), XW.U64.of_bytes4(b0, b1, b2, b3), H.bits(out_len), ew), Hs.to.bits(out_len))
      +etake: {List.take(&2, Word(8n), pay, kn) == pay : Bs()} =
        (%elen : {List.take(&2, Word(8n), pay, _) == pay : Bs()}; Sb.list.take_self(~Word(8n), pay))
      +edrop: {List.drop(&2, Word(8n), pay, kn) == Nil{} : Bs()} =
        (%elen : {List.drop(&2, Word(8n), pay, _) == Nil{} : Bs()}; Sb.list.drop_self(~Word(8n), pay))
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +rs_in = XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
        rsp8, Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
        XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len)))
      Equal.trans(XE.Step, XE.Exec.step(q_sys2),
        XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
          XE.State{rs_in, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}, rs_in, mem_h2),
        XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3),
          pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}),
        esys2_raw,
        (%Equal.sym(Maybe<&2, Bs()>, XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))), Some{pay}, er_b) :
          {XE.Sys.write.done(_, XE.State{rs_in, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{stb, XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}, rs_in, mem_h2) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Word(64n), XW.U64.from_nat(List.length(&2, Word(8n), pay)), H.W64(0, out_len), er0_eq) :
          {XE.Sys.write.session.check(XE.Sys.clobber(rs_in, _), mem_h2, 1n, pages, grows, calls2, bits, Nil{},
             Con{stb, List.append(&2, Word(8n), XW.U64.to_bytes4(H.bits(out_len)), pay)}, acc, rs_q, None{}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %es_rs :
          {XE.Sys.write.session.check(_, mem_h2, 1n, pages, grows, calls2, bits, Nil{},
             Con{stb, List.append(&2, Word(8n), XW.U64.to_bytes4(H.bits(out_len)), pay)}, acc, rs_q, None{}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Bs(), XW.U64.to_bytes4(H.bits(out_len)), [b0, b1, b2, b3], et) :
          {XE.Sys.write.session.check(s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{},
             Con{stb, List.append(&2, Word(8n), _, pay)}, acc, rs_q, None{}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Nat, Word.to_nat(32n, XW.U64.of_bytes4(b0, b1, b2, b3)), kn, eneed) :
          {XE.Sys.write.session.ready(Nat.is_le(_, List.length(&2, Word(8n), pay)), stb, _, pay, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}, Con{stb, Con{b0, Con{b1, Con{b2, Con{b3, pay}}}}}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Nat, List.length(&2, Word(8n), pay), kn, elen) :
          {XE.Sys.write.session.ready(Nat.is_le(kn, _), stb, kn, pay, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}, Con{stb, Con{b0, Con{b1, Con{b2, Con{b3, pay}}}}}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Bool, Nat.is_le(kn, kn), True{}, K.le.refl(kn)) :
          {XE.Sys.write.session.ready(_, stb, kn, pay, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}, Con{stb, Con{b0, Con{b1, Con{b2, Con{b3, pay}}}}}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Bs(), List.take(&2, Word(8n), pay, kn), pay, etake) :
          {XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), _, List.drop(&2, Word(8n), pay, kn), s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         %Equal.sym(Bs(), List.drop(&2, Word(8n), pay, kn), Nil{}, edrop) :
          {XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, _, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) ==
           XE.Sys.write.session.status(U32.is_eq(Sd.Byte.to_u32(stb), 0), U32.is_eq(Sd.Byte.to_u32(stb), 3), pay, Nil{}, s_rs2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, acc, rs_q, None{}) : XE.Step};
         {==}))

def emit_len_pos.can_split(can_b: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls2: List<&2, Nat>,
  +xb2: XM.Bytes, +q_sys2: XE.State, +mem_h2: XM.Mem, +k_sys2: Nat,
  +hne0: {U32.is_eq(out_len, 0) == False{} : Bool},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +ecan_e: {PayCan(e, out_ptr, out_len) == can_b : Bool},
  +evmas_eq: {Mc.Env.vmas(e) == XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi) : List<&2, XM.Vma>},
  +exb2: {xb2 == St.Bytes.store64(St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)), Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, 4195316)) : XM.Bytes},
  +emem: {mem_h2 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb2, nxt} : XM.Mem},
  +hk_le: {Nat.is_le(Nat.add(k_sys2, 15n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys2) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys2, Mc.StateOf(e, rs, xb, bits), q_sys2),
  +esys2_raw: {XE.Exec.step(q_sys2) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
    XE.State{XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
      Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
      XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))),
      mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}},
    XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
      Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
      XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
      St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len))),
    mem_h2) : XE.Step},
  +hret2: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb2, nxt}, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>},
  +hcalls2: Sm.CallsImp(e0_cs, calls2),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr2: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb2, s, nf, XW.U64.from_nat(2n), tab),
  +hfw2: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb2, ss, n, w, a_idx, r_idx, ns),
  +hcs2: St.CodeSame(xb2, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match can_b ecan_e:
    case False{} ecan_f:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +hcan_vs_f: {XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == False{} : Bool} =
        (%evmas_eq : {XM.Vmas.can(_, H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == False{} : Bool}; ecan_f)
      +er_none: {XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))) == None{} : Maybe<&2, Bs()>} =
        (%Equal.sym(XM.Mem, mem_h2, XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, emem) :
          {XM.Mem.read_bytes(_, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))) == None{} : Maybe<&2, Bs()>};
         %Equal.sym(Nat, Word.to_nat(64n, H.W64(0, out_len)), U32.to_nat(out_len), Sb.w64_to_nat.zero_hi(out_len)) :
          {XM.Mem.read_bytes(XM.Mem{XS0.VmaKind.vs(vk, bss, lo, hi), xb2, nxt}, H.W64(512, out_ptr), _) == None{} : Maybe<&2, Bs()>};
         %Equal.sym(Word(64n), XW.U64.from_nat(U32.to_nat(out_len)), H.W64(0, out_len), u64_from_to_u32(out_len)) :
          {XM.Mem.read_bytes.if(XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), _, True{}, False{}, False{}), U32.to_nat(out_len), xb2, H.W64(512, out_ptr)) == None{} : Maybe<&2, Bs()>};
         %Equal.sym(Bool, XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}), False{}, hcan_vs_f) :
          {XM.Mem.read_bytes.if(_, U32.to_nat(out_len), xb2, H.W64(512, out_ptr)) == None{} : Maybe<&2, Bs()>}; {==})
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +rs_in = XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
        rsp8, Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
        XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len)))
      +htrap: {XE.Exec.step(q_sys2) == XE.Step.trap{} : XE.Step} =
        Equal.trans(XE.Step, XE.Exec.step(q_sys2),
          XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
            XE.State{rs_in, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}, rs_in, mem_h2),
          XE.Step.trap{}, esys2_raw,
          (%Equal.sym(Maybe<&2, Bs()>, XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))), None{}, er_none) :
            {XE.Sys.write.done(_, XE.State{rs_in, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}, rs_in, mem_h2) == XE.Step.trap{} : XE.Step}; {==}))
      EmitRes.trap{k_sys2, q_sys2, hst_pre, htrap, ecan_f, hne0}
    case True{} ecan_t:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +hcan_vs_t: {XM.Vmas.can(XS0.VmaKind.vs(vk, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool} =
        (%evmas_eq : {XM.Vmas.can(_, H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool}; ecan_t)
      +hpos = u32_ne0_to_nat_pos(out_len, hne0)
      +hfit32 = heap_can_to_fits32(e, p0, out_ptr, out_len, ep0, h0g, h0l, hcode, hpos, ecan_t)
      +stb = Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))
      +xb_w = Stb.Write5.xb(xb, stb, H.bits(out_len))
      +xb_h1 = St.Bytes.store64(xb_w, StackHdr.rsp24(), H.W64(0, 4195295))
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +eread_eq: {XM.Bytes.read_list(U32.to_nat(out_len), xb2, H.W64(512, out_ptr)) == PayBytes(xb, out_ptr, out_len) : Bs()} =
        (%Equal.sym(XM.Bytes, xb2, St.Bytes.store64(xb_h1, rsp8, H.W64(0, 4195316)), exb2) :
          {XM.Bytes.read_list(U32.to_nat(out_len), _, H.W64(512, out_ptr)) == PayBytes(xb, out_ptr, out_len) : Bs()};
         Equal.trans(Bs(), XM.Bytes.read_list(U32.to_nat(out_len), St.Bytes.store64(xb_h1, rsp8, H.W64(0, 4195316)), H.W64(512, out_ptr)),
           XM.Bytes.read_list(U32.to_nat(out_len), xb_h1, H.W64(512, out_ptr)), PayBytes(xb, out_ptr, out_len),
           read_list.store64_rsp8(U32.to_nat(out_len), xb_h1, out_ptr, hfit32),
           Equal.trans(Bs(), XM.Bytes.read_list(U32.to_nat(out_len), xb_h1, H.W64(512, out_ptr)),
             XM.Bytes.read_list(U32.to_nat(out_len), xb_w, H.W64(512, out_ptr)), PayBytes(xb, out_ptr, out_len),
             read_list.store64_rsp24(U32.to_nat(out_len), xb_w, out_ptr, hfit32),
             read_list.write5(U32.to_nat(out_len), xb, stb, H.bits(out_len), out_ptr, hfit32))))
      +s_rs2 = XS0.WriteAll.rs(H.W64(0, out_len), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)),
        rsp8, Stb.StackHdr.va(), H.W64(512, out_ptr), H.W64(0, 1),
        XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len)))
      +esys2 = emit_len_pos.pay_sys.go(is3, vk, bss, lo, hi, rs, xb, xb2, nxt, pages, grows, calls2, bits, acc, rs_q, out_ptr, out_len,
        q_sys2, s_rs2, mem_h2, emem, {==}, hcan_vs_t, eread_eq, esys2_raw, to_bytes4.unpack(H.bits(out_len)))
      +hk1: {Nat.is_le(1n+k_sys2, 64n) == True{} : Bool} =
        K.le.trans(1n+k_sys2, Nat.add(k_sys2, 15n), 64n,
          (%Equal.sym(Nat, 1n+k_sys2, Nat.add(k_sys2, 1n), K.add.comm(1n, k_sys2)) : {Nat.is_le(_, Nat.add(k_sys2, 15n)) == True{} : Bool}; K.le.mono(k_sys2, 1n, 15n, {==})), hk_le)
      +st_step = emit.status_split(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len,
        k_sys2, q_sys2, s_rs2, mem_h2, pages, grows, calls2, hk1, hst_pre, esys2)
      emit_len_pos.cont(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls2, xb2, q_sys2, s_rs2, mem_h2, k_sys2, hne0, emem, {==}, hk_le, hk_pos, hst_pre,
        hret2, hcalls2, ebss, elo, ehi, em0, epages, hsr2, hfw2, hcs2, hb3, hc_wa, hc_ex, st_step)

def emit_len_pos.call2.go(gr2: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +rs_p2: XE.Regs, +k_pre: Nat,
  +hne0: {U32.is_eq(out_len, 0) == False{} : Bool},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +evmas_eq: {Mc.Env.vmas(e) == XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi) : List<&2, XM.Vma>},
  +exb1: {xb_h1 == St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)) : XM.Bytes},
  +hk_le: {Nat.is_le(Nat.add(k_pre, 20n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_pre) == True{} : Bool},
  +egr2: {XE.Calls.grant(calls1, 1n) == gr2 : Bool},
  +step_c: Bool.pick(Data, gr2,
    XSt.Steps(1n,
      Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, Nil{},
        Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}),
      XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs_p2, H.W64(0, 4195316)), 4, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))), H.W64(0, 4195352)),
        XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), St.Bytes.store64(xb_h1, Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8)), H.W64(0, 4195316)), nxt},
        1n, pages, grows, XE.Calls.tail(calls1), bits, Nil{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}),
    {XE.Exec.step(Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, Nil{},
      Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}})) == XE.Step.out_of_stack{} : XE.Step}),
  +hst_pre: XSt.Steps(k_pre, Mc.StateOf(e, rs, xb, bits),
    XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{},
      Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}}),
  +ers_p2: {rs_p2 == Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
    H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(), H.W64(0, 4195311),
    XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))) : XE.Regs},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match gr2 egr2 step_c:
    case False{} egr_f hoos:
      EmitRes.oos{k_pre,
        XE.State{rs_p2, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{},
          Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}, XE.Mode.session{acc, rs_q, None{}}},
        hst_pre, hoos,
        K.le.trans(1n+k_pre, Nat.add(k_pre, 20n), 64n,
          (%Equal.sym(Nat, 1n+k_pre, Nat.add(k_pre, 1n), K.add.comm(1n, k_pre)) : {Nat.is_le(_, Nat.add(k_pre, 20n)) == True{} : Bool}; K.le.mono(k_pre, 1n, 20n, {==})), hk_le),
        Stb.calls_imp.deny(e0_cs, calls1, egr_f, hcalls1)}
    case True{} _ hst_c:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +hdr5: Bs() = Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}
      +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
      +xb2 = St.Bytes.store64(xb_h1, rsp8, H.W64(0, 4195316))
      +cs2 = Iv.code_same.store64.aligned(xb_h1, m0, rsp8, H.W64(0, 4195316), hcs1, ({==}, ({==}, {==})), {==})
      +calls2 = XE.Calls.tail(calls1)
      +hcalls2 = Stb.calls_imp.tail(e0_cs, calls1, hcalls1)
      +e_mid: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +e_end: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls2, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +p_sf = Stb.store64_stack.preserves(e_mid, xb_h1, s, nf, XW.U64.from_nat(2n), tab, ss, n, w, a_idx, r_idx, ns, rsp8, H.W64(0, 4195316), ({==}, ({==}, {==})), ({==}, {==}), hsr1, hfw1)
      +hsr2 = Wd.store_rel.with_dc(e_mid, 0n, calls2, xb2, s, nf, XW.U64.from_nat(2n), tab,
        K.p2.fst(Wd.StoreRel(e_mid, xb2, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb2, ss, n, w, a_idx, r_idx, ns), p_sf))
      +hfw2 = Wd.fn_world.with_env(e_mid, e_end, xb2, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==},
        K.p2.snd(Wd.StoreRel(e_mid, xb2, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb2, ss, n, w, a_idx, r_idx, ns), p_sf))
      +hcan_l8 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, rsp8, H.W64(0, 8), True{}, False{}, {==})
      +hret2: {XM.Mem.load_u64(XM.Mem{vs, xb2, nxt}, rsp8) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>} =
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp8, H.W64(0, 8), True{}, False{}, False{}), True{}, hcan_l8) :
          {XM.Mem.load_u64.if(_, xb2, rsp8) == Some{H.W64(0, 4195316)} : Maybe<&2, Word(64n)>};
         Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z}, St.Bytes.load64(xb2, rsp8), H.W64(0, 4195316), St.load64.store64.eq(xb_h1, rsp8, H.W64(0, 4195316))))
      +fl_p = XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr))
      +mem_h2: XM.Mem = XM.Mem{vs, xb2, nxt}
      +q_wa0: XE.State = XE.State{
        XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
          H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
          St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195352), fl_p),
        mem_h2, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}
      +hst_c1: XSt.Steps(1n, XE.State{rs_p2, XM.Mem{vs, xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}, q_wa0) =
        (%ers_p2 :
          XSt.Steps(1n, XE.State{rs_p2, XM.Mem{vs, xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}},
            XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(_, H.W64(0, 4195316)), 4, rsp8), H.W64(0, 4195352)), mem_h2, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}); hst_c)
      +pwa = XS0.write_all.to_syscall(vk, bss, lo, hi, m0, H.W64(0, 5), H.W64(0, 4195369), out_len, H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
        H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), fl_p, xb2, nxt, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}, hne0, cs2, hc_wa)
      +rs_sys2 = XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
        H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195367), XW.Flags.logic(64n, H.W64(0, out_len)))
      +rs_in2 = XS0.WriteAll.rs(H.W64(0, 1), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp8, Stb.StackHdr.va(),
        H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, out_len)))
      +q_sys2: XE.State = XE.State{rs_sys2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}
      +hst_wa_sys = K.p2.fst(XSt.Steps(4n, q_wa0, q_sys2),
        {XE.Exec.step(q_sys2) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
          XE.State{rs_in2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}, rs_in2, mem_h2) : XE.Step}, pwa)
      +esys2_raw = K.p2.snd(XSt.Steps(4n, q_wa0, q_sys2),
        {XE.Exec.step(q_sys2) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h2, H.W64(512, out_ptr), Word.to_nat(64n, H.W64(0, out_len))),
          XE.State{rs_in2, mem_h2, 1n, pages, grows, calls2, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}, rs_in2, mem_h2) : XE.Step}, pwa)
      +hst_to_sys2 = XSt.steps.trans(k_pre, 5n, Mc.StateOf(e, rs, xb, bits),
        XE.State{rs_p2, XM.Mem{vs, xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}, q_sys2,
        hst_pre, XSt.steps.trans(1n, 4n,
          XE.State{rs_p2, XM.Mem{vs, xb_h1, nxt}, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}, q_wa0, q_sys2, hst_c1, hst_wa_sys))
      +hk_le2: {Nat.is_le(Nat.add(Nat.add(k_pre, 5n), 15n), 64n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(k_pre, 5n), 15n), Nat.add(k_pre, 20n), K.add.assoc(k_pre, 5n, 15n)) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le)
      +hk_pos2: {Nat.is_le(1n, Nat.add(k_pre, 5n)) == True{} : Bool} =
        K.le.trans(1n, k_pre, Nat.add(k_pre, 5n), hk_pos, K.le.add(k_pre, 5n))
      +exb2: {xb2 == St.Bytes.store64(St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)), rsp8, H.W64(0, 4195316)) : XM.Bytes} =
        Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, rsp8, H.W64(0, 4195316)), xb_h1,
          St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)), exb1)
      emit_len_pos.can_split(PayCan(e, out_ptr, out_len), is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len, p0,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls2, xb2, q_sys2, mem_h2, Nat.add(k_pre, 5n),
        hne0, ep0, h0g, h0l, hcode, {==}, evmas_eq, exb2, {==}, hk_le2, hk_pos2, hst_to_sys2, esys2_raw, hret2, hcalls2,
        ebss, elo, ehi, em0, epages, hsr2, hfw2, cs2, hb3, hc_wa, hc_ex)

def emit_len_pos(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +q_sys1: XE.State, +s_rs1: XE.Regs, +mem_h1: XM.Mem, +k_sys1: Nat,
  +hne0: {U32.is_eq(out_len, 0) == False{} : Bool},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +evmas_eq: {Mc.Env.vmas(e) == XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi) : List<&2, XM.Vma>},
  +exb1: {xb_h1 == St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)) : XM.Bytes},
  +emem: {mem_h1 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt} : XM.Mem},
  +es_rs: {s_rs1 == XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))) : XE.Regs},
  +hk_le: {Nat.is_le(Nat.add(k_sys1, 33n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys1) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys1, Mc.StateOf(e, rs, xb, bits), q_sys1),
  +esys_r: {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(out_len), Nil{},
    s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{},
    Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step},
  +hret1: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, StackHdr.rsp24()) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>},
  +hld0_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
  +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
  +mem_c: XM.Mem = XM.Mem{vs, xb_h1, nxt}
  +hdr5: Bs() = Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}
  +hle0_f: {Nat.is_le(U32.to_nat(out_len), 0n) == False{} : Bool} =
    nat_le_0_of_pos(U32.to_nat(out_len), u32_ne0_to_nat_pos(out_len, hne0))
  +rs_aft_sys = XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5)))
  +q_aft_sys: XE.State = XE.State{rs_aft_sys, mem_c, 1n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}
  +hstep1: XSt.Steps(1n, q_sys1, q_aft_sys) =
    XSt.steps.one(q_sys1, q_aft_sys,
      Equal.trans(XE.Step, XE.Exec.step(q_sys1),
        XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(out_len), Nil{},
          s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, hdr5),
        XE.Step.next{q_aft_sys}, esys_r,
        (%Equal.sym(Bool, Nat.is_le(U32.to_nat(out_len), 0n), False{}, hle0_f) :
          {XE.Sys.write.session.ready(_, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(out_len), Nil{}, s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, hdr5) == XE.Step.next{q_aft_sys} : XE.Step};
         %Equal.sym(XE.Regs, s_rs1, rs_aft_sys, es_rs) : {XE.Step.next{XE.State{_, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}} == XE.Step.next{q_aft_sys} : XE.Step};
         %Equal.sym(XM.Mem, mem_h1, mem_c, emem) : {XE.Step.next{XE.State{rs_aft_sys, _, 1n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}} == XE.Step.next{q_aft_sys} : XE.Step}; {==})))
  +hst_wa1 = XS0.write_all.after_syscall(vk, bss, lo, hi, m0, 5, H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), XW.Flags.logic(64n, H.W64(0, 5)),
    xb_h1, nxt, 1n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}, H.W64(0, 4195295), {==}, hret1, hcs1, hc_wa)
  +fl_sub5 = XW.Flags.sub(64n, H.W64(0, 5), H.W64(0, 5), XW.U64.zero())
  +rs_ret1 = Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)), Stb.StackHdr.va(), Stb.StackHdr.va(),
    Word.add(64n, Stb.StackHdr.va(), H.W64(0, 5)), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    H.W64(0, 4195295), fl_sub5)
  +q_ret1: XE.State = XE.State{rs_ret1, mem_c, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}
  +pp = Sb.session.after_run.prep_pay(vk, bss, lo, hi, m0, H.W64(0, 5), H.W64(0, 4195369), XW.U64.zero(), H.W64(0, Sb.EmitHdr.st_u32(is3)),
    Word.add(64n, Stb.StackHdr.va(), H.W64(0, 5)), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    fl_sub5, xb_h1, nxt, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}, out_ptr, out_len, hld0_h1, hld4_h1, hcs1, hb3)
  +rs_p2 = Sb.MkRs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, out_len), H.W64(0, Sb.EmitHdr.st_u32(is3)), XEl.Stack.rsp(), Stb.StackHdr.va(),
    H.W64(512, out_ptr), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    H.W64(0, 4195311), XW.Flags.add(64n, H.W64(0, out_ptr), St.Heap.va(), H.W64(512, out_ptr)))
  +q_p2: XE.State = XE.State{rs_p2, mem_c, 0n, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}}}
  +hst_pp = K.p2.fst(XSt.Steps(4n, q_ret1, q_p2), Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311)), pp)
  +hc_pay = K.p2.snd(XSt.Steps(4n, q_ret1, q_p2), Mc.CodeSpan(By.Puts([232, 36, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195311)), pp)
  +hst_pre2 = XSt.steps.trans(k_sys1, 13n, Mc.StateOf(e, rs, xb, bits), q_sys1, q_p2, hst_pre,
    XSt.steps.trans(1n, 12n, q_sys1, q_aft_sys, q_p2, hstep1, XSt.steps.trans(8n, 4n, q_aft_sys, q_ret1, q_p2, hst_wa1, hst_pp)))
  +rsp8 = Word.sub(64n, XEl.Stack.rsp(), H.W64(0, 8))
  +hcan_s8 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, rsp8, H.W64(0, 8), False{}, True{}, {==})
  +step_c = Stb.call_rel_wa.step(XE.Calls.grant(calls1, 1n), vk, bss, lo, hi, m0, rs_p2, xb_h1, nxt, pages, grows, calls1, bits, Nil{}, hdr5, XE.Mode.session{acc, rs_q, None{}},
    36, 0, 0, 0, H.W64(0, 36), rsp8, H.W64(0, 4195316), {==}, {==}, {==}, {==}, {==}, hcan_s8, hcs1, hc_pay)
  +hk_le2: {Nat.is_le(Nat.add(Nat.add(k_sys1, 13n), 20n), 64n) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(Nat.add(k_sys1, 13n), 20n), Nat.add(k_sys1, 33n), K.add.assoc(k_sys1, 13n, 20n)) : {Nat.is_le(_, 64n) == True{} : Bool}; hk_le)
  +hk_pos2: {Nat.is_le(1n, Nat.add(k_sys1, 13n)) == True{} : Bool} =
    K.le.trans(1n, k_sys1, Nat.add(k_sys1, 13n), hk_pos, K.le.add(k_sys1, 13n))
  emit_len_pos.call2.go(XE.Calls.grant(calls1, 1n), is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len, p0,
    bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, rs_p2, Nat.add(k_sys1, 13n),
    hne0, ep0, h0g, h0l, hcode, evmas_eq, exb1, hk_le2, hk_pos2, {==}, step_c, hst_pre2, {==}, hcalls1,
    ebss, elo, ehi, em0, epages, hsr1, hfw1, hcs1, hb3, hc_wa, hc_ex)

# Dispatch on U32.is_eq(out_len, 0) at syscall #1
def write_hdr_and_pay.len_split(is0: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls1: List<&2, Nat>,
  +xb_h1: XM.Bytes, +q_sys1: XE.State, +s_rs1: XE.Regs, +mem_h1: XM.Mem, +k_sys1: Nat,
  +eis0: {U32.is_eq(out_len, 0) == is0 : Bool},
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +evmas_eq: {Mc.Env.vmas(e) == XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi) : List<&2, XM.Vma>},
  +exb1: {xb_h1 == St.Bytes.store64(Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)), StackHdr.rsp24(), H.W64(0, 4195295)) : XM.Bytes},
  +emem: {mem_h1 == XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt} : XM.Mem},
  +es_rs: {s_rs1 == XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), StackHdr.rsp24(), Stb.StackHdr.va(),
    Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
    St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5))) : XE.Regs},
  +hk_le: {Nat.is_le(Nat.add(k_sys1, 33n), 64n) == True{} : Bool},
  +hk_pos: {Nat.is_le(1n, k_sys1) == True{} : Bool},
  +hst_pre: XSt.Steps(k_sys1, Mc.StateOf(e, rs, xb, bits), q_sys1),
  +esys_r: {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(out_len), 0n), Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(out_len), Nil{},
    s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{},
    Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(out_len))}) : XE.Step},
  +hret1: {XM.Mem.load_u64(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, StackHdr.rsp24()) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>},
  +hld0_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4_h1: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +hcalls1: Sm.CallsImp(e0_cs, calls1),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr1: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, s, nf, XW.U64.from_nat(2n), tab),
  +hfw1: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_h1, ss, n, w, a_idx, r_idx, ns),
  +hcs1: St.CodeSame(xb_h1, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match is0 eis0:
    case True{} e0t:
      +eq0: {out_len == 0 : U32} = u32_eq_to_eq(out_len, 0, e0t)
      +hk_le0: {Nat.is_le(Nat.add(k_sys1, 23n), 64n) == True{} : Bool} =
        K.le.trans(Nat.add(k_sys1, 23n), Nat.add(k_sys1, 33n), 64n, K.le.mono(k_sys1, 23n, 33n, {==}), hk_le)
      +esys_0: {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(True{}, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), 0n, Nil{},
          s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{},
          Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(0))}) : XE.Step} =
        (%eq0 : {XE.Exec.step(q_sys1) == XE.Sys.write.session.ready(Nat.is_le(U32.to_nat(_), 0n), Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), U32.to_nat(_), Nil{},
          s_rs1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, acc, rs_q, None{}, Con{Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), XW.U64.to_bytes4(H.bits(_))}) : XE.Step}; esys_r)
      +hld4_0: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(0)} : Maybe<&2, Word(32n)>} =
        (%eq0 : {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_h1, nxt}, H.W64(512, 4)) == Some{H.bits(_)} : Maybe<&2, Word(32n)>}; hld4_h1)
      %Equal.sym(U32, out_len, 0, eq0) : EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, _>
      emit_len0(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, q_sys1, s_rs1, mem_h1, k_sys1, emem, es_rs, hk_le0, hk_pos, hst_pre, esys_0,
        hret1, hld0_h1, hld4_0, hcalls1, ebss, elo, ehi, em0, epages, hsr1, hfw1, hcs1, hb3, hc_wa, hc_ex)
    case False{} e0f:
      emit_len_pos(is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len, p0,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, q_sys1, s_rs1, mem_h1, k_sys1, e0f, ep0, h0g, h0l, hcode, evmas_eq, exb1, emem, es_rs,
        hk_le, hk_pos, hst_pre, esys_r, hret1, hld0_h1, hld4_h1, hcalls1, ebss, elo, ehi, em0, epages, hsr1, hfw1, hcs1, hb3, hc_wa, hc_ex)

def emit_hdr_steps.bounds(is3: Bool) ->
  K.P2({Nat.is_le(Nat.add(Nat.add(Sb.EmitHdr.steps(is3), 5n), 33n), 64n) == True{} : Bool},
       {Nat.is_le(1n, Nat.add(Sb.EmitHdr.steps(is3), 5n)) == True{} : Bool}):
  match is3:
    case False{}: ({==}, {==})
    case True{}: ({==}, {==})

def emit_hdr_steps.le_oos(is3: Bool) -> {Nat.is_le(1n+Sb.EmitHdr.steps(is3), 64n) == True{} : Bool}:
  match is3:
    case False{}: {==}
    case True{}: {==}

def write_hdr_and_pay.call1.go(gr1: Bool, +is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes, +p0w: Word(64n), +p1w: Word(64n), +nxt: Word(64n),
  +pages: Word(64n), +grows: List<&2, Bool>, +calls0: List<&2, Nat>,
  +xb_w: XM.Bytes, +rs_c1: XE.Regs,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +evmas_eq: {Mc.Env.vmas(e) == XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi) : List<&2, XM.Vma>},
  +exbw: {xb_w == Stb.Write5.xb(xb, Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3)), H.bits(out_len)) : XM.Bytes},
  +ers_c1: {rs_c1 == Sb.EmitHdr.rs_call(rs, is3) : XE.Regs},
  +egr1: {XE.Calls.grant(calls0, 1n) == gr1 : Bool},
  +step_c1: Bool.pick(Data, gr1,
    XSt.Steps(1n,
      Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_c1, xb_w, nxt, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}),
      XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(rs_c1, H.W64(0, 4195295)), 4, StackHdr.rsp24()), H.W64(0, 4195352)),
        XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), St.Bytes.store64(xb_w, StackHdr.rsp24(), H.W64(0, 4195295)), nxt},
        1n, pages, grows, XE.Calls.tail(calls0), bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}),
    {XE.Exec.step(Stb.CallRelWa.q0(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi, rs_c1, xb_w, nxt, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}})) == XE.Step.out_of_stack{} : XE.Step}),
  +hst_prep: XSt.Steps(Sb.EmitHdr.steps(is3), Mc.StateOf(e, rs, xb, bits),
    XE.State{rs_c1, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}),
  +hld0: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4: {XM.Mem.load_u32(XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +hcalls0: Sm.CallsImp(e0_cs, calls0),
  +ebss: {Mc.Env.bss(e) == bss : U32}, +elo: {Mc.Env.lo(e) == lo : U32}, +ehi: {Mc.Env.hi(e) == hi : U32},
  +em0: {Mc.Env.m0(e) == m0 : XM.Bytes}, +epages: {Ct.Env.pages(e) == pages : Word(64n)},
  +hsr_w: Wd.StoreRel(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_w, s, nf, XW.U64.from_nat(2n), tab),
  +hfw_w: Wd.FnWorld(Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb_w, ss, n, w, a_idx, r_idx, ns),
  +hcs_w: St.CodeSame(xb_w, m0),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), bss, lo, hi, m0, H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), bss, lo, hi, m0, H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match gr1 egr1 step_c1:
    case False{} egr_f hoos:
      EmitRes.oos{Sb.EmitHdr.steps(is3),
        XE.State{rs_c1, XM.Mem{XS0.VmaKind.vs(XS0.VK.vmas{None{}, p0w, p1w}, bss, lo, hi), xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}},
        hst_prep, hoos, emit_hdr_steps.le_oos(is3), Stb.calls_imp.deny(e0_cs, calls0, egr_f, hcalls0)}
    case True{} _ hst_c:
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +vs = XS0.VmaKind.vs(vk, bss, lo, hi)
      +stb = Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))
      +rsp24 = StackHdr.rsp24()
      +xb_h1 = St.Bytes.store64(xb_w, rsp24, H.W64(0, 4195295))
      +exb1: {xb_h1 == St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)) : XM.Bytes} =
        Equal.cong(XM.Bytes, XM.Bytes, z => St.Bytes.store64(z, rsp24, H.W64(0, 4195295)), xb_w, Stb.Write5.xb(xb, stb, H.bits(out_len)), exbw)
      +cs1 = Iv.code_same.store64.aligned(xb_w, m0, rsp24, H.W64(0, 4195295), hcs_w, ({==}, ({==}, {==})), {==})
      +calls1 = XE.Calls.tail(calls0)
      +hcalls1 = Stb.calls_imp.tail(e0_cs, calls0, hcalls0)
      +e_mid: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +e_h1: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls1, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +p_sf = Stb.store64_stack.preserves(e_mid, xb_w, s, nf, XW.U64.from_nat(2n), tab, ss, n, w, a_idx, r_idx, ns, rsp24, H.W64(0, 4195295), ({==}, ({==}, {==})), ({==}, {==}), hsr_w, hfw_w)
      +hsr1 = Wd.store_rel.with_dc(e_mid, 0n, calls1, xb_h1, s, nf, XW.U64.from_nat(2n), tab,
        K.p2.fst(Wd.StoreRel(e_mid, xb_h1, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb_h1, ss, n, w, a_idx, r_idx, ns), p_sf))
      +hfw1 = Wd.fn_world.with_env(e_mid, e_h1, xb_h1, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==},
        K.p2.snd(Wd.StoreRel(e_mid, xb_h1, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e_mid, xb_h1, ss, n, w, a_idx, r_idx, ns), p_sf))
      +mem_h1: XM.Mem = XM.Mem{vs, xb_h1, nxt}
      +hcan_l8 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, rsp24, H.W64(0, 8), True{}, False{}, {==})
      +hret1: {XM.Mem.load_u64(mem_h1, rsp24) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>} =
        (%Equal.sym(Bool, XM.Vmas.can(vs, rsp24, H.W64(0, 8), True{}, False{}, False{}), True{}, hcan_l8) :
          {XM.Mem.load_u64.if(_, xb_h1, rsp24) == Some{H.W64(0, 4195295)} : Maybe<&2, Word(64n)>};
         Equal.cong(Word(64n), Maybe<&2, Word(64n)>, z => Some{z}, St.Bytes.load64(xb_h1, rsp24), H.W64(0, 4195295), St.load64.store64.eq(xb_w, rsp24, H.W64(0, 4195295))))
      +hld0_h1: {XM.Mem.load_u32(mem_h1, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>} =
        (%Equal.sym(XM.Bytes, xb_h1, St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), exb1) :
          {XM.Mem.load_u32.if(XM.Vmas.can(vs, St.Heap.va(), H.W64(0, 4), True{}, False{}, False{}), _, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>};
         Equal.trans(Maybe<&2, Word(32n)>,
           XM.Mem.load_u32.if(XM.Vmas.can(vs, St.Heap.va(), H.W64(0, 4), True{}, False{}, False{}), St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), St.Heap.va()),
           XM.Mem.load_u32.if(XM.Vmas.can(vs, St.Heap.va(), H.W64(0, 4), True{}, False{}, False{}), xb, St.Heap.va()), Some{H.bits(out_ptr)},
           load_u32_512_0.h1(XM.Vmas.can(vs, St.Heap.va(), H.W64(0, 4), True{}, False{}, False{}), xb, stb, H.bits(out_len)), hld0))
      +hld4_h1: {XM.Mem.load_u32(mem_h1, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>} =
        (%Equal.sym(XM.Bytes, xb_h1, St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), exb1) :
          {XM.Mem.load_u32.if(XM.Vmas.can(vs, H.W64(512, 4), H.W64(0, 4), True{}, False{}, False{}), _, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>};
         Equal.trans(Maybe<&2, Word(32n)>,
           XM.Mem.load_u32.if(XM.Vmas.can(vs, H.W64(512, 4), H.W64(0, 4), True{}, False{}, False{}), St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), H.W64(512, 4)),
           XM.Mem.load_u32.if(XM.Vmas.can(vs, H.W64(512, 4), H.W64(0, 4), True{}, False{}, False{}), xb, H.W64(512, 4)), Some{H.bits(out_len)},
           load_u32_512_4.h1(XM.Vmas.can(vs, H.W64(512, 4), H.W64(0, 4), True{}, False{}, False{}), xb, stb, H.bits(out_len)), hld4))
      +fl_sub = XW.Flags.sub(64n, XEl.Stack.rsp(), H.W64(0, 16), Stb.StackHdr.va())
      +q_wa0: XE.State = XE.State{
        XS0.WriteAll.rs(H.W64(0, Sb.EmitHdr.st_u32(is3)), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp24, Stb.StackHdr.va(),
          Stb.StackHdr.va(), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
          St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195352), fl_sub),
        mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +hst_c1: XSt.Steps(1n, XE.State{rs_c1, XM.Mem{vs, xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, q_wa0) =
        (%ers_c1 :
          XSt.Steps(1n, XE.State{rs_c1, XM.Mem{vs, xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}},
            XE.State{XE.Regs.set_rip(XE.Regs.set(XE.Regs.set_rip(_, H.W64(0, 4195295)), 4, rsp24), H.W64(0, 4195352)), mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}); hst_c)
      +pwa = XS0.write_all.to_syscall(vk, bss, lo, hi, m0, H.W64(0, Sb.EmitHdr.st_u32(is3)), XE.Regs.get(rs, 1), 5, H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp24, Stb.StackHdr.va(),
        Stb.StackHdr.va(), XE.Regs.get(rs, 7), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), fl_sub, xb_h1, nxt, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}, {==}, cs1, hc_wa)
      +rs_sys1 = XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp24, Stb.StackHdr.va(),
        Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195367), XW.Flags.logic(64n, H.W64(0, 5)))
      +rs_in1 = XS0.WriteAll.rs(H.W64(0, 1), XE.Regs.get(rs, 1), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp24, Stb.StackHdr.va(),
        Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XE.Regs.get(rs, 11),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5)))
      +q_sys1: XE.State = XE.State{rs_sys1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +hst_wa_sys = K.p2.fst(XSt.Steps(4n, q_wa0, q_sys1),
        {XE.Exec.step(q_sys1) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), Word.to_nat(64n, H.W64(0, 5))),
          XE.State{rs_in1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, rs_in1, mem_h1) : XE.Step}, pwa)
      +esys1_raw = K.p2.snd(XSt.Steps(4n, q_wa0, q_sys1),
        {XE.Exec.step(q_sys1) == XE.Sys.write.done(XM.Mem.read_bytes(mem_h1, Stb.StackHdr.va(), Word.to_nat(64n, H.W64(0, 5))),
          XE.State{rs_in1, mem_h1, 1n, pages, grows, calls1, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, rs_in1, mem_h1) : XE.Step}, pwa)
      +hst_to_sys1 = XSt.steps.trans(Sb.EmitHdr.steps(is3), 5n, Mc.StateOf(e, rs, xb, bits),
        XE.State{rs_c1, XM.Mem{vs, xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, q_sys1,
        hst_prep, XSt.steps.trans(1n, 4n,
          XE.State{rs_c1, XM.Mem{vs, xb_w, nxt}, 0n, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, q_wa0, q_sys1, hst_c1, hst_wa_sys))
      +s_rs1 = XS0.WriteAll.rs(H.W64(0, 5), H.W64(0, 4195369), H.W64(0, 5), H.W64(0, Sb.EmitHdr.st_u32(is3)), rsp24, Stb.StackHdr.va(),
        Stb.StackHdr.va(), H.W64(0, 1), XE.Regs.get(rs, 8), XE.Regs.get(rs, 9), XE.Regs.get(rs, 10), XW.U64.zero(),
        St.Heap.va(), St.Flat.va(), St.FnTab.va(), St.Data.va(), H.W64(0, 4195369), XW.Flags.logic(64n, H.W64(0, 5)))
      +hcan_r5 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, Stb.StackHdr.va(), H.W64(0, 5), True{}, False{}, {==})
      +emem_exb: {mem_h1 == XM.Mem{vs, St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), nxt} : XM.Mem} =
        Equal.cong(XM.Bytes, XM.Mem, z => XM.Mem{vs, z, nxt}, xb_h1, St.Bytes.store64(Stb.Write5.xb(xb, stb, H.bits(out_len)), rsp24, H.W64(0, 4195295)), exb1)
      +esys_r = emit.hdr_sys_eq.go(is3, vk, bss, lo, hi, rs, xb, nxt, pages, grows, calls1, bits, acc, rs_q, out_len,
        q_sys1, s_rs1, mem_h1, emem_exb, {==}, hcan_r5, esys1_raw, to_bytes4.unpack(H.bits(out_len)))
      +pb = emit_hdr_steps.bounds(is3)
      +hk_le = K.p2.fst({Nat.is_le(Nat.add(Nat.add(Sb.EmitHdr.steps(is3), 5n), 33n), 64n) == True{} : Bool}, {Nat.is_le(1n, Nat.add(Sb.EmitHdr.steps(is3), 5n)) == True{} : Bool}, pb)
      +hk_pos = K.p2.snd({Nat.is_le(Nat.add(Nat.add(Sb.EmitHdr.steps(is3), 5n), 33n), 64n) == True{} : Bool}, {Nat.is_le(1n, Nat.add(Sb.EmitHdr.steps(is3), 5n)) == True{} : Bool}, pb)
      write_hdr_and_pay.len_split(U32.is_eq(out_len, 0), is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len, p0,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls1, xb_h1, q_sys1, s_rs1, mem_h1, Nat.add(Sb.EmitHdr.steps(is3), 5n),
        {==}, ep0, h0g, h0l, hcode, evmas_eq, exb1, {==}, {==}, hk_le, hk_pos, hst_to_sys1, esys_r, hret1, hld0_h1, hld4_h1, hcalls1,
        ebss, elo, ehi, em0, epages, hsr1, hfw1, cs1, hb3, hc_wa, hc_ex)

def session_b3.call_hdr(+bss: U32, +lo: U32, +hi: U32, +m0: XM.Bytes,
  hb3: Mc.CodeSpan(Sb.Session.b3(), bss, lo, hi, m0, H.W64(0, 4195252))) ->
  Mc.CodeSpan(By.Puts([232, 57, 0, 0, 0], Nil{}), bss, lo, hi, m0, H.W64(0, 4195290)):
  +pre = By.Puts([
    72, 137, 195, 72, 133, 219, 116, 6, 72, 131, 251, 3, 117, 71, 72, 131, 236, 16, 136, 28, 36, 65, 139, 84, 36, 4,
    137, 84, 36, 1, 72, 137, 230, 186, 5, 0, 0, 0
  ], Nil{})
  +i_c1 = By.Puts([232, 57, 0, 0, 0], Nil{})
  +rest = By.Puts([
    72, 131, 196, 16, 65, 139, 52, 36, 65, 139, 84, 36, 4, 76, 1, 230, 232, 36, 0, 0, 0, 72, 133, 219, 116, 5, 233, 247, 254, 255, 255
  ], Nil{})
  XS0.cs.l(i_c1, rest, bss, lo, hi, m0, H.W64(0, 4195290),
    XS0.cs.r(pre, K.app(Word(8n), i_c1, rest), bss, lo, hi, m0, H.W64(0, 4195252), H.W64(0, 4195290), {==}, hb3))

def io.batch(z: Sm.IoState) -> Maybe<&2, Word(64n)>:
  match z:
    case Sm.IoState{b, _, _, _}: b

def io.sin(z: Sm.IoState) -> Bs():
  match z:
    case Sm.IoState{_, x, _, _}: x

def io.sout(z: Sm.IoState) -> Bs():
  match z:
    case Sm.IoState{_, _, x, _}: x

def io.mode(z: Sm.IoState) -> XE.Mode:
  match z:
    case Sm.IoState{_, _, _, x}: x

# Top-level Section 1 entry point: from 0x4003b4 after Rt.run returns status 0 (is3=False) or 3 (is3=True)
def write_hdr_and_pay(+is3: Bool, +e: Mc.Env, +rs: XE.Regs, +xb: XM.Bytes, +bits: List<&2, Bool>,
  +s: Ex.Wasm.Store, +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +e0_cs: List<&2, Nat>, +acc: List<&2, Bs()>, +rs_q: List<&2, Bs()>, +out_ptr: U32, +out_len: U32, +p0: U32,
  +er0: {XE.Regs.get(rs, 0) == H.W64(0, Sb.EmitHdr.st_u32(is3)) : Word(64n)},
  +erip: {XE.Regs.rip(rs) == H.W64(0, 4195252) : Word(64n)},
  +hpin: Iv.PinnedRegs(rs, XEl.Stack.rsp(), Stb.StackHdr.va()),
  +edep: {Mc.Env.depth(e) == 0n : Nat},
  +eio: {Sm.Env.io(e) == Sm.IoState{None{}, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}} : Sm.IoState},
  +hcalls: Sm.CallsImp(e0_cs, Ca.Env.calls(e)),
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hld0: {XM.Mem.load_u32(Mc.Env.mem(e, xb), St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
  +hld4: {XM.Mem.load_u32(Mc.Env.mem(e, xb), H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
  +hsr: Wd.StoreRel(e, xb, s, nf, XW.U64.from_nat(2n), tab),
  +hfw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns),
  +hcs: St.CodeSame(xb, Mc.Env.m0(e)),
  +hb3: Mc.CodeSpan(Sb.Session.b3(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195252)),
  +hc_wa: Mc.CodeSpan(XS0.Stub.write_all(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195352)),
  +hc_ex: Mc.CodeSpan(XS0.Stub.exit(), Mc.Env.bss(e), Mc.Env.lo(e), Mc.Env.hi(e), Mc.Env.m0(e), H.W64(0, 4195326))) ->
  EmitRes<is3, e, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>:
  match e edep eio hcalls ep0 hcode hld0 hld4 hsr hfw hcs hb3 hc_wa hc_ex:
    case Mc.Env{+bss, +lo, +hi, +m0, +batch, +p0w, +p1w, +nxt, +depth, +pages, +grows, +calls0, +sin, +sout, +mode} ed0 eio0 hc0 ep00 hco0 hld00 hld40 hsr0 hfw0 hcs0 hb30 hcwa0 hcex0:
      +eb: {batch == None{} : Maybe<&2, Word(64n)>} =
        Equal.cong(Sm.IoState, Maybe<&2, Word(64n)>, z => io.batch(z),
          Sm.IoState{batch, sin, sout, mode}, Sm.IoState{None{}, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, eio0)
      +esin: {sin == Nil{} : Bs()} =
        Equal.cong(Sm.IoState, Bs(), z => io.sin(z),
          Sm.IoState{batch, sin, sout, mode}, Sm.IoState{None{}, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, eio0)
      +esout: {sout == Nil{} : Bs()} =
        Equal.cong(Sm.IoState, Bs(), z => io.sout(z),
          Sm.IoState{batch, sin, sout, mode}, Sm.IoState{None{}, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, eio0)
      +emode: {mode == XE.Mode.session{acc, rs_q, None{}} : XE.Mode} =
        Equal.cong(Sm.IoState, XE.Mode, z => io.mode(z),
          Sm.IoState{batch, sin, sout, mode}, Sm.IoState{None{}, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, eio0)
      %Equal.sym(Maybe<&2, Word(64n)>, batch, None{}, eb) : EmitRes<is3, Mc.Env{bss, lo, hi, m0, _, p0w, p1w, nxt, depth, pages, grows, calls0, sin, sout, mode}, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>
      %Equal.sym(Nat, depth, 0n, ed0) : EmitRes<is3, Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, _, pages, grows, calls0, sin, sout, mode}, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>
      %Equal.sym(Bs(), sin, Nil{}, esin) : EmitRes<is3, Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, _, sout, mode}, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>
      %Equal.sym(Bs(), sout, Nil{}, esout) : EmitRes<is3, Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, _, mode}, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>
      %Equal.sym(XE.Mode, mode, XE.Mode.session{acc, rs_q, None{}}, emode) : EmitRes<is3, Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, _}, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len>
      +e0: Mc.Env = Mc.Env{bss, lo, hi, m0, None{}, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}
      +hld0_0: {XM.Mem.load_u32(Mc.Env.mem(e0, xb), St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>} =
        (%eb : {XM.Mem.load_u32(XM.Mem{XMm.Vmas.of(_, p0w, p1w, bss, lo, hi), xb, nxt}, St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>}; hld00)
      +hld4_0: {XM.Mem.load_u32(Mc.Env.mem(e0, xb), H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>} =
        (%eb : {XM.Mem.load_u32(XM.Mem{XMm.Vmas.of(_, p0w, p1w, bss, lo, hi), xb, nxt}, H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>}; hld40)
      +hsr_0: Wd.StoreRel(e0, xb, s, nf, XW.U64.from_nat(2n), tab) =
        (%eb : Wd.StoreRel(Mc.Env{bss, lo, hi, m0, _, p0w, p1w, nxt, 0n, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb, s, nf, XW.U64.from_nat(2n), tab);
         %ed0 : Wd.StoreRel(Mc.Env{bss, lo, hi, m0, batch, p0w, p1w, nxt, _, pages, grows, calls0, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb, s, nf, XW.U64.from_nat(2n), tab);
         %esin : Wd.StoreRel(Mc.Env{bss, lo, hi, m0, batch, p0w, p1w, nxt, depth, pages, grows, calls0, _, Nil{}, XE.Mode.session{acc, rs_q, None{}}}, xb, s, nf, XW.U64.from_nat(2n), tab);
         %esout : Wd.StoreRel(Mc.Env{bss, lo, hi, m0, batch, p0w, p1w, nxt, depth, pages, grows, calls0, sin, _, XE.Mode.session{acc, rs_q, None{}}}, xb, s, nf, XW.U64.from_nat(2n), tab);
         %emode : Wd.StoreRel(Mc.Env{bss, lo, hi, m0, batch, p0w, p1w, nxt, depth, pages, grows, calls0, sin, sout, _}, xb, s, nf, XW.U64.from_nat(2n), tab); hsr0)
      +hfw_0: Wd.FnWorld(e0, xb, ss, n, w, a_idx, r_idx, ns) =
        Wd.fn_world.with_env(Mc.Env{bss, lo, hi, m0, batch, p0w, p1w, nxt, depth, pages, grows, calls0, sin, sout, mode}, e0, xb, ss, n, w, a_idx, r_idx, ns, {==}, {==}, {==}, {==}, hfw0)
      +stb = Sd.Byte.from_u32(Sb.EmitHdr.st_u32(is3))
      +xb_w = Stb.Write5.xb(xb, stb, H.bits(out_len))
      +rs_c1 = Sb.EmitHdr.rs_call(rs, is3)
      +hst_prep = Sb.session.after_run.prep_hdr(is3, e0, rs, xb, bits, out_len, er0, {==}, {==}, erip, hpin, hld4_0, hcs0, hb30)
      +pw = Stb.write5_hdr.preserves(e0, xb, s, nf, XW.U64.from_nat(2n), tab, ss, n, w, a_idx, r_idx, ns, stb, H.bits(out_len), hsr_0, hfw_0)
      +hsr_w = K.p2.fst(Wd.StoreRel(e0, xb_w, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e0, xb_w, ss, n, w, a_idx, r_idx, ns), pw)
      +hfw_w = K.p2.snd(Wd.StoreRel(e0, xb_w, s, nf, XW.U64.from_nat(2n), tab), Wd.FnWorld(e0, xb_w, ss, n, w, a_idx, r_idx, ns), pw)
      +hcs_w = Sb.code_same.write4_rsp15(H.bits(out_len), XM.Bytes.set(xb, Stb.StackHdr.va(), stb), m0, St.code_same.set(xb, m0, Stb.StackHdr.va(), stb, hcs0, {==}))
      +vk: XS0.VmaKind = XS0.VK.vmas{None{}, p0w, p1w}
      +hcan_s24 = Stb.vmas_can.stack_concrete(None{}, p0w, p1w, bss, lo, hi, StackHdr.rsp24(), H.W64(0, 8), False{}, True{}, {==})
      +hc_c1 = session_b3.call_hdr(bss, lo, hi, m0, hb30)
      +step_c1 = Stb.call_rel_wa.step(XE.Calls.grant(calls0, 1n), vk, bss, lo, hi, m0, rs_c1, xb_w, nxt, pages, grows, calls0, bits, Nil{}, Nil{}, XE.Mode.session{acc, rs_q, None{}},
        57, 0, 0, 0, H.W64(0, 57), StackHdr.rsp24(), H.W64(0, 4195295), {==}, {==}, {==}, {==}, {==}, hcan_s24, hcs_w, hc_c1)
      write_hdr_and_pay.call1.go(XE.Calls.grant(calls0, 1n), is3, e0, rs, xb, bits, s, nf, tab, ss, n, w, a_idx, r_idx, ns, e0_cs, acc, rs_q, out_ptr, out_len, p0,
        bss, lo, hi, m0, p0w, p1w, nxt, pages, grows, calls0, xb_w, rs_c1,
        ep00, h0g, h0l, hco0, {==}, {==}, {==}, {==}, step_c1, hst_prep, hld0_0, hld4_0, hc0,
        {==}, {==}, {==}, {==}, {==}, hsr_w, hfw_w, hcs_w, hb30, hcwa0, hcex0)

# ---------------------------------------------------------------------------
# 2. Direct & Subset call wrappers for Rt.alloc (23) and Rt.run (24)
# ---------------------------------------------------------------------------

def add_le_mono(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
  ha: {Nat.is_le(a1, a2) == True{} : Bool}, hb: {Nat.is_le(b1, b2) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a1, b1), Nat.add(a2, b2)) == True{} : Bool}:
  K.le.trans(Nat.add(a1, b1), Nat.add(a1, b2), Nat.add(a2, b2), K.le.mono(a1, b1, b2, hb),
    (%K.add.comm(b2, a1) : {Nat.is_le(_, Nat.add(a2, b2)) == True{} : Bool};
     %K.add.comm(b2, a2) : {Nat.is_le(Nat.add(b2, a1), _) == True{} : Bool};
     K.le.mono(b2, a1, a2, ha)))

def mul_le_l(a: Nat, b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(a, c), Nat.mul(b, c)) == True{} : Bool}:
  match a b h:
    case 0n +b0 _: K.le.of_zero(Nat.mul(b0, c))
    case 1n++ap 0n h0: K.ff({Nat.is_le(Nat.add(c, Nat.mul(ap, c)), 0n) == True{} : Bool}, h0)
    case 1n++p 1n++q h1: K.le.mono(c, Nat.mul(p, c), Nat.mul(q, c), mul_le_l(p, q, c, h1))

def direct_out.widen.go(r: Nt.Res, +k: Nat, +q1: Nat, +q2: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +hB: {Nat.is_le(Nat.mul(1n+q1, Sm.K_step(Sm.SimWorld.w(sw))), Nat.mul(1n+q2, Sm.K_step(Sm.SimWorld.w(sw)))) == True{} : Bool},
  d: Dp.DirectOut(r, k, q1, sw, o, e0, rs0, xb0, bits0)) ->
  Dp.DirectOut(r, k, q2, sw, o, e0, rs0, xb0, bits0):
  match r d:
    case Nt.Res.ret{+wd, +s2} Inl{(+kx, (+sp, (hst, (hoos, (hle1, hhf)))))}:
      Inl{(kx, (sp, (hst, (hoos, (K.le.trans(1n+kx, Nat.mul(1n+q1, Sm.K_step(Sm.SimWorld.w(sw))), Nat.mul(1n+q2, Sm.K_step(Sm.SimWorld.w(sw))), hle1, hB), hhf)))))}
    case Nt.Res.ret{+wd, +s2} Inr{(+kx, (+hi, (+lo, (+gl2, (+mem2, (+e_e, (+rs_e, (+xb_e, (+bits_e, (hst, (hle1, rest)))))))))))}:
      Inr{(kx, (hi, (lo, (gl2, (mem2, (e_e, (rs_e, (xb_e, (bits_e, (hst, (K.le.trans(kx, Nat.mul(1n+q1, Sm.K_step(Sm.SimWorld.w(sw))), Nat.mul(1n+q2, Sm.K_step(Sm.SimWorld.w(sw))), hle1, hB), rest)))))))))))}
    case Nt.Res.trap{} Inl{(+kx, (+sp, (hst, (hoos, (hle1, hhf)))))}:
      Inl{(kx, (sp, (hst, (hoos, (K.le.trans(1n+kx, Nat.mul(1n+q1, Sm.K_step(Sm.SimWorld.w(sw))), Nat.mul(1n+q2, Sm.K_step(Sm.SimWorld.w(sw))), hle1, hB), hhf)))))}
    case Nt.Res.trap{} Inr{(+kx, (+sp, (hst, (htr, hle1))))}:
      Inr{(kx, (sp, (hst, (htr, K.le.trans(1n+kx, Nat.mul(1n+q1, Sm.K_step(Sm.SimWorld.w(sw))), Nat.mul(1n+q2, Sm.K_step(Sm.SimWorld.w(sw))), hle1, hB)))))}
    case Nt.Res.more{} d0: d0
    case Nt.Res.wrong{} _: Unit{}

def direct_out.widen(+r: Nt.Res, +k: Nat, +q1: Nat, +q2: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +hle: {Nat.is_le(q1, q2) == True{} : Bool},
  d: Dp.DirectOut(r, k, q1, sw, o, e0, rs0, xb0, bits0)) ->
  Dp.DirectOut(r, k, q2, sw, o, e0, rs0, xb0, bits0):
  direct_out.widen.go(r, k, q1, q2, sw, o, e0, rs0, xb0, bits0,
    mul_le_l(1n+q1, 1n+q2, Sm.K_step(Sm.SimWorld.w(sw)), hle), d)

def rt_depth.le_frames(+u: Nat, +ds: List<&2, Nat>) ->
  {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 1n), Pg.Program.frames()) == True{} : Bool}:
  +d = Nt.Fn.depth(Nt.Fn.rt{u}, ds)
  %Equal.sym(Nat, Nat.add(d, 1n), 1n+d, K.add.comm(d, 1n)) : {Nat.is_le(_, 16n) == True{} : Bool}
  K.le.trans(d, Nt.Call.limit(), 15n, Cs.depth.limit(Nt.Fn.rt{u}, ds), {==})

def fun_in.of_find(+fs: List<&2, Nt.Fun>, +f: Nt.Fn, +g: Nt.Fn, +k0: Nat, +c: Nt.Ins,
  efind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{g, k0, c}} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.is_in(fs, f, k0) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{g, k0, c}}, efind) : {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, k0)) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(k0, k0), True{}, K.eq.refl(k0)) : {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(_, c)) == True{} : Bool}
  {==}

def direct_rt_call.at.go(+sw: Sm.SimWorld, +k: Nat, +o: Ms.Out, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two,
  +u: Nat, +p_ar: U32, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(),
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, Sm.SimWorld.ss(sw))) == True{} : Bool},
  +hbel: {Ft.Below(fs, Sm.SimWorld.w(sw)) == True{} : Bool},
  +hw: {Nat.is_le(Sm.SimWorld.w(sw), Nt.Fun.limit()) == True{} : Bool},
  +eb: {Nat.is_eq(k0, Sa.Len(us)) == True{} : Bool},
  +ep_ar: {Sa.Len(us) == U32.to_nat(p_ar) : Nat},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +efind: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, k0, c}} : Maybe<&2, Nt.Fun>},
  +hin: {Nt.Fun.is_in(fs, Nt.Fn.rt{u}, k0) == True{} : Bool},
  +here: Wl.Here(Nt.Fun{Nt.Fn.rt{u}, k0, c}, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +wo: Wl.World(fs, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +md: Nu.Made(Sm.SimWorld.n(sw)),
  +row: Ie.Row(Sm.SimWorld.n(sw), us, xs),
  +gb: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl, mem, s),
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hreg_fit: Op.LocalsFit(0, Ie.Values(xs), 8),
  +hreg: Ca.RegArgs(rs0, 0, Ie.Values(xs)),
  +hargs_t: Xs.AllTyped(Ie.Values(xs), True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, Do.Store(o, gl, mem, s)>,
  slot_p: Sigma<&2, &2, Nt.Ins, c2 => {Sl.At(Sm.SimWorld.ss(sw), u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, k0, c2}}} : Maybe<&2, Sl.Slot>}>) ->
  Dp.DirectOut(Nt.Ins.run(k, c, us, s, fs), k, Wl.Most(1n+k, fs, Sm.SimWorld.n(sw)), sw, o, e0, rs0, xb0, bits0):
  (+hca, _) = here
  (+efunc, _) = hca
  (+c2, +hat2) = slot_p
  +ss = Sm.SimWorld.ss(sw)
  +n = Sm.SimWorld.n(sw)
  +w = Sm.SimWorld.w(sw)
  +a = Sm.SimWorld.a(sw)
  +r = Sm.SimWorld.r(sw)
  +ns = Sm.SimWorld.ns(sw)
  +d: Nt.Fun = Nt.Fun{Nt.Fn.rt{u}, k0, c}
  +ty = Em.Type.words(k0)
  +ls = F.Locals.types(Wl.Body.ls(Em.Fun.put(d)))
  +body = C.As.code(Wl.Code(d, n), Nil{})
  +reg_vs = Ie.Values(xs)
  +q = Co.Cost(Wl.Code(d, n), Wl.Most(k, fs, n))
  +ek: {k0 == Sa.Len(us) : Nat} = K.eq.nat(k0, Sa.Len(us), eb)
  +ek_ar: {k0 == U32.to_nat(p_ar) : Nat} = Equal.trans(Nat, k0, Sa.Len(us), U32.to_nat(p_ar), ek, ep_ar)
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat} =
    Equal.trans(Nat, List.length(&2, Sx.Wasm.Value, reg_vs), Sa.Len(us), U32.to_nat(p_ar),
      Ie.row.len(us, xs, n, row), ep_ar)
  +hlt_nf: {U32.is_lt(U32.from_nat(u), Sm.SimWorld.nf(sw)) == True{} : Bool} =
    Stb.rt_slot.lt_nf(ss, u, Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, k0, c2}}, hfit, hat2)
  +ht_sig0 = Stb.rt_slot.sig(ss, n, w, a, r, ns, fs, u, k0, c2, hfit, hbel, hw, hin, hat2)
  +ht_sig: {V.Cn.sig(Sm.SimWorld.cn(sw), U32.from_nat(u)) == Some{It.Ty{U32.to_nat(p_ar), True{}}} : Maybe<&2, It.Ty>} =
    (%ek_ar : {V.Cn.sig(Sm.SimWorld.cn(sw), U32.from_nat(u)) == Some{It.Ty{_, True{}}} : Maybe<&2, It.Ty>}; ht_sig0)
  +hdoes_q = Cs.calls(k, Sm.SimWorld.fx(sw), o, n, fs, ds, wo, md)(Nt.Fn.rt{u}, k0, c, us, xs, s, gl, mem, Nil{}, List.replicate(Nat, q, 16n), here, row, Equal.sym(Nat, k0, Sa.Len(us), ek), gb, rt_depth.le_frames(u, ds))
  +hdoes_k = Cs.calls(k, Sm.SimWorld.fx(sw), o, n, fs, ds, wo, md)(Nt.Fn.rt{u}, k0, c, us, xs, s, gl, mem, Nil{}, List.replicate(Nat, k, 16n), here, row, Equal.sym(Nat, k0, Sa.Len(us), ek), gb, rt_depth.le_frames(u, ds))
  +do_q = Dp.direct_call.go(Nt.Ins.run(k, c, us, s, fs), k, q, sw, o, e0, rs0, xb0, bits0, Do.Store(o, gl, mem, s), ty, ls, body, reg_vs, hdoes_q, hdoes_k,
    +f_vm => Sm.sim.call_export(sw, f_vm, e0, rs0, xb0, bits0, Do.Store(o, gl, mem, s), U32.from_nat(u), p_ar, Sx.Wasm.Func{ty, ls, body}, reg_vs,
      rsp_top, rbp_top, True{}, hlt_nf, hp_le8, efunc, ht_sig, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
      hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hargs_len, hreg_fit, hreg, hargs_t, hc_call, senv0))
  direct_out.widen(Nt.Ins.run(k, c, us, s, fs), k, q, Wl.Most(1n+k, fs, n), sw, o, e0, rs0, xb0, bits0,
    Wl.cost(fs, Nt.Fn.rt{u}, d, n, Wl.Most(k, fs, n), efind), do_q)

def direct_rt_call.at(+sw: Sm.SimWorld, +k: Nat, +o: Ms.Out, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two,
  +u: Nat, +p_ar: U32, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(),
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +eb: {Nat.is_eq(k0, Sa.Len(us)) == True{} : Bool},
  +ep_ar: {Sa.Len(us) == U32.to_nat(p_ar) : Nat},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +efind: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, k0, c}} : Maybe<&2, Nt.Fun>},
  +here: Wl.Here(Nt.Fun{Nt.Fn.rt{u}, k0, c}, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +wo: Wl.World(fs, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +md: Nu.Made(Sm.SimWorld.n(sw)),
  +row: Ie.Row(Sm.SimWorld.n(sw), us, xs),
  +gb: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl, mem, s),
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hreg_fit: Op.LocalsFit(0, Ie.Values(xs), 8),
  +hreg: Ca.RegArgs(rs0, 0, Ie.Values(xs)),
  +hargs_t: Xs.AllTyped(Ie.Values(xs), True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, Do.Store(o, gl, mem, s)>) ->
  Dp.DirectOut(Nt.Ins.run(k, c, us, s, fs), k, Wl.Most(1n+k, fs, Sm.SimWorld.n(sw)), sw, o, e0, rs0, xb0, bits0):
  (_, (+hpl, (_, (_, (_, (+hfit, (+hbel, (+hw, _)))))))) = hgood
  +hin = fun_in.of_find(fs, Nt.Fn.rt{u}, Nt.Fn.rt{u}, k0, c, efind)
  direct_rt_call.at.go(sw, k, o, fs, ds, e0, rs0, xb0, bits0, s, gl, mem, u, p_ar, k0, c, us, xs, rsp_top, rbp_top,
    hfit, hbel, hw, eb, ep_ar, hp_le8, efind, hin, here, wo, md, row, gb, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
    hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hreg_fit, hreg, hargs_t, hc_call, senv0,
    Stb.rt_slot.at(Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), fs, u, k0, hpl, hin))

def direct_rt_call.if(b: Bool, +f: Nt.Fn, +k0: Nat, +c: Nt.Ins,
  +sw: Sm.SimWorld, +k: Nat, +o: Ms.Out, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two,
  +u: Nat, +p_ar: U32, +us: Sa.Wds(), +xs: Pc.Els(),
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +eb: {Nat.is_eq(k0, Sa.Len(us)) == b : Bool},
  +ep_ar: {Sa.Len(us) == U32.to_nat(p_ar) : Nat},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +efind: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>},
  +hfw_pair: K.P2({f == Nt.Fn.rt{u} : Nt.Fn}, Wl.Here(Nt.Fun{f, k0, c}, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds)),
  +wo: Wl.World(fs, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +md: Nu.Made(Sm.SimWorld.n(sw)),
  +row: Ie.Row(Sm.SimWorld.n(sw), us, xs),
  +gb: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl, mem, s),
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hreg_fit: Op.LocalsFit(0, Ie.Values(xs), 8),
  +hreg: Ca.RegArgs(rs0, 0, Ie.Values(xs)),
  +hargs_t: Xs.AllTyped(Ie.Values(xs), True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, Do.Store(o, gl, mem, s)>) ->
  Dp.DirectOut(Nt.Res.code(Nt.Fun.code.if(b, c), c0 => Nt.Ins.run(k, c0, us, s, fs)), k, Wl.Most(1n+k, fs, Sm.SimWorld.n(sw)), sw, o, e0, rs0, xb0, bits0):
  match b eb:
    case False{} _: Unit{}
    case True{} ebt:
      (+ef, +here0) = hfw_pair
      direct_rt_call.at(sw, k, o, fs, ds, e0, rs0, xb0, bits0, s, gl, mem, u, p_ar, k0, c, us, xs, rsp_top, rbp_top,
        hgood, ebt, ep_ar, hp_le8,
        (%ef : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{_, k0, c}} : Maybe<&2, Nt.Fun>}; efind),
        (%ef : Wl.Here(Nt.Fun{_, k0, c}, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds); here0),
        wo, md, row, gb, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
        hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hreg_fit, hreg, hargs_t, hc_call, senv0)

def direct_rt_call.of(m: Maybe<&2, Nt.Fun>,
  +sw: Sm.SimWorld, +k: Nat, +o: Ms.Out, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two,
  +u: Nat, +p_ar: U32, +us: Sa.Wds(), +xs: Pc.Els(),
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +em: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == m : Maybe<&2, Nt.Fun>},
  +ep_ar: {Sa.Len(us) == U32.to_nat(p_ar) : Nat},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +wo: Wl.World(fs, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +md: Nu.Made(Sm.SimWorld.n(sw)),
  +row: Ie.Row(Sm.SimWorld.n(sw), us, xs),
  +gb: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl, mem, s),
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hreg_fit: Op.LocalsFit(0, Ie.Values(xs), 8),
  +hreg: Ca.RegArgs(rs0, 0, Ie.Values(xs)),
  +hargs_t: Xs.AllTyped(Ie.Values(xs), True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, Do.Store(o, gl, mem, s)>) ->
  Dp.DirectOut(Nt.Res.code(Nt.Fun.code(m, Sa.Len(us)), c0 => Nt.Ins.run(k, c0, us, s, fs)), k, Wl.Most(1n+k, fs, Sm.SimWorld.n(sw)), sw, o, e0, rs0, xb0, bits0):
  match m em:
    case None{} _: Unit{}
    case Some{Nt.Fun{+f, +k0, +c}} em1:
      direct_rt_call.if(Nat.is_eq(k0, Sa.Len(us)), f, k0, c, sw, k, o, fs, ds, e0, rs0, xb0, bits0, s, gl, mem, u, p_ar, us, xs, rsp_top, rbp_top,
        hgood, {==}, ep_ar, hp_le8, em1, Wl.find(fs, Nt.Fn.rt{u}, Nt.Fun{f, k0, c}, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds, wo, em1),
        wo, md, row, gb, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
        hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hreg_fit, hreg, hargs_t, hc_call, senv0)

def direct_rt_call(+sw: Sm.SimWorld, +k: Nat, +o: Ms.Out, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +s: Nt.State, +gl: Pc.Values(), +mem: Ms.Two,
  +u: Nat, +p_ar: U32, +us: Sa.Wds(), +xs: Pc.Els(),
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +ep_ar: {Sa.Len(us) == U32.to_nat(p_ar) : Nat},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +wo: Wl.World(fs, Sm.SimWorld.fx(sw), o, Sm.SimWorld.n(sw), fs, ds),
  +md: Nu.Made(Sm.SimWorld.n(sw)),
  +row: Ie.Row(Sm.SimWorld.n(sw), us, xs),
  +gb: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl, mem, s),
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hreg_fit: Op.LocalsFit(0, Ie.Values(xs), 8),
  +hreg: Ca.RegArgs(rs0, 0, Ie.Values(xs)),
  +hargs_t: Xs.AllTyped(Ie.Values(xs), True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, Do.Store(o, gl, mem, s)>) ->
  Dp.DirectOut(Tc.Native(k, u, us, s, fs), k, Wl.Most(1n+k, fs, Sm.SimWorld.n(sw)), sw, o, e0, rs0, xb0, bits0):
  direct_rt_call.of(Nt.Fun.find(fs, Nt.Fn.rt{u}), sw, k, o, fs, ds, e0, rs0, xb0, bits0, s, gl, mem, u, p_ar, us, xs, rsp_top, rbp_top,
    hgood, {==}, ep_ar, hp_le8, wo, md, row, gb, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
    hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hreg_fit, hreg, hargs_t, hc_call, senv0)

# Clean named datatype for Law 3 (SubsetCallRes)
type SubsetCallRes<+sw: Sm.SimWorld, +f_vm: Nat, +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>> is Data:
  SubsetCallRes.oos{
    k_x: Nat, s_pre: XE.State,
    hst: XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    hoos: {XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step}}
  SubsetCallRes.trap{
    k_x: Nat, s_pre: XE.State,
    hst: XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
    htrap: {XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step}}
  SubsetCallRes.not_done{
    k_x: Nat, s_end: XE.State,
    hst: XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), s_end),
    hlo: {Nat.is_le(f_vm, k_x) == True{} : Bool}}
  SubsetCallRes.done{
    k_x: Nat, v_ret: Sx.Wasm.Value, e_end: Mc.Env, rs_end: XE.Regs, xb_end: XM.Bytes, bits_end: List<&2, Bool>, ws_end: Ex.Wasm.Store,
    hst: XSt.Steps(k_x, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end)),
    er0: {XE.Regs.get(rs_end, 0) == St.Val64(v_ret) : Word(64n)},
    erip: {XE.Regs.rip(rs_end) == Sm.SimWorld.rip_top(sw) : Word(64n)},
    hpin: Iv.PinnedRegs(rs_end, Sm.SimWorld.rsp_top(sw), Sm.SimWorld.rbp_top(sw)),
    edep: {Mc.Env.depth(e_end) == 0n : Nat},
    senv: Sm.SimEnv<sw, e_end, xb_end, ws_end>}

def subset_rt_call.of(+sw: Sm.SimWorld, +f_vm: Nat, +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>,
  +ws0: Ex.Wasm.Store, +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>,
  so: Stb.SubsetOut(sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs)) ->
  SubsetCallRes<sw, f_vm, e0, rs0, xb0, bits0>:
  match so:
    case Inl{(+k_x, (+s_pre, (hst, (hoos, _))))}:
      SubsetCallRes.oos{k_x, s_pre, hst, hoos}
    case Inr{Inl{(+k_x, (+s_pre, (hst, htrap)))}}:
      SubsetCallRes.trap{k_x, s_pre, hst, htrap}
    case Inr{Inr{Inl{(+k_x, (+s_end, (hst, hlo)))}}}:
      SubsetCallRes.not_done{k_x, s_end, hst, hlo}
    case Inr{Inr{Inr{(+k_x, (+v_ret, (+e_end, (+rs_end, (+xb_end, (+bits_end, (+ws_end, (hst, (er0, (erip, (hpin, (edep, senv))))))))))))}}}:
      SubsetCallRes.done{k_x, v_ret, e_end, rs_end, xb_end, bits_end, ws_end, hst, er0, erip, hpin, edep, senv}

def subset_rt_call.go(+sw: Sm.SimWorld, +f_vm: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +u: Nat, +p_ar: U32, +reg_vs: List<&2, Sx.Wasm.Value>,
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +hval: Fi.Valid(fs, ds),
  +hin: {Nt.Fun.is_in(fs, Nt.Fn.rt{u}, U32.to_nat(p_ar)) == True{} : Bool},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat},
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hreg: Ca.RegArgs(rs0, 0, reg_vs),
  +hargs_t: Xs.AllTyped(reg_vs, True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, ws0>,
  slot_p: Sigma<&2, &2, Nt.Ins, c => {Sl.At(Sm.SimWorld.ss(sw), u) == Some{Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, U32.to_nat(p_ar), c}}} : Maybe<&2, Sl.Slot>}>) ->
  SubsetCallRes<sw, f_vm, e0, rs0, xb0, bits0>:
  (_, (_, (_, (_, (_, (+hfit, (+hbel, (+hw, _)))))))) = hgood
  (+c, +hat) = slot_p
  +ss = Sm.SimWorld.ss(sw)
  +n = Sm.SimWorld.n(sw)
  +w = Sm.SimWorld.w(sw)
  +a = Sm.SimWorld.a(sw)
  +r = Sm.SimWorld.r(sw)
  +ns = Sm.SimWorld.ns(sw)
  +fx = Sm.SimWorld.fx(sw)
  +func = F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{Nt.Fn.rt{u}, U32.to_nat(p_ar), c}), n))
  +hlt_nf = Stb.rt_slot.lt_nf(ss, u, Sl.Slot.fun{Nt.Fun{Nt.Fn.rt{u}, U32.to_nat(p_ar), c}}, hfit, hat)
  +efunc = Stb.rt_slot.func_at(ss, n, fx, u, U32.to_nat(p_ar), c, hfit, Sm.SimWorld.efx_funcs(sw), hat)
  +ht_sig = Stb.rt_slot.sig(ss, n, w, a, r, ns, fs, u, U32.to_nat(p_ar), c, hfit, hbel, hw, hin, hat)
  +hdu14 = Stb.rt_slot.depth_le14(ss, ds, u, U32.to_nat(p_ar), c, hfit, hat)
  +exp = Sm.sim.call_export(sw, f_vm, e0, rs0, xb0, bits0, ws0, U32.from_nat(u), p_ar, func, reg_vs,
    rsp_top, rbp_top, True{}, hlt_nf, hp_le8, efunc, ht_sig, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
    hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hargs_len, hreg_fit, hreg, hargs_t, hc_call, senv0)
  subset_rt_call.of(sw, f_vm, e0, rs0, xb0, bits0, ws0, func, reg_vs,
    Stb.subset_out.of_export(sw, f_vm, e0, rs0, xb0, bits0, ws0, fs, ds, U32.from_nat(u), func, reg_vs, hgood, hval, efunc, hdu14, exp))

def subset_rt_call(+sw: Sm.SimWorld, +f_vm: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +u: Nat, +p_ar: U32, +reg_vs: List<&2, Sx.Wasm.Value>,
  +rsp_top: Word(64n), +rbp_top: Word(64n),
  +hgood: Sl.Good(Sl.Linked{Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), Sm.SimWorld.w(sw), Sm.SimWorld.a(sw), Sm.SimWorld.r(sw), Sm.SimWorld.ns(sw)}, fs),
  +hval: Fi.Valid(fs, ds),
  +hin: {Nt.Fun.is_in(fs, Nt.Fn.rt{u}, U32.to_nat(p_ar)) == True{} : Bool},
  +hp_le8: {U32.is_le(p_ar, 8) == True{} : Bool},
  +er11: {XE.Regs.get(rs0, 11) == H.W64(0, U32.shln(U32.from_nat(u), 4n)) : Word(64n)},
  +hpin0: Iv.PinnedRegs(rs0, rsp_top, rbp_top),
  +erbp_top: {rbp_top == Sm.SimWorld.rbp_top(sw) : Word(64n)},
  +ersp_top: {rsp_top == Sm.SimWorld.rsp_top(sw) : Word(64n)},
  +erip_top: {Word.add(64n, XE.Regs.rip(rs0), XW.U64.from_nat(4n)) == Sm.SimWorld.rip_top(sw) : Word(64n)},
  +ebound_top: {Word.sub(64n, rsp_top, XW.U64.from_nat(8n)) == Sm.SimWorld.bound_top(sw) : Word(64n)},
  +etw_top: {True{} == Sm.SimWorld.tw_top(sw) : Bool},
  +edepth0: {Mc.Env.depth(e0) == 0n : Nat},
  +hal_top: St.Aligned8(rsp_top),
  +hhi_top: {U32.is_ge(St.Hi(rsp_top), 28681) == True{} : Bool},
  +hle_top: {XW.U64.le_u(rsp_top, XEl.Stack.rsp()) == True{} : Bool},
  +hhi_rsp1: {U32.is_ge(St.Hi(Word.sub(64n, rsp_top, XW.U64.from_nat(8n))), 28681) == True{} : Bool},
  +hhi_rbp1: {U32.is_ge(St.Hi(Word.sub(64n, Word.sub(64n, rsp_top, XW.U64.from_nat(8n)), XW.U64.from_nat(8n))), 32766) == True{} : Bool},
  +hargs_len: {List.length(&2, Sx.Wasm.Value, reg_vs) == U32.to_nat(p_ar) : Nat},
  +hreg_fit: Op.LocalsFit(0, reg_vs, 8),
  +hreg: Ca.RegArgs(rs0, 0, reg_vs),
  +hargs_t: Xs.AllTyped(reg_vs, True{}),
  +hc_call: Mc.CodeSpan([Sd.Byte.from_u32(67), Sd.Byte.from_u32(255), Sd.Byte.from_u32(20), Sd.Byte.from_u32(30)],
    Sm.SimWorld.bss(sw), Sm.SimWorld.lo(sw), Sm.SimWorld.hi(sw), Sm.SimWorld.m0(sw), XE.Regs.rip(rs0)),
  +senv0: Sm.SimEnv<sw, e0, xb0, ws0>) ->
  SubsetCallRes<sw, f_vm, e0, rs0, xb0, bits0>:
  (_, (+hpl, _)) = hgood
  subset_rt_call.go(sw, f_vm, fs, ds, e0, rs0, xb0, bits0, ws0, u, p_ar, reg_vs, rsp_top, rbp_top,
    hgood, hval, hin, hp_le8, er11, hpin0, erbp_top, ersp_top, erip_top, ebound_top, etw_top, edepth0,
    hal_top, hhi_top, hle_top, hhi_rsp1, hhi_rbp1, hargs_len, hreg_fit, hreg, hargs_t, hc_call, senv0,
    Stb.rt_slot.at(Sm.SimWorld.ss(sw), Sm.SimWorld.n(sw), fs, u, U32.to_nat(p_ar), hpl, hin))

# ---------------------------------------------------------------------------
# 3a. Bridge lemmas: read_output_slot and write_input_mem
# ---------------------------------------------------------------------------

def mems_hd_pages(m: WmM.Wasm.Mem) -> Word(64n):
  match m:
    case WmM.Wasm.Mem{_, p, _, _}: p

def mems_hd_bytes(m: WmM.Wasm.Mem) -> WmM.Wasm.Bytes:
  match m:
    case WmM.Wasm.Mem{_, _, _, b}: b

def list_hd_mem(ms: List<&2, WmM.Wasm.Mem>) -> WmM.Wasm.Mem:
  match ms:
    case Con{m, _}: m
    case Nil{}: WmM.Wasm.Mem{False{}, XW.U64.zero(), None{}, WmM.Wasm.Bytes.zero{}}

def store_mems_hd0(o: Ms.Out, +gl: Pc.Values(), +p: Nat, +mem: Ms.Two, +oks: List<&2, Bool>) ->
  {list_hd_mem(Ex.Wasm.Store.mems(Ms.St(o, gl, p, mem, oks))) == A.Pages(p, Ms.Two.b(mem)) : WmM.Wasm.Mem}:
  match o:
    case Ms.Out{_, _, _, _, _}: {==}

def store_rel_p0_wb0(+e: Mc.Env, +xb: XM.Bytes, +o: Ms.Out, +gl: Pc.Values(), +p: Nat, +mem: Ms.Two, +oks: List<&2, Bool>,
  +p0: U32, +wb0: WmM.Wasm.Bytes, +p1: U32, +wb1: WmM.Wasm.Bytes,
  +few: A.Few(p),
  +em: {Ex.Wasm.Store.mems(Ms.St(o, gl, p, mem, oks)) == [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}] : List<&2, WmM.Wasm.Mem>}) ->
  K.P2({p == U32.to_nat(p0) : Nat}, {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes}):
  +ehm: {A.Pages(p, Ms.Two.b(mem)) == WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0} : WmM.Wasm.Mem} =
    Equal.trans(WmM.Wasm.Mem, A.Pages(p, Ms.Two.b(mem)), list_hd_mem(Ex.Wasm.Store.mems(Ms.St(o, gl, p, mem, oks))), WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0},
      Equal.sym(WmM.Wasm.Mem, list_hd_mem(Ex.Wasm.Store.mems(Ms.St(o, gl, p, mem, oks))), A.Pages(p, Ms.Two.b(mem)), store_mems_hd0(o, gl, p, mem, oks)),
      Equal.cong(List<&2, WmM.Wasm.Mem>, WmM.Wasm.Mem, z => list_hd_mem(z), Ex.Wasm.Store.mems(Ms.St(o, gl, p, mem, oks)),
        [WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, WmM.Wasm.Mem{False{}, H.W64(0, p1), None{}, wb1}], em))
  +epw: {N.from(64n, p) == H.W64(0, p0) : Word(64n)} =
    Equal.cong(WmM.Wasm.Mem, Word(64n), z => mems_hd_pages(z), A.Pages(p, Ms.Two.b(mem)), WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, ehm)
  +ewb: {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes} =
    Equal.cong(WmM.Wasm.Mem, WmM.Wasm.Bytes, z => mems_hd_bytes(z), A.Pages(p, Ms.Two.b(mem)), WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, wb0}, ehm)
  +hfp64: {N.fits(64n, p) == True{} : Bool} =
    N.fits.more(32n, 32n, p, N.fits.le(32n, p, U32.to_nat(65536), A.few.le(p, few), A.fits.u32(65536)))
  +epn: {p == U32.to_nat(p0) : Nat} =
    Equal.trans(Nat, p, N.to(64n, N.from(64n, p)), U32.to_nat(p0),
      Equal.sym(Nat, N.to(64n, N.from(64n, p)), p, N.fits.eq(64n, p, hfp64)),
      Equal.trans(Nat, N.to(64n, N.from(64n, p)), N.to(64n, H.W64(0, p0)), U32.to_nat(p0),
        Equal.cong(Word(64n), Nat, z => N.to(64n, z), N.from(64n, p), H.W64(0, p0), epw), Sb.w64_to_nat.zero_hi(p0)))
  (epn, ewb)

type ReadOutRes<+e: Mc.Env, +xb: XM.Bytes, +bs: Bs()> is Data:
  ReadOutRes{
    out_ptr: U32, out_len: U32, p0: U32,
    ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
    h0g: {U32.is_ge(p0, 1) == True{} : Bool},
    h0l: {U32.is_le(p0, 65536) == True{} : Bool},
    hld0: {XM.Mem.load_u32(Mc.Env.mem(e, xb), St.Heap.va()) == Some{H.bits(out_ptr)} : Maybe<&2, Word(32n)>},
    hld4: {XM.Mem.load_u32(Mc.Env.mem(e, xb), H.W64(512, 4)) == Some{H.bits(out_len)} : Maybe<&2, Word(32n)>},
    hcan: {PayCan(e, out_ptr, out_len) == True{} : Bool},
    epay: {PayBytes(xb, out_ptr, out_len) == bs : Bs()}}

def pay_can_of_room(e: Mc.Env, +p0: U32, +out_ptr: U32, +out_len: U32,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hrm: {Nat.is_le(Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool}) ->
  {PayCan(e, out_ptr, out_len) == True{} : Bool}:
  match e ep0 hcode:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0w, +p1w, _, _, _, _, _, _, _, _} ep00 hco0:
      %Equal.sym(Word(64n), p0w, H.W64(0, p0), ep00) : {XM.Vmas.can(XMm.Vmas.of(batch, _, p1w, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}) == True{} : Bool}
      Equal.trans(Bool,
        XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1w, bss, lo, hi), H.W64(512, out_ptr), H.W64(0, out_len), True{}, False{}, False{}),
        WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, out_ptr)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, out_len)), True{},
        Stb.heap_vma.can(batch, p0, p1w, bss, lo, hi, out_ptr, out_len, True{}, False{}, h0g, h0l, hco0),
        Stb.mem_fits.of_le(p0, out_ptr, out_len, hrm))

def pay_bytes_eq_read(k: Nat, +e: Mc.Env, +xb: XM.Bytes, +wb0: WmM.Wasm.Bytes, +p0: U32, +a: Nat, +out_ptr: U32, +out_len: U32, +bs: Bs(),
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0),
  +eptr: {out_ptr == U.U(Q.times2(3n, a)) : U32},
  +elen_nat: {U32.to_nat(out_len) == k : Nat},
  +hcan: {PayCan(e, out_ptr, out_len) == True{} : Bool},
  +eb: {Hs.Read(k, Q.times2(3n, a), wb0) == bs : Bs()}) ->
  {PayBytes(xb, out_ptr, out_len) == bs : Bs()}:
  match k elen_nat eb:
    case 0n e0 eb0:
      %Equal.sym(Nat, U32.to_nat(out_len), 0n, e0) : {XM.Bytes.read_list(_, xb, H.W64(512, out_ptr)) == bs : Bs()}
      eb0
    case 1n+(+kp) ek eb1:
      +hpos: {Nat.is_lt(0n, U32.to_nat(out_len)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(out_len), 1n+kp, ek) : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      +hfit0 = heap_can_to_fits32(e, p0, out_ptr, out_len, ep0, h0g, h0l, hcode, hpos, hcan)
      +hfit: {N.fits(32n, Nat.add(U32.to_nat(out_ptr), kp)) == True{} : Bool} =
        (%K.sub.zero(kp) : {N.fits(32n, Nat.add(U32.to_nat(out_ptr), _)) == True{} : Bool};
         %ek : {N.fits(32n, Nat.add(U32.to_nat(out_ptr), Nat.sub(_, 1n))) == True{} : Bool}; hfit0)
      %Equal.sym(Nat, U32.to_nat(out_len), 1n+kp, ek) : {XM.Bytes.read_list(_, xb, H.W64(512, out_ptr)) == bs : Bs()}
      Equal.trans(Bs(), XM.Bytes.read_list(1n+kp, xb, H.W64(512, out_ptr)), Ex.Wasm.read.bytes(1n+kp, wb0, out_ptr), bs,
        Stb.read_list.heap_ne(kp, xb, wb0, out_ptr, mb0, hfit),
        (%Equal.sym(U32, out_ptr, U.U(Q.times2(3n, a)), eptr) : {Ex.Wasm.read.bytes(1n+kp, wb0, _) == bs : Bs()};
         Equal.trans(Bs(), Ex.Wasm.read.bytes(1n+kp, wb0, U.U(Q.times2(3n, a))), Hs.Read(1n+kp, Q.times2(3n, a), wb0), bs,
           Hs.read(1n+kp, Q.times2(3n, a), wb0), eb1)))

def read_output_slot.word0(g: Nt.Wd, +e: Mc.Env, +xb: XM.Bytes, +p0: U32, +wb0: WmM.Wasm.Bytes,
  +m: Sa.Wds(), +p: Nat, +n: Nu.Nums, +bs: Bs(),
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +mb0: St.MemBytes(xb, 512, wb0),
  +ep_nat: {p == U32.to_nat(p0) : Nat},
  +hmems: Sa.Mems(m, 0n, wb0, n),
  +iv: Re.Is(n, g, H.hi(A.Mem.word(0n, wb0)), H.lo(A.Mem.word(0n, wb0))),
  +eread: {Nt.Mem.read(m, p, g) == Some{bs} : Maybe<&2, Bs()>}) ->
  ReadOutRes<e, xb, bs>:
  match g iv eread:
    case Nt.Wd.ptr{_, _, _} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.ctor{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.odd{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.lab{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.rfl{} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.opq{} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.nil{} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.nat{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.word{_, _} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.u32{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.fun{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.exp{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.none{} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.hdr{_, _} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.fwd{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.adr{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.num{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.raw{_} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.flat{_, _} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.arr{_, _, _} _ er: K.none.some(Bs(), ReadOutRes<e, xb, bs>, bs, er)
    case Nt.Wd.slot{+a, +k} iv0 er:
      ((+fi, _), (+e1, +e2)) = iv0
      +out_ptr = H.lo(A.Mem.word(0n, wb0))
      +out_len = H.hi(A.Mem.word(0n, wb0))
      +q = Tg.read.if(Nt.Mem.has_bytes(a, k, p), Nt.Mem.bytes(k, 0n, a, m, p), bs, er)
      +has = K.p2.fst({Nt.Mem.has_bytes(a, k, p) == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Bs()>}, q)
      +eb_m = K.p2.snd({Nt.Mem.has_bytes(a, k, p) == True{} : Bool}, {Nt.Mem.bytes(k, 0n, a, m, p) == Some{bs} : Maybe<&2, Bs()>}, q)
      +ha: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool} = Tg.has.fits(a, k, p, has)
      +hk: {N.fits(32n, k) == True{} : Bool} = Lm.fits(k, K.and.r(Nt.Nat.fits8(a), Nt.Nat.fits(k), Re.fit.if(Nt.Nat.fits8(a) && Nt.Nat.fits(k), Nt.Wd.slot{a, k}, Nt.Wd.slot{a, k}, fi)))
      +ea: {out_ptr == U.U(Q.times2(3n, a)) : U32} = Equal.trans(U32, out_ptr, Re.Lw(n, Nt.Wd.slot{a, k}), U.U(Q.times2(3n, a)), e2, Ps.eight(a, ha))
      +eptr_nat: {U32.to_nat(out_ptr) == Q.times2(3n, a) : Nat} =
        Equal.trans(Nat, U32.to_nat(out_ptr), U32.to_nat(U.U(Q.times2(3n, a))), Q.times2(3n, a),
          Equal.cong(U32, Nat, z => U32.to_nat(z), out_ptr, U.U(Q.times2(3n, a)), ea), I.to.from(Q.times2(3n, a), ha))
      +elen_nat: {U32.to_nat(out_len) == k : Nat} =
        Equal.trans(Nat, U32.to_nat(out_len), U32.to_nat(U.U(k)), k,
          Equal.cong(U32, Nat, z => U32.to_nat(z), out_len, U.U(k), e1), I.to.from(k, hk))
      +hrm0: {Nat.is_le(Nat.add(Q.times2(3n, a), k), Q.times2(16n, p)) == True{} : Bool} = Tg.room(a, k, p, Tg.has.room(a, k, p, has))
      +hrm: {Nat.is_le(Nat.add(U32.to_nat(out_ptr), U32.to_nat(out_len)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(out_ptr), Q.times2(3n, a), eptr_nat) : {Nat.is_le(Nat.add(_, U32.to_nat(out_len)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(out_len), k, elen_nat) : {Nat.is_le(Nat.add(Q.times2(3n, a), _), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool};
         %ep_nat : {Nat.is_le(Nat.add(Q.times2(3n, a), k), Q.times2(16n, _)) == True{} : Bool}; hrm0)
      +hcan = pay_can_of_room(e, p0, out_ptr, out_len, ep0, h0g, h0l, hcode, hrm)
      +hld0 = Stb.heap_load_u32_0(e, xb, p0, wb0, ep0, h0g, h0l, hcode, mb0)
      +hld4 = Stb.heap_load_u32_4(e, xb, p0, wb0, ep0, h0g, h0l, hcode, mb0)
      +epay = pay_bytes_eq_read(k, e, xb, wb0, p0, a, out_ptr, out_len, bs, ep0, h0g, h0l, hcode, mb0, ea, elen_nat, hcan,
        Tg.bytes(k, 0n, a, m, p, wb0, n, bs, hmems, eb_m))
      ReadOutRes{out_ptr, out_len, p0, ep0, h0g, h0l, hld0, hld4, hcan, epay}

def read_output_slot(+e: Mc.Env, +xb: XM.Bytes, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two,
  +nf: U32, +tab: Ex.Wasm.Tab, +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +oks: List<&2, Bool>, +bs: Bs(),
  +hgl: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, oks}),
  +hsr: Wd.StoreRel(e, xb, Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), nf, XW.U64.from_nat(2n), tab),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +eread: {Nt.State.read(Nt.State{m, gs, p, max, oks}) == Some{bs} : Maybe<&2, Bs()>}) ->
  ReadOutRes<e, xb, bs>:
  (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0, (_, (+h0g, (+h0l, (_, (_, (+mb0, _)))))))))))) = hsr
  +few = Tu.glob.few(fx, n, gl, mem, m, gs, p, max, oks, hgl)
  +pp0 = store_rel_p0_wb0(e, xb, o, gl, p, mem, oks, p0, wb0, p1, wb1, few, em)
  +ep_nat = K.p2.fst({p == U32.to_nat(p0) : Nat}, {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes}, pp0)
  +ewb = K.p2.snd({p == U32.to_nat(p0) : Nat}, {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes}, pp0)
  +hmems0 = K.p2.fst(Sa.Mems(m, 0n, Ms.Two.b(mem), n), Sa.InMem(m, 0n, p), Tu.glob.words(fx, n, gl, mem, m, gs, p, max, oks, hgl))
  +hmems: Sa.Mems(m, 0n, wb0, n) = (%ewb : Sa.Mems(m, 0n, _, n); hmems0)
  +iv = Sa.mems.get(m, 0n, 0n, wb0, n, hmems)
  read_output_slot.word0(Nt.Mem.get(m, 0n), e, xb, p0, wb0, m, p, n, bs, ep0, h0g, h0l, hcode, mb0, ep_nat, hmems, iv, eread)

# Bridge lemma for writing non-empty input bytes into Heap at H.W64(512, addr_lo)
type WriteInRes<+e: Mc.Env, +xb: XM.Bytes, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(),
  +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +oks: List<&2, Bool>,
  +c: Nat, +addr_lo: U32, +ku: U32, +inp: Bs()> is Data:
  WriteInRes{
    mem2: Ms.Two,
    hcan: {XM.Vmas.can(Mc.Env.vmas(e), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == True{} : Bool},
    hgl2: Do.Glob(fx, n, gl, mem2, Nt.State{Nt.Mem.put(Nt.Bytes.words(inp), m, c), gs, p, max, oks}),
    hsr2: Wd.StoreRel(e, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo)), Do.Store(o, gl, mem2, Nt.State{Nt.Mem.put(Nt.Bytes.words(inp), m, c), gs, p, max, oks}), nf, XW.U64.from_nat(2n), tab),
    hfw2: Wd.FnWorld(e, XM.Bytes.write_list(inp, xb, H.W64(512, addr_lo)), ss, n, w, a_idx, r_idx, ns)}

def write_can_of_room(e: Mc.Env, +p0: U32, +addr_lo: U32, +ku: U32,
  +ep0: {Ct.Env.p0(e) == H.W64(0, p0) : Word(64n)},
  +h0g: {U32.is_ge(p0, 1) == True{} : Bool}, +h0l: {U32.is_le(p0, 65536) == True{} : Bool},
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool},
  +hrm: {Nat.is_le(Nat.add(U32.to_nat(addr_lo), U32.to_nat(ku)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool}) ->
  {XM.Vmas.can(Mc.Env.vmas(e), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == True{} : Bool}:
  match e ep0 hcode:
    case Mc.Env{+bss, +lo, +hi, _, +batch, +p0w, +p1w, _, _, _, _, _, _, _, _} ep00 hco0:
      %Equal.sym(Word(64n), p0w, H.W64(0, p0), ep00) : {XM.Vmas.can(XMm.Vmas.of(batch, _, p1w, bss, lo, hi), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}) == True{} : Bool}
      Equal.trans(Bool,
        XM.Vmas.can(XMm.Vmas.of(batch, H.W64(0, p0), p1w, bss, lo, hi), H.W64(512, addr_lo), H.W64(0, ku), False{}, True{}, False{}),
        WmM.Wasm.Mem.fits(H.W64(0, p0), Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, addr_lo)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, ku)), True{},
        Stb.heap_vma.can(batch, p0, p1w, bss, lo, hi, addr_lo, ku, False{}, True{}, h0g, h0l, hco0),
        Stb.mem_fits.of_le(p0, addr_lo, ku, hrm))

def write_input_mem(inp: Bs(), +e: Mc.Env, +xb: XM.Bytes, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two,
  +nf: U32, +tab: Ex.Wasm.Tab, +ss: List<&2, Sl.Slot>, +w: Nat, +a_idx: Nat, +r_idx: Nat, +ns: Bs(),
  +m: Sa.Wds(), +gs: Sa.Wds(), +p: Nat, +max: Nat, +oks: List<&2, Bool>,
  +c: Nat, +addr_lo: U32, +ku: U32,
  +hne0: {U32.is_eq(ku, 0) == False{} : Bool},
  +eaddr: {addr_lo == U.U(Q.times2(3n, c)) : U32},
  +eku: {ku == U.U(List.length(&2, Word(8n), inp)) : U32},
  +hfit_k: {N.fits(32n, List.length(&2, Word(8n), inp)) == True{} : Bool},
  +hflat: {Nat.is_lt(Nt.Flat.at(), c) == True{} : Bool},
  +hhas: {Nt.Mem.has_bytes(c, List.length(&2, Word(8n), inp), p) == True{} : Bool},
  +hgl: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, p, max, oks}),
  +hsr: Wd.StoreRel(e, xb, Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), nf, XW.U64.from_nat(2n), tab),
  +hfw: Wd.FnWorld(e, xb, ss, n, w, a_idx, r_idx, ns),
  +hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(Mc.Env.hi(e), Mc.Env.lo(e)))), St.Data.va()) == True{} : Bool}) ->
  WriteInRes<e, xb, fx, o, n, gl, nf, tab, ss, w, a_idx, r_idx, ns, m, gs, p, max, oks, c, addr_lo, ku, inp>:
  match inp eku hfit_k hhas:
    case Nil{} eku0 _ _:
      K.ff(WriteInRes<e, xb, fx, o, n, gl, nf, tab, ss, w, a_idx, r_idx, ns, m, gs, p, max, oks, c, addr_lo, ku, Nil{}>,
        Equal.sym(Bool, True{}, False{}, (%eku0 : {U32.is_eq(_, 0) == False{} : Bool}; hne0)))
    case Con{+b, +rest} eku1 hfk1 hhas1:
      (+p0, (+p1, (+wb0, (+wb1, (+em, (+ep0, (+ep1, (+h0g, (+h0l, (+h1g, (+h1l, (+mb0, (+mb1, (+et, (+eg, (+hgl_s, (+hg_s, +hcs))))))))))))))))) = hsr
      +inp1: Bs() = Con{b, rest}
      +j = List.length(&2, Word(8n), inp1)
      +few = Tu.glob.few(fx, n, gl, mem, m, gs, p, max, oks, hgl)
      +pp0 = store_rel_p0_wb0(e, xb, o, gl, p, mem, oks, p0, wb0, p1, wb1, few, em)
      +ep_nat = K.p2.fst({p == U32.to_nat(p0) : Nat}, {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes}, pp0)
      +ewb = K.p2.snd({p == U32.to_nat(p0) : Nat}, {Ms.Two.b(mem) == wb0 : WmM.Wasm.Bytes}, pp0)
      +fc = Tg.has.fits(c, j, p, hhas1)
      +rw = Tg.has.room(c, j, p, hhas1)
      +hrm0 = Tg.room(c, j, p, rw)
      +eaddr_nat: {U32.to_nat(addr_lo) == Q.times2(3n, c) : Nat} =
        Equal.trans(Nat, U32.to_nat(addr_lo), U32.to_nat(U.U(Q.times2(3n, c))), Q.times2(3n, c),
          Equal.cong(U32, Nat, z => U32.to_nat(z), addr_lo, U.U(Q.times2(3n, c)), eaddr), I.to.from(Q.times2(3n, c), fc))
      +eku_nat: {U32.to_nat(ku) == j : Nat} =
        Equal.trans(Nat, U32.to_nat(ku), U32.to_nat(U.U(j)), j,
          Equal.cong(U32, Nat, z => U32.to_nat(z), ku, U.U(j), eku1), I.to.from(j, hfk1))
      +hrm: {Nat.is_le(Nat.add(U32.to_nat(addr_lo), U32.to_nat(ku)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(addr_lo), Q.times2(3n, c), eaddr_nat) : {Nat.is_le(Nat.add(_, U32.to_nat(ku)), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(ku), j, eku_nat) : {Nat.is_le(Nat.add(Q.times2(3n, c), _), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool};
         %ep_nat : {Nat.is_le(Nat.add(Q.times2(3n, c), j), Q.times2(16n, _)) == True{} : Bool}; hrm0)
      +hcan = write_can_of_room(e, p0, addr_lo, ku, ep0, h0g, h0l, hcode, hrm)
      +hp_le_216: {Nat.is_le(U32.to_nat(p0), Q.times2(16n, 1n)) == True{} : Bool} =
        (%A.most() : {Nat.is_le(U32.to_nat(p0), _) == True{} : Bool}; %Wd.u32.le.to_nat_eq(p0, 65536) : {_ == True{} : Bool}; h0l)
      +hfit_w0 = fits_of_le_16(16n, U32.to_nat(addr_lo), j, U32.to_nat(p0), {==},
        (%eku_nat : {Nat.is_le(Nat.add(U32.to_nat(addr_lo), _), Q.times2(16n, U32.to_nat(p0))) == True{} : Bool}; hrm), hp_le_216)
      +hfit_w: {N.fits(32n, Nat.add(U32.to_nat(addr_lo), List.length(&2, Word(8n), rest))) == True{} : Bool} =
        (%K.sub.zero(List.length(&2, Word(8n), rest)) :
          {N.fits(32n, Nat.add(U32.to_nat(addr_lo), _)) == True{} : Bool}; hfit_w0)
      +pw = Stb.write_list.heap_ne(rest, b, e, xb, Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), nf, XW.U64.from_nat(2n), tab,
        ss, n, w, a_idx, r_idx, ns, p0, p1, wb0, wb1, addr_lo, em, ep0, ep1, h0g, h0l, h1g, h1l, mb0, mb1, et, eg, hgl_s, hg_s, hcs, hfw, hfit_w)
      +wb_new = Hs.Write(inp1, Q.times2(3n, c), Ms.Two.b(mem))
      +mem2 = Ms.Two.with(mem, wb_new)
      +hgl2 = Tu.glob.with(fx, n, gl, mem, m, gs, p, max, oks, wb_new, Nt.Mem.put(Nt.Bytes.words(inp1), m, c), hgl,
        Tp.put(inp1, c, m, p, Ms.Two.b(mem), n, few, rw, Tu.glob.words(fx, n, gl, mem, m, gs, p, max, oks, hgl)),
        Tu.put.other(Nt.Bytes.words(inp1), m, c, Nt.Flat.at(), hflat))
      +ewb_eq: {Ex.Wasm.write.bytes(inp1, addr_lo, wb0) == wb_new : WmM.Wasm.Bytes} =
        (%Equal.sym(U32, addr_lo, U.U(Q.times2(3n, c)), eaddr) : {Ex.Wasm.write.bytes(inp1, _, wb0) == wb_new : WmM.Wasm.Bytes};
         %ewb : {Ex.Wasm.write.bytes(inp1, U.U(Q.times2(3n, c)), _) == wb_new : WmM.Wasm.Bytes};
         Hs.write(inp1, Q.times2(3n, c), Ms.Two.b(mem)))
      +ep_w: {H.W64(0, p0) == N.from(64n, p) : Word(64n)} =
        Equal.trans(Word(64n), H.W64(0, p0), N.from(64n, U32.to_nat(p0)), N.from(64n, p),
          Equal.sym(Word(64n), N.from(64n, U32.to_nat(p0)), H.W64(0, p0), u64_from_to_u32(p0)),
          Equal.cong(Nat, Word(64n), z => N.from(64n, z), U32.to_nat(p0), p, Equal.sym(Nat, p, U32.to_nat(p0), ep_nat)))
      +est_eq: {Ex.Wasm.Store.with_mem(Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(inp1, addr_lo, wb0)}) ==
                Do.Store(o, gl, mem2, Nt.State{Nt.Mem.put(Nt.Bytes.words(inp1), m, c), gs, p, max, oks}) : Ex.Wasm.Store} =
        (%Equal.sym(Word(64n), H.W64(0, p0), N.from(64n, p), ep_w) : {Ex.Wasm.Store.with_mem(Ms.St(o, gl, p, mem, oks), 0, WmM.Wasm.Mem{False{}, _, None{}, Ex.Wasm.write.bytes(inp1, addr_lo, wb0)}) == Ms.St(o, gl, p, mem2, oks) : Ex.Wasm.Store};
         %Equal.sym(WmM.Wasm.Bytes, Ex.Wasm.write.bytes(inp1, addr_lo, wb0), wb_new, ewb_eq) : {Ex.Wasm.Store.with_mem(Ms.St(o, gl, p, mem, oks), 0, A.Pages(p, _)) == Ms.St(o, gl, p, mem2, oks) : Ex.Wasm.Store};
         Tu.store.put(o, gl, p, mem, oks, wb_new))
      +hsr2: Wd.StoreRel(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), Do.Store(o, gl, mem2, Nt.State{Nt.Mem.put(Nt.Bytes.words(inp1), m, c), gs, p, max, oks}), nf, XW.U64.from_nat(2n), tab) =
        (%est_eq : Wd.StoreRel(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), _, nf, XW.U64.from_nat(2n), tab);
         K.p2.fst(Wd.StoreRel(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), Ex.Wasm.Store.with_mem(Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(inp1, addr_lo, wb0)}), nf, XW.U64.from_nat(2n), tab),
                  Wd.FnWorld(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), ss, n, w, a_idx, r_idx, ns), pw))
      +hfw2 = K.p2.snd(Wd.StoreRel(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), Ex.Wasm.Store.with_mem(Do.Store(o, gl, mem, Nt.State{m, gs, p, max, oks}), 0, WmM.Wasm.Mem{False{}, H.W64(0, p0), None{}, Ex.Wasm.write.bytes(inp1, addr_lo, wb0)}), nf, XW.U64.from_nat(2n), tab),
        Wd.FnWorld(e, XM.Bytes.write_list(inp1, xb, H.W64(512, addr_lo)), ss, n, w, a_idx, r_idx, ns), pw)
      WriteInRes{mem2, hcan, hgl2, hsr2, hfw2}
