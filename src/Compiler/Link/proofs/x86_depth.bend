# Link: X86 loop bridges, BSS bound, valid-source call-depth bound, and DirectCall bridge
# =======================================================================================
#
# Shared infrastructure for x86_session.bend and x86_batch.bend:
# 1. X86.session.loop and X86.batch.loop multi-step & fuel-cutoff lemmas.
# 2. bss.ge_1m: N.fits(27n, nf) -> U32.is_le(1048576, Md.Bss.memsz(U32.from_nat(nf))) == True.
# 3. valid_no_vm_oos: a valid Source never triggers Wm.Wasm.Call.out_of_stack at depth limit 16.
# 4. DirectCall: unified Stage 1 (Ic.Calls) + Stage 2B (Sm.sim.call_export) bridge for
#    calling Rt.alloc (slot 23) and Rt.run (slot 24) directly from the ELF stub.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../Wasm/shared/valid.bend as Vd
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/elf.bend as XEl
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X8
import ../../../Program/impl.bend as Pg
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/calls.bend as WCa
import ../../shared/wasm/table.bend as Tb
import ../../shared/wasm/inst.bend as InW
import ../../shared/x86/word.bend as X
import ../../shared/x86/step.bend as XSt
import ../../shared/x86/elf_num.bend as EN
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./slots.bend as Sl
import ./fits.bend as Ft
import ./arity.bend as Ar
import ./valid.bend as Va
import ./fine.bend as Fi
import ./world.bend as Wl
import ./does.bend as Do
import ./ins_exps.bend as Ie
import ./ins_call.bend as Ic
import ./turn_seen.bend as Ts
import ./x86_state.bend as St
import ./x86_inv.bend as Iv
import ./x86_micro.bend as Mc
import ./x86_op.bend as Op
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_step.bend as Xs
import ./x86_sim.bend as Sm
import ./x86_init.bend as Xi

def Bs() -> Data:
  List<&2, Word(8n)>

# ---------------------------------------------------------------------------
# 1. X86.session.loop and X86.batch.loop step composition & fuel cutoffs
# ---------------------------------------------------------------------------

def session_loop.add(n: Nat, +r: Nat, +q1: XE.State, +q2: XE.State,
  h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.session.loop(Nat.add(n, r), q1) == X8.X86.session.loop(r, q2) : X8.X86.SessionOutcome}:
  match n h:
    case 0n e:
      Equal.cong(XE.State, X8.X86.SessionOutcome, z => X8.X86.session.loop(r, z), q1, q2, e)
    case 1n++p h1:
      (+qm, (hs1, hrest)) = h1
      %Equal.sym(XE.Step, XE.Exec.step(q1), XE.Step.next{qm}, hs1) :
        {X8.X86.session.step(_, z => X8.X86.session.loop(Nat.add(p, r), z)) == X8.X86.session.loop(r, q2) : X8.X86.SessionOutcome}
      session_loop.add(p, r, qm, q2, hrest)

def session_loop.sub(+f: Nat, +n: Nat, +q1: XE.State, +q2: XE.State,
  hle: {Nat.is_le(n, f) == True{} : Bool}, h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.session.loop(f, q1) == X8.X86.session.loop(Nat.sub(f, n), q2) : X8.X86.SessionOutcome}:
  %K.le.sub(n, f, hle) :
    {X8.X86.session.loop(_, q1) == X8.X86.session.loop(Nat.sub(f, n), q2) : X8.X86.SessionOutcome}
  session_loop.add(n, Nat.sub(f, n), q1, q2, h)

def session_loop.early(f: Nat, n: Nat, +q1: XE.State, +q2: XE.State,
  hle: {Nat.is_le(f, n) == True{} : Bool}, h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.session.loop(f, q1) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}:
  match f n hle h:
    case 0n _ _ _: {==}
    case 1n+(+fp) 0n hle0 _:
      K.ff({X8.X86.session.loop(1n+fp, q1) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}, hle0)
    case 1n+fp 1n+np hle0 h1:
      (+qm, (hs1, hrest)) = h1
      %Equal.sym(XE.Step, XE.Exec.step(q1), XE.Step.next{qm}, hs1) :
        {X8.X86.session.step(_, z => X8.X86.session.loop(fp, z)) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}
      session_loop.early(fp, np, qm, q2, hle0, hrest)

def session_loop.step_end(+f: Nat, +n: Nat, +q1: XE.State, +q2: XE.State, +st: XE.Step,
  hle: {Nat.is_le(1n+n, f) == True{} : Bool}, h: XSt.Steps(n, q1, q2),
  hst: {XE.Exec.step(q2) == st : XE.Step}) ->
  {X8.X86.session.loop(f, q1) == X8.X86.session.step(st, z => X8.X86.session.loop(Nat.sub(f, 1n+n), z)) : X8.X86.SessionOutcome}:
  +r = Nat.sub(f, 1n+n)
  +ef: {Nat.add(n, 1n+r) == f : Nat} =
    Equal.trans(Nat, Nat.add(n, 1n+r), 1n+Nat.add(n, r), f,
      K.add.succ(n, r),
      K.le.sub(1n+n, f, hle))
  %ef : {X8.X86.session.loop(_, q1) == X8.X86.session.step(st, z => X8.X86.session.loop(r, z)) : X8.X86.SessionOutcome}
  Equal.trans(X8.X86.SessionOutcome,
    X8.X86.session.loop(Nat.add(n, 1n+r), q1),
    X8.X86.session.loop(1n+r, q2),
    X8.X86.session.step(st, z => X8.X86.session.loop(r, z)),
    session_loop.add(n, 1n+r, q1, q2, h),
    Equal.cong(XE.Step, X8.X86.SessionOutcome, z => X8.X86.session.step(z, y => X8.X86.session.loop(r, y)), XE.Exec.step(q2), st, hst))

def batch_loop.add(n: Nat, +r: Nat, +q1: XE.State, +q2: XE.State,
  h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.batch.loop(Nat.add(n, r), q1) == X8.X86.batch.loop(r, q2) : X8.X86.Outcome}:
  match n h:
    case 0n e:
      Equal.cong(XE.State, X8.X86.Outcome, z => X8.X86.batch.loop(r, z), q1, q2, e)
    case 1n++p h1:
      (+qm, (hs1, hrest)) = h1
      %Equal.sym(XE.Step, XE.Exec.step(q1), XE.Step.next{qm}, hs1) :
        {X8.X86.batch.step(_, z => X8.X86.batch.loop(Nat.add(p, r), z)) == X8.X86.batch.loop(r, q2) : X8.X86.Outcome}
      batch_loop.add(p, r, qm, q2, hrest)

def batch_loop.sub(+f: Nat, +n: Nat, +q1: XE.State, +q2: XE.State,
  hle: {Nat.is_le(n, f) == True{} : Bool}, h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.batch.loop(f, q1) == X8.X86.batch.loop(Nat.sub(f, n), q2) : X8.X86.Outcome}:
  %K.le.sub(n, f, hle) :
    {X8.X86.batch.loop(_, q1) == X8.X86.batch.loop(Nat.sub(f, n), q2) : X8.X86.Outcome}
  batch_loop.add(n, Nat.sub(f, n), q1, q2, h)

def batch_loop.early(f: Nat, n: Nat, +q1: XE.State, +q2: XE.State,
  hle: {Nat.is_le(f, n) == True{} : Bool}, h: XSt.Steps(n, q1, q2)) ->
  {X8.X86.batch.loop(f, q1) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}:
  match f n hle h:
    case 0n _ _ _: {==}
    case 1n+(+fp) 0n hle0 _:
      K.ff({X8.X86.batch.loop(1n+fp, q1) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}, hle0)
    case 1n+fp 1n+np hle0 h1:
      (+qm, (hs1, hrest)) = h1
      %Equal.sym(XE.Step, XE.Exec.step(q1), XE.Step.next{qm}, hs1) :
        {X8.X86.batch.step(_, z => X8.X86.batch.loop(fp, z)) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}
      batch_loop.early(fp, np, qm, q2, hle0, hrest)

def batch_loop.step_end(+f: Nat, +n: Nat, +q1: XE.State, +q2: XE.State, +st: XE.Step,
  hle: {Nat.is_le(1n+n, f) == True{} : Bool}, h: XSt.Steps(n, q1, q2),
  hst: {XE.Exec.step(q2) == st : XE.Step}) ->
  {X8.X86.batch.loop(f, q1) == X8.X86.batch.step(st, z => X8.X86.batch.loop(Nat.sub(f, 1n+n), z)) : X8.X86.Outcome}:
  +r = Nat.sub(f, 1n+n)
  +ef: {Nat.add(n, 1n+r) == f : Nat} =
    Equal.trans(Nat, Nat.add(n, 1n+r), 1n+Nat.add(n, r), f,
      K.add.succ(n, r),
      K.le.sub(1n+n, f, hle))
  %ef : {X8.X86.batch.loop(_, q1) == X8.X86.batch.step(st, z => X8.X86.batch.loop(r, z)) : X8.X86.Outcome}
  Equal.trans(X8.X86.Outcome,
    X8.X86.batch.loop(Nat.add(n, 1n+r), q1),
    X8.X86.batch.loop(1n+r, q2),
    X8.X86.batch.step(st, z => X8.X86.batch.loop(r, z)),
    batch_loop.add(n, 1n+r, q1, q2, h),
    Equal.cong(XE.Step, X8.X86.Outcome, z => X8.X86.batch.step(z, y => X8.X86.batch.loop(r, y)), XE.Exec.step(q2), st, hst))

# ---------------------------------------------------------------------------
# 2. bss.ge_1m: N.fits(27n, nf) -> U32.is_le(1048576, Md.Bss.memsz(U32.from_nat(nf)))
# ---------------------------------------------------------------------------

def seq_le_of_le(a: Cmp, b: Cmp, ha: {Cmp.is_le(a) == True{} : Bool}, hb: {Cmp.is_le(b) == True{} : Bool}) ->
  {Cmp.is_le(W.seq(a, b)) == True{} : Bool}:
  match a ha:
    case LT{} _: {==}
    case EQ{} _: hb
    case GT{} h0: K.ff({Cmp.is_le(W.seq(GT{}, b)) == True{} : Bool}, h0)

def cmp.zero_le.nat(m: Nat) -> {Cmp.is_le(Nat.cmp(0n, m)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def cmp.one_le_of_gt.nat(m: Nat, h: {Cmp.is_gt(Nat.cmp(m, 0n)) == True{} : Bool}) ->
  {Cmp.is_le(Nat.cmp(1n, m)) == True{} : Bool}:
  match m h:
    case 0n h0: K.ff({False{} == True{} : Bool}, h0)
    case 1n+p _: cmp.zero_le.nat(p)

def cmp.zero_le.go(+n: Nat, +w: Word(n)) -> {Cmp.is_le(Word.cmp(n, Word.zero(n), w)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, Word.zero(n), w), Nat.cmp(N.to(n, Word.zero(n)), N.to(n, w)), Q.cmp.to(n, Word.zero(n), w)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(n, Word.zero(n)), 0n, N.to.zero(n)) :
    {Cmp.is_le(Nat.cmp(_, N.to(n, w))) == True{} : Bool}
  cmp.zero_le.nat(N.to(n, w))

def cmp.one_le_of_gt(+w: Word(12n), h: {Cmp.is_gt(Word.cmp(12n, w, Word.zero(12n))) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(12n, Sd.Word.from_nat(12n, 1n), w)) == True{} : Bool}:
  +hgt: {Cmp.is_gt(Nat.cmp(N.to(12n, w), 0n)) == True{} : Bool} =
    (%N.to.zero(12n) : {Cmp.is_gt(Nat.cmp(N.to(12n, w), _)) == True{} : Bool};
     %Q.cmp.to(12n, w, Word.zero(12n)) : {Cmp.is_gt(_) == True{} : Bool}; h)
  %Equal.sym(Cmp, Word.cmp(12n, Sd.Word.from_nat(12n, 1n), w), Nat.cmp(1n, N.to(12n, w)), Q.cmp.to(12n, Sd.Word.from_nat(12n, 1n), w)) :
    {Cmp.is_le(_) == True{} : Bool}
  cmp.one_le_of_gt.nat(N.to(12n, w), hgt)

def u32.le_1m.bits(u: U32) -> {U32.is_le(1048576, u) == Cmp.is_le(Word.cmp(32n, H.bits(1048576), H.bits(u))) : Bool}:
  match u:
    case U32{_}: {==}

def bss.ge_1m(+n: Nat, hn: {N.fits(27n, n) == True{} : Bool}) ->
  {U32.is_le(1048576, Md.Bss.memsz(U32.from_nat(n))) == True{} : Bool}:
  +nu = U32.from_nat(n)
  +fn_n = Q.times2(4n, n)
  +h31 = Q.fits.double(Q.times2(3n, n), 30n, Q.fits.double(Q.times2(2n, n), 29n, Q.fits.double(Q.times2(1n, n), 28n, Q.fits.double(n, 27n, hn))))
  +efn = {Equal.trans(U32, U32.shln(nu, 4n), U32.from_nat(fn_n), U32{N.from(32n, fn_n)}, Q.u32.shl(4n, n), N.u32.from(fn_n)) :
    {U32.shln(nu, 4n) == U32{N.from(32n, fn_n)} : U32}}
  +epad = Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, N.from(31n, fn_n)), N.from(32n, fn_n), N.pad(fn_n, 31n, 1n, h31))
  +w31 = N.from(31n, fn_n)
  +h31_hi = Sd.Word.high(20n, 11n, w31)
  +h31_lo = Sd.Word.low(20n, 11n, w31)
  +e_fn_bits = {Equal.trans(Word(32n), H.bits(U32.shln(nu, 4n)), N.from(32n, fn_n), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)),
    Equal.cong(U32, Word(32n), u => H.bits(u), U32.shln(nu, 4n), U32{N.from(32n, fn_n)}, efn),
    Equal.trans(Word(32n), N.from(32n, fn_n), Sd.Word.pad(31n, 1n, w31), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)),
      epad,
      (%W.cat.eta(20n, 11n, w31) : {Sd.Word.pad(31n, 1n, _) == W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)) : Word(32n)};
       EN.pad.cat20(h31_lo, h31_hi)))) :
    {H.bits(U32.shln(nu, 4n)) == W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)) : Word(32n)}}
  +x = U32.add(U32.shln(nu, 4n), 4095)
  +c20 = W.out(20n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), False{}, False{})
  +xlo = Word.adc(20n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), False{}, False{})
  +xhi = Word.adc(12n, Sd.Word.pad(11n, 1n, h31_hi), Word.zero(12n), False{}, c20)
  +ex = {Equal.trans(Word(32n), H.bits(x), Word.adc(32n, H.bits(U32.shln(nu, 4n)), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4095)), Word.zero(12n)), False{}, False{}),
    W.cat(20n, 12n, xlo, xhi),
    EN.bits.add(U32.shln(nu, 4n), 4095),
    (%Equal.sym(Word(32n), H.bits(U32.shln(nu, 4n)), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)), e_fn_bits) :
       {Word.adc(32n, _, W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4095)), Word.zero(12n)), False{}, False{}) == W.cat(20n, 12n, xlo, xhi) : Word(32n)};
     W.adc.cat(20n, 12n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), Sd.Word.pad(11n, 1n, h31_hi), Word.zero(12n), False{}, False{}))) :
    {H.bits(x) == W.cat(20n, 12n, xlo, xhi) : Word(32n)}}
  +alo = Word.and(20n, xlo, Sd.Word.low(20n, 12n, H.bits(4294963200)))
  +eal = {Equal.trans(Word(32n), H.bits(U32.and(x, 4294963200)), Word.and(32n, H.bits(x), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))),
    W.cat(20n, 12n, alo, xhi),
    EN.bits.and(x, 4294963200),
    (%Equal.sym(Word(32n), H.bits(x), W.cat(20n, 12n, xlo, xhi), ex) :
       {Word.and(32n, _, W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))) == W.cat(20n, 12n, alo, xhi) : Word(32n)};
     %Equal.sym(Word(32n), Word.and(32n, W.cat(20n, 12n, xlo, xhi), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))),
       W.cat(20n, 12n, alo, Word.and(12n, xhi, W.ones(12n))),
       W.and.cat(20n, 12n, xlo, Sd.Word.low(20n, 12n, H.bits(4294963200)), xhi, W.ones(12n))) : {_ == W.cat(20n, 12n, alo, xhi) : Word(32n)};
     Equal.cong(Word(12n), Word(32n), y => W.cat(20n, 12n, alo, y), Word.and(12n, xhi, W.ones(12n)), xhi, W.and.ones(12n, xhi)))) :
    {H.bits(U32.and(x, 4294963200)) == W.cat(20n, 12n, alo, xhi) : Word(32n)}}
  +bhi = Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, False{})
  +ebss = {Equal.trans(Word(32n), H.bits(Md.Bss.memsz(nu)), Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), H.bits(U32.and(x, 4294963200)), False{}, False{}),
    W.cat(20n, 12n, alo, bhi),
    EN.bits.add(1048576, U32.and(x, 4294963200)),
    (%Equal.sym(Word(32n), H.bits(U32.and(x, 4294963200)), W.cat(20n, 12n, alo, xhi), eal) :
       {Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), _, False{}, False{}) == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     %Equal.sym(Word(32n), Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), W.cat(20n, 12n, alo, xhi), False{}, False{}),
       W.cat(20n, 12n, Word.adc(20n, Word.zero(20n), alo, False{}, False{}), Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, W.out(20n, Word.zero(20n), alo, False{}, False{}))),
       W.adc.cat(20n, 12n, Word.zero(20n), alo, Sd.Word.from_nat(12n, 1n), xhi, False{}, False{})) : {_ == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     %Equal.sym(Word(20n), Word.adc(20n, Word.zero(20n), alo, False{}, False{}), alo, EN.zero.adc(20n, alo)) :
       {W.cat(20n, 12n, _, Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, W.out(20n, Word.zero(20n), alo, False{}, False{}))) == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     Equal.cong(Bool, Word(32n), k => W.cat(20n, 12n, alo, Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, k)), W.out(20n, Word.zero(20n), alo, False{}, False{}), False{}, EN.out.zero.l(20n, alo)))) :
    {H.bits(Md.Bss.memsz(nu)) == W.cat(20n, 12n, alo, bhi) : Word(32n)}}
  +hle_hi = cmp.one_le_of_gt(bhi, EN.bhi.gt_zero(h31_hi, c20))
  +hle_lo = cmp.zero_le.go(20n, alo)
  %Equal.sym(Bool, U32.is_le(1048576, Md.Bss.memsz(nu)), Cmp.is_le(Word.cmp(32n, H.bits(1048576), H.bits(Md.Bss.memsz(nu)))), u32.le_1m.bits(Md.Bss.memsz(nu))) :
    {_ == True{} : Bool}
  %Equal.sym(Word(32n), H.bits(Md.Bss.memsz(nu)), W.cat(20n, 12n, alo, bhi), ebss) :
    {Cmp.is_le(Word.cmp(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), _)) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), W.cat(20n, 12n, alo, bhi)),
    W.seq(Word.cmp(12n, Sd.Word.from_nat(12n, 1n), bhi), Word.cmp(20n, Word.zero(20n), alo)),
    W.cmp.cat(20n, 12n, Word.zero(20n), alo, Sd.Word.from_nat(12n, 1n), bhi)) : {Cmp.is_le(_) == True{} : Bool}
  seq_le_of_le(Word.cmp(12n, Sd.Word.from_nat(12n, 1n), bhi), Word.cmp(20n, Word.zero(20n), alo), hle_hi, hle_lo)

# ---------------------------------------------------------------------------
# 3. valid_no_vm_oos: valid Source never hits Wm.Wasm.Call.out_of_stack at limit 16
# ---------------------------------------------------------------------------

def Call.is_trap(c: Wm.Wasm.Call) -> Bool:
  match c:
    case Wm.Wasm.Call.trap{_, _}: True{}
    case _: False{}

def Call.is_done(c: Wm.Wasm.Call) -> Bool:
  match c:
    case Wm.Wasm.Call.done{_, _, _, _}: True{}
    case _: False{}

def Call.is_nd(c: Wm.Wasm.Call) -> Bool:
  match c:
    case Wm.Wasm.Call.not_done{}: True{}
    case _: False{}

def Call.done_v(c: Wm.Wasm.Call, d: Sx.Wasm.Value) -> Sx.Wasm.Value:
  match c:
    case Wm.Wasm.Call.done{Con{x, _}, _, _, _}: x
    case _: d

def Call.done_s(c: Wm.Wasm.Call, d: Ex.Wasm.Store) -> Ex.Wasm.Store:
  match c:
    case Wm.Wasm.Call.done{_, s, _, _}: s
    case _: d

def trap_ne_oos(+s: Ex.Wasm.Store, +cs: List<&2, Nat>, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.Call.trap{s, cs} != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  e => K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_trap(c), Wm.Wasm.Call.trap{s, cs}, Wm.Wasm.Call.out_of_stack{ws_e, cs_e}, e))

def done_ne_oos(+rs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +n: Nat, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.Call.done{rs, s, cs, n} != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  e => K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_done(c), Wm.Wasm.Call.done{rs, s, cs, n}, Wm.Wasm.Call.out_of_stack{ws_e, cs_e}, e))

def nd_ne_oos(+ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.Call.not_done{} != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  e => K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_nd(c), Wm.Wasm.Call.not_done{}, Wm.Wasm.Call.out_of_stack{ws_e, cs_e}, e))

def slot_depth_of(ms: Maybe<&2, Sl.Slot>, +ds: List<&2, Nat>) -> Nat:
  match ms:
    case Some{Sl.Slot.fun{Nt.Fun{f, _, _}}}: Nt.Fn.depth(f, ds)
    case Some{Sl.Slot.empty{}}: 0n
    case _: 15n

def fn_depth_of(ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, u: U32) -> Nat:
  slot_depth_of(Sl.At(ss, U32.to_nat(u)), ds)

def Instrs.depth_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, xs: List<&2, Sx.Wasm.Instr>, +d: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Sx.Wasm.Instr.call{u}, rest}:
      Nat.is_lt(fn_depth_of(ss, ds, u), d) && Instrs.depth_ok(ss, ds, rest, d)
    case Con{Sx.Wasm.Instr.return_call{u}, rest}:
      Nat.is_le(fn_depth_of(ss, ds, u), d) && Instrs.depth_ok(ss, ds, rest, d)
    case Con{Sx.Wasm.Instr.return_call_indirect{_, t}, rest}:
      U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d) && Instrs.depth_ok(ss, ds, rest, d)
    case Con{Sx.Wasm.Instr.if{_, th, el}, rest}:
      Instrs.depth_ok(ss, ds, th, d) && Instrs.depth_ok(ss, ds, el, d) && Instrs.depth_ok(ss, ds, rest, d)
    case Con{Sx.Wasm.Instr.block{_, _}, _}: False{}
    case Con{Sx.Wasm.Instr.loop{_, _}, _}: False{}
    case Con{Sx.Wasm.Instr.try_table{_, _, _}, _}: False{}
    case Con{Sx.Wasm.Instr.call_ref{_}, _}: False{}
    case Con{Sx.Wasm.Instr.call_indirect{_, _}, _}: False{}
    case Con{Sx.Wasm.Instr.return_call_ref{_}, _}: False{}
    case Con{Sx.Wasm.Instr.throw{_}, _}: False{}
    case Con{Sx.Wasm.Instr.throw_ref{}, _}: False{}
    case Con{_, rest}:
      Instrs.depth_ok(ss, ds, rest, d)

def Labels.depth_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, lbs: List<&2, Ex.Wasm.Label>, +d: Nat) -> Bool:
  match lbs:
    case Nil{}: True{}
    case Con{Ex.Wasm.Label{_, lp, cont, _, cs}, rest}:
      match lp cs:
        case None{} Nil{}:
          Instrs.depth_ok(ss, ds, cont, d) && Labels.depth_ok(ss, ds, rest, d)
        case _ _:
          False{}

def Frame.depth_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, fr: Ex.Wasm.Frame, +d: Nat) -> Bool:
  match fr:
    case Ex.Wasm.Frame{code, lbs, _, _, _}:
      Instrs.depth_ok(ss, ds, code, d) && Labels.depth_ok(ss, ds, lbs, d)

def Frames.depth_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, frs: List<&2, Ex.Wasm.Frame>) -> Data:
  match frs:
    case Nil{}: Unit
    case Con{fr, callers}:
      Sigma<&2, &2, Nat, d =>
        K.P2({Frame.depth_ok(ss, ds, fr, d) == True{} : Bool},
        K.P2({Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
             Frames.depth_ok(ss, ds, callers)))>

def WFunc.body(f: Sx.Wasm.Func) -> List<&2, Sx.Wasm.Instr>:
  match f:
    case Sx.Wasm.Func{_, _, body}: body

def WFunc.type(f: Sx.Wasm.Func) -> U32:
  match f:
    case Sx.Wasm.Func{t, _, _}: t

def Slots.depth_ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed) -> Type:
  @+u: U32 -> @+func: Sx.Wasm.Func ->
    {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == Some{func} : Maybe<&2, Sx.Wasm.Func>} ->
    {Nat.is_le(fn_depth_of(ss, ds, u), 14n) == True{} : Bool} ->
    {Instrs.depth_ok(ss, ds, WFunc.body(func), fn_depth_of(ss, ds, u)) == True{} : Bool}

def Slots.indirect_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed) -> Type:
  @+u: U32 -> @+t: U32 -> @+func: Sx.Wasm.Func ->
    {U32.is_ge(t, 2) == True{} : Bool} ->
    {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == Some{func} : Maybe<&2, Sx.Wasm.Func>} ->
    {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), WFunc.type(func), t) == True{} : Bool} ->
    {Nat.is_le(fn_depth_of(ss, ds, u), 14n) == True{} : Bool}

# Syntactic depth_ok proof for C.As.code(Lo.Low.code(Em.Fun.put(...), n), Nil{})
def EmCode.depth_ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, ps: List<&2, Em.Instr>, +d: Nat) -> Bool:
  match ps:
    case Nil{}: True{}
    case Con{Em.Instr.call{u, _}, rest}:
      Nat.is_lt(fn_depth_of(ss, ds, u), d) && EmCode.depth_ok(ss, n, ds, rest, d)
    case Con{Em.Instr.jump{f, _}, rest}:
      Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d) && EmCode.depth_ok(ss, n, ds, rest, d)
    case Con{Em.Instr.goto{t}, rest}:
      U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d) && EmCode.depth_ok(ss, n, ds, rest, d)
    case Con{Em.Instr.if{th, el}, rest}:
      EmCode.depth_ok(ss, n, ds, th, d) && EmCode.depth_ok(ss, n, ds, el, d) && EmCode.depth_ok(ss, n, ds, rest, d)
    case Con{Em.Instr.when{th}, rest}:
      EmCode.depth_ok(ss, n, ds, th, d) && EmCode.depth_ok(ss, n, ds, rest, d)
    case Con{_, rest}:
      EmCode.depth_ok(ss, n, ds, rest, d)

def As.depth_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, xs: List<&2, C.As>, +d: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{C.As.call{u}, rest}: Nat.is_lt(fn_depth_of(ss, ds, u), d) && As.depth_ok(ss, ds, rest, d)
    case Con{C.As.tail{_, u}, rest}: Nat.is_le(fn_depth_of(ss, ds, u), d) && As.depth_ok(ss, ds, rest, d)
    case Con{C.As.goto{t}, rest}: U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d) && As.depth_ok(ss, ds, rest, d)
    case Con{C.As.if{th, el}, rest}: As.depth_ok(ss, ds, th, d) && As.depth_ok(ss, ds, el, d) && As.depth_ok(ss, ds, rest, d)
    case Con{C.As.when{th}, rest}: As.depth_ok(ss, ds, th, d) && As.depth_ok(ss, ds, rest, d)
    case Con{_, rest}: As.depth_ok(ss, ds, rest, d)

def as_code.ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, xs: List<&2, C.As>, +tail: List<&2, Sx.Wasm.Instr>, +d: Nat,
  hxs: {As.depth_ok(ss, ds, xs, d) == True{} : Bool}, htail: {Instrs.depth_ok(ss, ds, tail, d) == True{} : Bool}) ->
  {Instrs.depth_ok(ss, ds, C.As.code(xs, tail), d) == True{} : Bool}:
  match xs hxs:
    case Nil{} _: htail
    case Con{C.As.op{C.Op.drop{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.select{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.eqz{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.un{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.bin{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.rel{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.eqz32{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.bin32{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.rel32{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.wrap{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.extend{_}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.return{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.op{C.Op.unreachable{}}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.i32{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.i64{_, _}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.ten{_, _}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.low{_, _}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.four{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.mask{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.reg{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.reg_set{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.get{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.set{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.tee{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.load{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.load8{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.store{_}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.store8{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.grow{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.far_load{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.far_store{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.far_grow{}, rest} h0: as_code.ok(ss, ds, rest, tail, d, h0, htail)
    case Con{C.As.call{+u}, rest} +h0:
      +h1 = K.and.l(Nat.is_lt(fn_depth_of(ss, ds, u), d), As.depth_ok(ss, ds, rest, d), h0)
      +h2 = K.and.r(Nat.is_lt(fn_depth_of(ss, ds, u), d), As.depth_ok(ss, ds, rest, d), h0)
      %Equal.sym(Bool, Nat.is_lt(fn_depth_of(ss, ds, u), d), True{}, h1) : {Bool.and(_, Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      as_code.ok(ss, ds, rest, tail, d, h2, htail)
    case Con{C.As.tail{_, +u}, rest} +h0:
      +h1 = K.and.l(Nat.is_le(fn_depth_of(ss, ds, u), d), As.depth_ok(ss, ds, rest, d), h0)
      +h2 = K.and.r(Nat.is_le(fn_depth_of(ss, ds, u), d), As.depth_ok(ss, ds, rest, d), h0)
      %Equal.sym(Bool, Nat.is_le(fn_depth_of(ss, ds, u), d), True{}, h1) : {Bool.and(_, Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      as_code.ok(ss, ds, rest, tail, d, h2, htail)
    case Con{C.As.goto{+t}, rest} +h0:
      +hl1 = K.and.l(U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), As.depth_ok(ss, ds, rest, d), h0)
      +h3 = K.and.r(U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), As.depth_ok(ss, ds, rest, d), h0)
      %Equal.sym(Bool, U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), True{}, hl1) : {Bool.and(_, Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      as_code.ok(ss, ds, rest, tail, d, h3, htail)
    case Con{C.As.if{+th, +el}, rest} +h0:
      +hl1 = K.and.l(As.depth_ok(ss, ds, th, d) && As.depth_ok(ss, ds, el, d), As.depth_ok(ss, ds, rest, d), h0)
      +h3 = K.and.r(As.depth_ok(ss, ds, th, d) && As.depth_ok(ss, ds, el, d), As.depth_ok(ss, ds, rest, d), h0)
      +h1 = K.and.l(As.depth_ok(ss, ds, th, d), As.depth_ok(ss, ds, el, d), hl1)
      +h2 = K.and.r(As.depth_ok(ss, ds, th, d), As.depth_ok(ss, ds, el, d), hl1)
      +hth = as_code.ok(ss, ds, th, Nil{}, d, h1, {==})
      +hel = as_code.ok(ss, ds, el, Nil{}, d, h2, {==})
      %Equal.sym(Bool, Instrs.depth_ok(ss, ds, C.As.code(th, Nil{}), d), True{}, hth) : {Bool.and(Bool.and(_, Instrs.depth_ok(ss, ds, C.As.code(el, Nil{}), d)), Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      %Equal.sym(Bool, Instrs.depth_ok(ss, ds, C.As.code(el, Nil{}), d), True{}, hel) : {Bool.and(_, Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      as_code.ok(ss, ds, rest, tail, d, h3, htail)
    case Con{C.As.when{+th}, rest} +h0:
      +h1 = K.and.l(As.depth_ok(ss, ds, th, d), As.depth_ok(ss, ds, rest, d), h0)
      +h2 = K.and.r(As.depth_ok(ss, ds, th, d), As.depth_ok(ss, ds, rest, d), h0)
      +hth = as_code.ok(ss, ds, th, Nil{}, d, h1, {==})
      %Equal.sym(Bool, Instrs.depth_ok(ss, ds, C.As.code(th, Nil{}), d), True{}, hth) : {Bool.and(Bool.and(_, True{}), Instrs.depth_ok(ss, ds, C.As.code(rest, tail), d)) == True{} : Bool}
      as_code.ok(ss, ds, rest, tail, d, h2, htail)

def low_jump.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, f: Nt.Fn, +rest: List<&2, Em.Instr>, +d: Nat,
  h1: {Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d) == True{} : Bool},
  hrest: {As.depth_ok(ss, ds, Lo.Low.code(rest, n), d) == True{} : Bool}) ->
  {As.depth_ok(ss, ds, Con{Lo.Low.jump(f, n), Lo.Low.code(rest, n)}, d) == True{} : Bool}:
  match f h1:
    case Nt.Fn.def{+s, +k, +u} h10:
      +eb = V.back(Nu.Fun(n, s, k, u))
      +h1_u: {Nat.is_le(fn_depth_of(ss, ds, Nu.Fun(n, s, k, u)), d) == True{} : Bool} =
        (%eb : {Nat.is_le(fn_depth_of(ss, ds, _), d) == True{} : Bool}; h10)
      %Equal.sym(Bool, Nat.is_le(fn_depth_of(ss, ds, Nu.Fun(n, s, k, u)), d), True{}, h1_u) :
        {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      hrest
    case Nt.Fn.rt{+u} h10:
      %Equal.sym(Bool, Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(u)), d), True{}, h10) :
        {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      hrest

def low_code.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {As.depth_ok(ss, ds, Lo.Low.code(ps, n), d) == True{} : Bool}:
  match ps h:
    case Nil{} _: {==}
    case Con{Em.Instr.call{+u, _}, +rest} +h0:
      +h1 = K.and.l(Nat.is_lt(fn_depth_of(ss, ds, u), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h2 = K.and.r(Nat.is_lt(fn_depth_of(ss, ds, u), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      %Equal.sym(Bool, Nat.is_lt(fn_depth_of(ss, ds, u), d), True{}, h1) : {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      low_code.ok(ss, n, ds, rest, d, h2)
    case Con{Em.Instr.jump{+f, _}, +rest} +h0:
      +h1 = K.and.l(Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h2 = K.and.r(Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      low_jump.ok(ss, n, ds, f, rest, d, h1, low_code.ok(ss, n, ds, rest, d, h2))
    case Con{Em.Instr.goto{+t}, +rest} +h0:
      +hl1 = K.and.l(U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h3 = K.and.r(U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      %Equal.sym(Bool, U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), True{}, hl1) : {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      low_code.ok(ss, n, ds, rest, d, h3)
    case Con{Em.Instr.if{+th, +el}, +rest} +h0:
      +hl1 = K.and.l(EmCode.depth_ok(ss, n, ds, th, d) && EmCode.depth_ok(ss, n, ds, el, d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h3 = K.and.r(EmCode.depth_ok(ss, n, ds, th, d) && EmCode.depth_ok(ss, n, ds, el, d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h1 = K.and.l(EmCode.depth_ok(ss, n, ds, th, d), EmCode.depth_ok(ss, n, ds, el, d), hl1)
      +h2 = K.and.r(EmCode.depth_ok(ss, n, ds, th, d), EmCode.depth_ok(ss, n, ds, el, d), hl1)
      +hth = low_code.ok(ss, n, ds, th, d, h1)
      +hel = low_code.ok(ss, n, ds, el, d, h2)
      %Equal.sym(Bool, As.depth_ok(ss, ds, Lo.Low.code(th, n), d), True{}, hth) : {Bool.and(Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(el, n), d)), As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      %Equal.sym(Bool, As.depth_ok(ss, ds, Lo.Low.code(el, n), d), True{}, hel) : {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      low_code.ok(ss, n, ds, rest, d, h3)
    case Con{Em.Instr.when{+th}, +rest} +h0:
      +h1 = K.and.l(EmCode.depth_ok(ss, n, ds, th, d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +h2 = K.and.r(EmCode.depth_ok(ss, n, ds, th, d), EmCode.depth_ok(ss, n, ds, rest, d), h0)
      +hth = low_code.ok(ss, n, ds, th, d, h1)
      %Equal.sym(Bool, As.depth_ok(ss, ds, Lo.Low.code(th, n), d), True{}, hth) : {Bool.and(_, As.depth_ok(ss, ds, Lo.Low.code(rest, n), d)) == True{} : Bool}
      low_code.ok(ss, n, ds, rest, d, h2)
    case Con{Em.Instr.op{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.i64{_, _}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.mask{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.ctor{_, _, _}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.kind{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.lab{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.ref{_, _, _, _}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.i32{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.get{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.set{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.tee{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.reg{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.reg_set{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.load{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.store{_}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.load8{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.store8{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.grow{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.flat_load{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.flat_store{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)
    case Con{Em.Instr.flat_grow{}, rest} h0: low_code.ok(ss, n, ds, rest, d, h0)

def em_ref.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hi: U32, f: Nt.Fn, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Ref.put(hi, f, ps), d) == True{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}: h
    case Nt.Fn.rt{_}: h

def em_ptr.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, t: Nt.Cell, +df: Bool, +a: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Ptr.put(t, df, a, ps), d) == True{} : Bool}:
  match t:
    case Nt.Cell.ctor{_, _}: h
    case Nt.Cell.pair{_}: h
    case Nt.Cell.con{}: h
    case Nt.Cell.fun{}: h
    case Nt.Cell.exp{}: h
    case Nt.Cell.frame{}: h

def em_wd.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, w: Nt.Wd, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Wd.put(w, ps), d) == True{} : Bool}:
  match w:
    case Nt.Wd.ptr{t, +df, +a}: em_ptr.ok(ss, n, ds, t, df, Em.Eight(a), ps, d, h)
    case Nt.Wd.ctor{_}: h
    case Nt.Wd.odd{_}: h
    case Nt.Wd.lab{_}: h
    case Nt.Wd.rfl{}: h
    case Nt.Wd.opq{}: h
    case Nt.Wd.nil{}: h
    case Nt.Wd.nat{_}: h
    case Nt.Wd.word{_, _}: h
    case Nt.Wd.u32{_}: h
    case Nt.Wd.fun{f}: em_ref.ok(ss, n, ds, Em.Hi(Em.Kind.fun(), 0), f, ps, d, h)
    case Nt.Wd.exp{f}: em_ref.ok(ss, n, ds, Em.Hi(Em.Kind.exp(), 0), f, ps, d, h)
    case Nt.Wd.none{}: h
    case Nt.Wd.hdr{+m, f}: em_ref.ok(ss, n, ds, Em.Hi(Em.Kind.hdr(m), 0), f, ps, d, h)
    case Nt.Wd.fwd{_}: h
    case Nt.Wd.adr{_}: h
    case Nt.Wd.num{_}: h
    case Nt.Wd.slot{_, _}: h
    case Nt.Wd.raw{_}: h
    case Nt.Wd.arr{_, _, _}: h
    case Nt.Wd.flat{_, _}: h

def em_is_count_if.ok(few: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +m: Nat, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.count.if(few, m, ps), d) == True{} : Bool}:
  match few:
    case True{}: h
    case False{}: h

def em_is_count.ok(m: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.count(m, ps), d) == True{} : Bool}:
  match m:
    case 0n: h
    case 1n+(+p): em_is_count_if.ok(Nat.is_lt(p, 15n), ss, n, ds, 1n+p, ps, d, h)

def em_is_ctor.ok(s: Nt.Special, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +k: List<&2, Word(8n)>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.ctor(s, k, t, ps), d) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}: h
    case Nt.Special.succ{}: h
    case Nt.Special.wnil{}: h
    case Nt.Special.wcon{}: h
    case Nt.Special.u32{}: h
    case Nt.Special.none{}: h

def em_is_fields_if.ok(same: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +m: Nat, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.fields.if(same, m, t, ps), d) == True{} : Bool}:
  match same:
    case True{}: em_is_count.ok(m, ss, n, ds, Em.Put.either(ps), d, h)
    case False{}: em_is_count.ok(m, ss, n, ds, Em.Put.both(ps), d, h)

def em_is_fields.ok(s: Nt.Special, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +m: Nat, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.fields(s, m, t, ps), d) == True{} : Bool}:
  match s:
    case Nt.Special.none{}: em_is_count.ok(m, ss, n, ds, ps, d, h)
    case Nt.Special.zero{}: em_is_fields_if.ok(Nat.is_eq(0n, m), ss, n, ds, m, t, ps, d, h)
    case Nt.Special.succ{}: em_is_fields_if.ok(Nat.is_eq(1n, m), ss, n, ds, m, t, ps, d, h)
    case Nt.Special.wnil{}: em_is_fields_if.ok(Nat.is_eq(0n, m), ss, n, ds, m, t, ps, d, h)
    case Nt.Special.wcon{}: em_is_fields_if.ok(Nat.is_eq(2n, m), ss, n, ds, m, t, ps, d, h)
    case Nt.Special.u32{}: em_is_fields_if.ok(Nat.is_eq(1n, m), ss, n, ds, m, t, ps, d, h)

def em_is_cell_if.ok(few: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +m: Nat, +k: List<&2, Word(8n)>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.cell.if(few, m, k, ps), d) == True{} : Bool}:
  match few:
    case True{}: h
    case False{}: h

def em_is_cell.ok(m: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +k: List<&2, Word(8n)>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.cell(m, k, ps), d) == True{} : Bool}:
  match m:
    case 0n: h
    case 1n+(+p): em_is_cell_if.ok(Nat.is_lt(p, 15n), ss, n, ds, 1n+p, k, ps, d, h)

def em_is_exact_if.ok(same: Bool, s: Nt.Special, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +k: List<&2, Word(8n)>, +m: Nat, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.exact.if(same, s, k, m, t, ps), d) == True{} : Bool}:
  match same:
    case True{}:
      em_is_ctor.ok(s, ss, n, ds, k, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(m, k, Em.Put.either(Em.Put.both(ps)))))), d,
        em_is_cell.ok(m, ss, n, ds, k, Em.Put.either(Em.Put.both(ps)), d, h))
    case False{}: em_is_cell.ok(m, ss, n, ds, k, ps, d, h)

def em_is_exact.ok(s: Nt.Special, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +k: List<&2, Word(8n)>, +m: Nat, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Is.exact(s, k, m, t, ps), d) == True{} : Bool}:
  match s:
    case Nt.Special.none{}: em_is_cell.ok(m, ss, n, ds, k, ps, d, h)
    case Nt.Special.zero{}: em_is_exact_if.ok(Nat.is_eq(0n, m), Nt.Special.zero{}, ss, n, ds, k, m, t, ps, d, h)
    case Nt.Special.succ{}: em_is_exact_if.ok(Nat.is_eq(1n, m), Nt.Special.succ{}, ss, n, ds, k, m, t, ps, d, h)
    case Nt.Special.wnil{}: em_is_exact_if.ok(Nat.is_eq(0n, m), Nt.Special.wnil{}, ss, n, ds, k, m, t, ps, d, h)
    case Nt.Special.wcon{}: em_is_exact_if.ok(Nat.is_eq(2n, m), Nt.Special.wcon{}, ss, n, ds, k, m, t, ps, d, h)
    case Nt.Special.u32{}: em_is_exact_if.ok(Nat.is_eq(1n, m), Nt.Special.u32{}, ss, n, ds, k, m, t, ps, d, h)

def em_special_field.ok(s: Nt.Special, i: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Special.field(s, i, t, ps), d) == True{} : Bool}:
  match s i:
    case Nt.Special.succ{} _: h
    case Nt.Special.wcon{} 0n: h
    case Nt.Special.wcon{} 1n+_: h
    case Nt.Special.zero{} _: h
    case Nt.Special.wnil{} _: h
    case Nt.Special.u32{} _: h
    case Nt.Special.none{} _: h

def em_field.ok(s: Nt.Special, i: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Field.put(s, i, t, ps), d) == True{} : Bool}:
  match s:
    case Nt.Special.none{}: h
    case Nt.Special.zero{}:
      +hsf = em_special_field.ok(Nt.Special.zero{}, i, ss, n, ds, t, Nil{}, d, {==})
      %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Special.field(Nt.Special.zero{}, i, t, Nil{}), d), True{}, hsf) :
        {Bool.and(Bool.and(_, True{}), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}
      h
    case Nt.Special.succ{}:
      +hsf = em_special_field.ok(Nt.Special.succ{}, i, ss, n, ds, t, Nil{}, d, {==})
      %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Special.field(Nt.Special.succ{}, i, t, Nil{}), d), True{}, hsf) :
        {Bool.and(Bool.and(_, True{}), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}
      h
    case Nt.Special.wnil{}:
      +hsf = em_special_field.ok(Nt.Special.wnil{}, i, ss, n, ds, t, Nil{}, d, {==})
      %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Special.field(Nt.Special.wnil{}, i, t, Nil{}), d), True{}, hsf) :
        {Bool.and(Bool.and(_, True{}), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}
      h
    case Nt.Special.wcon{}:
      +hsf = em_special_field.ok(Nt.Special.wcon{}, i, ss, n, ds, t, Nil{}, d, {==})
      %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Special.field(Nt.Special.wcon{}, i, t, Nil{}), d), True{}, hsf) :
        {Bool.and(Bool.and(_, True{}), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}
      h
    case Nt.Special.u32{}:
      +hsf = em_special_field.ok(Nt.Special.u32{}, i, ss, n, ds, t, Nil{}, d, {==})
      %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Special.field(Nt.Special.u32{}, i, t, Nil{}), d), True{}, hsf) :
        {Bool.and(Bool.and(_, True{}), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}
      h

def em_test_mid.ok(o: Nt.Test, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Test.mid(o, t, ps), d) == True{} : Bool}:
  match o:
    case Nt.Test.rel{_}: h
    case Nt.Test.num{_}: h
    case Nt.Test.eq{}: h
    case Nt.Test.lt{}: h
    case Nt.Test.is_ctor{}: h
    case Nt.Test.ctor{_}: h
    case Nt.Test.count{_, _}: h
    case Nt.Test.exact{_, _}: h
    case Nt.Test.is_pair{}: h
    case Nt.Test.pair{_}: h
    case Nt.Test.live{}: h
    case Nt.Test.fun{}: h
    case Nt.Test.exp{}: h
    case Nt.Test.is_lab{}: h
    case Nt.Test.lab{_}: h
    case Nt.Test.same{}: h
    case Nt.Test.rfl{}: h
    case Nt.Test.nil{}: h
    case Nt.Test.con{}: h
    case Nt.Test.none{}: h
    case Nt.Test.small{}: h
    case Nt.Test.bits{}: h
    case Nt.Test.ptr{}: h
    case Nt.Test.data{}: h
    case Nt.Test.fwd{}: h
    case Nt.Test.arr{}: h

def em_rel_fin.ok(r: Nt.Rel, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Rel.fin(r, ps), d) == True{} : Bool}:
  match r:
    case Nt.Rel.eq{}: h
    case Nt.Rel.lt{}: h
    case Nt.Rel.bit{}: h

def em_test_fin.ok(o: Nt.Test, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Test.fin(o, t, ps), d) == True{} : Bool}:
  match o:
    case Nt.Test.rel{r}: em_rel_fin.ok(r, ss, n, ds, ps, d, h)
    case Nt.Test.num{_}: h
    case Nt.Test.eq{}: h
    case Nt.Test.lt{}: h
    case Nt.Test.is_ctor{}: h
    case Nt.Test.ctor{+k}: em_is_ctor.ok(Nt.Special.of(k), ss, n, ds, k, t, ps, d, h)
    case Nt.Test.count{k, m}: em_is_fields.ok(Nt.Special.of(k), ss, n, ds, m, t, ps, d, h)
    case Nt.Test.exact{+k, m}: em_is_exact.ok(Nt.Special.of(k), ss, n, ds, k, m, t, ps, d, h)
    case Nt.Test.is_pair{}: h
    case Nt.Test.pair{_}: h
    case Nt.Test.live{}: h
    case Nt.Test.fun{}: h
    case Nt.Test.exp{}: h
    case Nt.Test.is_lab{}: h
    case Nt.Test.lab{_}: h
    case Nt.Test.same{}: h
    case Nt.Test.rfl{}: h
    case Nt.Test.nil{}: h
    case Nt.Test.con{}: h
    case Nt.Test.none{}: h
    case Nt.Test.small{}: h
    case Nt.Test.bits{}: h
    case Nt.Test.ptr{}: h
    case Nt.Test.data{}: h
    case Nt.Test.fwd{}: h
    case Nt.Test.arr{}: h

def em_prim_mid.ok(p: Nt.Prim, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Prim.mid(p, ps), d) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: h
    case Nt.Prim.nat_double{}: h
    case Nt.Prim.nat_pred{}: h
    case Nt.Prim.nat_sub{}: h
    case Nt.Prim.nat_mul{}: h
    case Nt.Prim.u32_add{}: h
    case Nt.Prim.u32_sub{}: h
    case Nt.Prim.u32_mul{}: h
    case Nt.Prim.u32_div{}: h
    case Nt.Prim.u32_mod{}: h
    case Nt.Prim.nat_div{}: h
    case Nt.Prim.nat_mod{}: h
    case Nt.Prim.u32_and{}: h
    case Nt.Prim.u32_or{}: h
    case Nt.Prim.u32_xor{}: h
    case Nt.Prim.u32_not{}: h
    case Nt.Prim.u32_inc{}: h
    case Nt.Prim.u32_shl{}: h
    case Nt.Prim.u32_shr{}: h
    case Nt.Prim.u32_shln{}: h
    case Nt.Prim.u32_shrn{}: h
    case Nt.Prim.u32_to_nat{}: h
    case Nt.Prim.u32_from_nat{}: h
    case Nt.Prim.u32_fit{_}: h
    case Nt.Prim.word_u32{_}: h
    case Nt.Prim.word_nat{_}: h
    case Nt.Prim.u32_word{}: h
    case Nt.Prim.word_tail{_}: h

def em_prim_fin.ok(p: Nt.Prim, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Prim.fin(p, t, ps), d) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: h
    case Nt.Prim.nat_double{}: h
    case Nt.Prim.nat_pred{}: h
    case Nt.Prim.nat_sub{}: h
    case Nt.Prim.nat_mul{}: h
    case Nt.Prim.u32_add{}: h
    case Nt.Prim.u32_sub{}: h
    case Nt.Prim.u32_mul{}: h
    case Nt.Prim.u32_div{}: h
    case Nt.Prim.u32_mod{}: h
    case Nt.Prim.nat_div{}: h
    case Nt.Prim.nat_mod{}: h
    case Nt.Prim.u32_and{}: h
    case Nt.Prim.u32_or{}: h
    case Nt.Prim.u32_xor{}: h
    case Nt.Prim.u32_not{}: h
    case Nt.Prim.u32_inc{}: h
    case Nt.Prim.u32_shl{}: h
    case Nt.Prim.u32_shr{}: h
    case Nt.Prim.u32_shln{}: h
    case Nt.Prim.u32_shrn{}: h
    case Nt.Prim.u32_to_nat{}: h
    case Nt.Prim.u32_from_nat{}: h
    case Nt.Prim.u32_fit{_}: h
    case Nt.Prim.word_u32{_}: h
    case Nt.Prim.word_nat{_}: h
    case Nt.Prim.u32_word{}: h
    case Nt.Prim.word_tail{_}: h

def em_shift_by.ok(ok: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +o: Em.Opcode, +m: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Shift.by(ok, o, m, ps), d) == True{} : Bool}:
  match ok:
    case True{}: h
    case False{}: h

def em_op_mid.ok(o: Nt.Op, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Op.mid(o, ps), d) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: em_prim_mid.ok(p, ss, n, ds, ps, d, h)
    case Nt.Op.q1{}: h
    case Nt.Op.succ{}: h
    case Nt.Op.cons{}: h
    case Nt.Op.snoc{}: h
    case Nt.Op.to_u32{}: h
    case Nt.Op.label{}: h
    case Nt.Op.build{}: h
    case Nt.Op.odd{}: h
    case Nt.Op.data{}: h
    case Nt.Op.move{}: h
    case Nt.Op.adr{}: h
    case Nt.Op.fwd{}: h
    case Nt.Op.size{}: h
    case Nt.Op.plus{}: h
    case Nt.Op.minus{}: h
    case Nt.Op.at{}: h
    case Nt.Op.span{}: h
    case Nt.Op.add{}: h
    case Nt.Op.sub{}: h
    case Nt.Op.half{}: h
    case Nt.Op.words{}: h
    case Nt.Op.slot{}: h
    case Nt.Op.left{}: h
    case Nt.Op.right{}: h
    case Nt.Op.from{}: h
    case Nt.Op.count{}: h
    case Nt.Op.arr{}: h
    case Nt.Op.num{}: h
    case Nt.Op.mul{}: h

def em_op_fin.ok(o: Nt.Op, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +t: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Op.fin(o, t, ps), d) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: em_prim_fin.ok(p, ss, n, ds, t, ps, d, h)
    case Nt.Op.q1{}: h
    case Nt.Op.succ{}: h
    case Nt.Op.cons{}: h
    case Nt.Op.snoc{}: h
    case Nt.Op.to_u32{}: h
    case Nt.Op.label{}: h
    case Nt.Op.build{}: h
    case Nt.Op.odd{}: h
    case Nt.Op.data{}: h
    case Nt.Op.move{}: h
    case Nt.Op.adr{}: h
    case Nt.Op.fwd{}: h
    case Nt.Op.size{}: h
    case Nt.Op.plus{}: h
    case Nt.Op.minus{}: h
    case Nt.Op.at{}: h
    case Nt.Op.span{}: h
    case Nt.Op.add{}: h
    case Nt.Op.sub{}: h
    case Nt.Op.half{}: h
    case Nt.Op.words{}: h
    case Nt.Op.slot{}: h
    case Nt.Op.left{}: h
    case Nt.Op.right{}: h
    case Nt.Op.from{}: h
    case Nt.Op.count{}: h
    case Nt.Op.arr{}: h
    case Nt.Op.num{}: h
    case Nt.Op.mul{}: h

def em_put_more_if.ok(z: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +m: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Put.more.if(z, m, ps), d) == True{} : Bool}:
  match z:
    case True{}: h
    case False{}: h

def em_hp_get.ok(hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.get(hp, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, +m}: em_put_more_if.ok(U32.is_zero(m), ss, n, ds, m, ps, d, h)

def em_reg.ok(i: Nat, hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Reg.put(i, hp, ps), d) == True{} : Bool}:
  match i:
    case 0n: em_hp_get.ok(hp, ss, n, ds, ps, d, h)
    case 1n+_: h

def em_second.ok(two: Bool, y: List<&2, Em.Instr> -> List<&2, Em.Instr>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  hy: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool} -> {EmCode.depth_ok(ss, n, ds, y(ps), d) == True{} : Bool},
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Second.put(two, y, ps), d) == True{} : Bool}:
  match two:
    case True{}: hy(h)
    case False{}: h

def em_exp.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, e: Nt.Exp, +at: Em.At, +ps: List<&2, Em.Instr>, +d: Nat,
  +h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Exp.put(e, at, ps), d) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{_}: h
    case Nt.Exp.imm{w}: em_wd.ok(ss, n, ds, w, ps, d, h)
    case Nt.Exp.reg{i}: em_reg.ok(i, Em.At.hp(at), ss, n, ds, ps, d, h)
    case Nt.Exp.load{x, +i}: em_exp.ok(ss, n, ds, x, at, Em.Put.load(i, ps), d, h)
    case Nt.Exp.field{+k, x, +i}:
      em_exp.ok(ss, n, ds, x, at, Em.Field.put(Nt.Special.of(k), i, Em.At.tmp(at), ps), d,
        em_field.ok(Nt.Special.of(k), i, ss, n, ds, Em.At.tmp(at), ps, d, h))
    case Nt.Exp.byte{x, +y}:
      em_exp.ok(ss, n, ds, x, at, Em.Exp.put(y, at, Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))), d,
        em_exp.ok(ss, n, ds, y, at, Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))})), d, h))
    case Nt.Exp.op{+o, +x, +y}:
      +hf = em_op_fin.ok(o, ss, n, ds, Em.At.tmp(at), ps, d, h)
      +h2 = em_second.ok(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), ss, n, ds, Em.Op.fin(o, Em.At.tmp(at), ps), d,
        h0 => em_exp.ok(ss, n, ds, y, at, Em.Op.fin(o, Em.At.tmp(at), ps), d, h0), hf)
      +hgen = em_exp.ok(ss, n, ds, x, at, Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps))), d,
        em_op_mid.ok(o, ss, n, ds, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)), d, h2))
      Xi.op_put.elim(code => {EmCode.depth_ok(ss, n, ds, code, d) == True{} : Bool}, o, x, y, at, ps,
        +m => em_exp.ok(ss, n, ds, x, at, Em.Eight.put(m, Em.Put.add(ps)), d, h),
        +m => em_exp.ok(ss, n, ds, x, at, Em.Eight.put(m, Em.Put.sub(ps)), d, h),
        +m => em_exp.ok(ss, n, ds, x, at, Em.Shift.by(Nat.is_lt(m, 32n), Em.Opcode.shl32{}, U32.from_nat(m), ps), d,
          em_shift_by.ok(Nat.is_lt(m, 32n), ss, n, ds, Em.Opcode.shl32{}, U32.from_nat(m), ps, d, h)),
        +m => em_exp.ok(ss, n, ds, x, at, Em.Shift.by(Nat.is_lt(m, 32n), Em.Opcode.shr32{}, U32.from_nat(m), ps), d,
          em_shift_by.ok(Nat.is_lt(m, 32n), ss, n, ds, Em.Opcode.shr32{}, U32.from_nat(m), ps, d, h)),
        hgen)
    case Nt.Exp.if{+o, x, +y, +a, +b}:
      +ha = em_exp.ok(ss, n, ds, a, at, Nil{}, d, {==})
      +hb = em_exp.ok(ss, n, ds, b, at, Nil{}, d, {==})
      +hif: {EmCode.depth_ok(ss, n, ds, Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), d) == True{} : Bool} =
        (%Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Exp.put(a, at, Nil{}), d), True{}, ha) : {Bool.and(Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Exp.put(b, at, Nil{}), d)), EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool};
         %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Exp.put(b, at, Nil{}), d), True{}, hb) : {Bool.and(_, EmCode.depth_ok(ss, n, ds, ps, d)) == True{} : Bool}; h)
      +hf = em_test_fin.ok(o, ss, n, ds, Em.At.tmp(at), Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), d, hif)
      +h2 = em_second.ok(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), ss, n, ds, Em.Test.fin(o, Em.At.tmp(at), Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)), d,
        h0 => em_exp.ok(ss, n, ds, y, at, Em.Test.fin(o, Em.At.tmp(at), Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)), d, h0), hf)
      em_exp.ok(ss, n, ds, x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)))), d,
        em_test_mid.ok(o, ss, n, ds, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps))), d, h2))

def em_exps.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, es: List<&2, Nt.Exp>, +at: Em.At, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Exp.puts(es, at, ps), d) == True{} : Bool}:
  match es:
    case Nil{}: h
    case Con{e, +rest}: em_exp.ok(ss, n, ds, e, at, Em.Exp.puts(rest, at, ps), d, em_exps.ok(ss, n, ds, rest, at, ps, d, h))

def em_test.ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +o: Nt.Test, x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Test.put(o, x, y, at, ps), d) == True{} : Bool}:
  +hf = em_test_fin.ok(o, ss, n, ds, Em.At.tmp(at), ps, d, h)
  +h2 = em_second.ok(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), ss, n, ds, Em.Test.fin(o, Em.At.tmp(at), ps), d,
    h0 => em_exp.ok(ss, n, ds, y, at, Em.Test.fin(o, Em.At.tmp(at), ps), d, h0), hf)
  em_exp.ok(ss, n, ds, x, at, Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps))), d,
    em_test_mid.ok(o, ss, n, ds, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)), d, h2))

def em_flags.ok(es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +i: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Flags.put(es, hr, i, ps), d) == True{} : Bool}:
  match es:
    case Nil{}: h
    case Con{Nt.Exp.imm{_}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.loc{_}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.reg{_}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.load{_, _}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.field{_, _, _}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.byte{_, _}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.op{_, _, _}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Con{Nt.Exp.if{_, _, _, _, _}, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)

def em_flags_of.ok(t: Nt.Cell, es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +i: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Flags.of(t, es, hr, i, ps), d) == True{} : Bool}:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, rest}: em_flags.ok(rest, ss, n, ds, hr, U32.add(i, 8), ps, d, h)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}: h
    case Nt.Cell.pair{Bk.Quan.Q1{}} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.pair{Bk.Quan.Q2{}} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.ctor{_, _} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.con{} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.fun{} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.exp{} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)
    case Nt.Cell.frame{} es0: em_flags.ok(es0, ss, n, ds, hr, i, ps, d, h)

def em_new.ok(kn: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +i: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.New.put(kn, t, es, hr, i, ps), d) == True{} : Bool}:
  match kn:
    case Em.Known.no{}: em_ptr.ok(ss, n, ds, t, False{}, i, Em.Put.add(ps), d, h)
    case Em.Known.yes{}: em_ptr.ok(ss, n, ds, t, True{}, i, Em.Put.add(ps), d, h)
    case Em.Known.part{}:
      em_ptr.ok(ss, n, ds, t, False{}, i, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, hr, i, Em.Put.or(ps)))), d,
        em_flags_of.ok(t, es, ss, n, ds, hr, i, Em.Put.or(ps), d, h))

def em_args.ok(es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +at: Em.At, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Args.put(es, hr, at, ps), d) == True{} : Bool}:
  match es:
    case Nil{}: h
    case Con{e, +rest}: em_exp.ok(ss, n, ds, e, at, Em.Args.put(rest, hr, at, ps), d, em_args.ok(rest, ss, n, ds, hr, at, ps, d, h))

def em_stores.ok(es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +i: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Stores.put(es, i, ps), d) == True{} : Bool}:
  match es:
    case Nil{}: h
    case Con{_, rest}: em_stores.ok(rest, ss, n, ds, U32.add(i, 8), Con{Em.Instr.store{i}, ps}, d, h)

def em_cell_of.ok(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +at: Em.At, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Cell.put.of(hp, t, es, at, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{+hr, +i}:
      em_args.ok(es, ss, n, ds, hr, at, Em.Stores.put(es, i, Em.New.put(Em.Cell.seen(t, es), t, es, hr, i, ps)), d,
        em_stores.ok(es, ss, n, ds, i, Em.New.put(Em.Cell.seen(t, es), t, es, hr, i, ps), d,
          em_new.ok(Em.Cell.seen(t, es), t, es, ss, n, ds, hr, i, ps, d, h)))

def em_hp_save_if.ok(z: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +m: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.save.if(z, hr, m, ps), d) == True{} : Bool}:
  match z:
    case True{}: h
    case False{}: h

def em_hp_save.ok(hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.save(hp, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{+hr, +m}: em_hp_save_if.ok(U32.is_zero(m), ss, n, ds, hr, m, ps, d, h)

def em_hp_load.ok(hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.load(hp, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, _}: h

def em_hp_set.ok(hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.set(hp, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{_, _}: h

def em_hp_fill_if.ok(z: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +hr: U32, +m: U32, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.fill.if(z, hr, m, ps), d) == True{} : Bool}:
  match z:
    case True{}: h
    case False{}: h

def em_hp_fill.ok(hp: Em.Hp, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +ps: List<&2, Em.Instr>, +d: Nat,
  h: {EmCode.depth_ok(ss, n, ds, ps, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Hp.fill(hp, ps), d) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: h
    case Em.Hp.local{+hr, +m}: em_hp_fill_if.ok(U32.is_zero(m), ss, n, ds, hr, m, ps, d, h)

def fun_in.placed.if(b: Bool, +f0: Nt.Fn, +ar0: Nat, +c0: Nt.Ins, -rest: List<&2, Nt.Fun>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +f: Nt.Fn, +ar: Nat,
  ef: {Nt.Fn.is_eq(f0, f) == b : Bool},
  hhere: {Sl.At(ss, Sl.Num(n, f0)) == Some{Sl.Slot.fun{Nt.Fun{f0, ar0, c0}}} : Maybe<&2, Sl.Slot>},
  v: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{f0, ar0, c0}, u => Nt.Fun.find(rest, f)), ar)) == True{} : Bool},
  rec: {Nt.Fun.is_in(rest, f, ar) == True{} : Bool} ->
       Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}} : Maybe<&2, Sl.Slot>}>) ->
  Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}} : Maybe<&2, Sl.Slot>}>:
  match b ef v:
    case True{} ef0 v0:
      +ef_eq = Ft.fn.eq(f0, f, ef0)
      +ea_eq = K.eq.nat(ar0, ar, Ft.in.if(Nat.is_eq(ar0, ar), c0, v0))
      (c0, (%ef_eq : {Sl.At(ss, Sl.Num(n, _)) == Some{Sl.Slot.fun{Nt.Fun{_, ar, c0}}} : Maybe<&2, Sl.Slot>};
            %ea_eq : {Sl.At(ss, Sl.Num(n, f0)) == Some{Sl.Slot.fun{Nt.Fun{f0, _, c0}}} : Maybe<&2, Sl.Slot>}; hhere))
    case False{} _ v0: rec(v0)

def fun_in.placed(fs: List<&2, Nt.Fun>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +f: Nt.Fn, +ar: Nat,
  hp: Sl.Placed(fs, ss, n), hin: {Nt.Fun.is_in(fs, f, ar) == True{} : Bool}) ->
  Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}} : Maybe<&2, Sl.Slot>}>:
  match fs hp hin:
    case Nil{} _ h0: K.ff(Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}} : Maybe<&2, Sl.Slot>}>, h0)
    case Con{Nt.Fun{+f0, +ar0, +c0}, rest} hp0 h0:
      (hhere, hrest) = hp0
      fun_in.placed.if(Nt.Fn.is_eq(f0, f), f0, ar0, c0, rest, ss, n, f, ar, {==}, hhere, h0,
        hi => fun_in.placed(rest, ss, n, f, ar, hrest, hi))

def u32_to_from_nat(+i: Nat, hfit: {N.fits(32n, i) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.from_nat(i)), N.to(32n, N.from(32n, i)), i,
    Equal.trans(Nat, U32.to_nat(U32.from_nat(i)), U32.to_nat(U32{N.from(32n, i)}), N.to(32n, N.from(32n, i)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), U32.from_nat(i), U32{N.from(32n, i)}, N.u32.from(i)),
      Op.u32.to_nat.bits(U32{N.from(32n, i)})),
    N.fits.eq(32n, i, hfit))

def slot_num.fits(+ss: List<&2, Sl.Slot>, +i: Nat, +s: Sl.Slot,
  hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  hat: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  +hlt: {Nat.is_lt(i, List.length(&2, Sl.Slot, ss)) == True{} : Bool} = Va.at.lt(ss, i, s, hat)
  +hle: {Nat.is_le(i, List.length(&2, Sl.Slot, ss)) == True{} : Bool} =
    K.le.trans(i, 1n+i, List.length(&2, Sl.Slot, ss),
      (%K.add.comm(i, 1n) : {Nat.is_le(i, _) == True{} : Bool}; K.le.add(i, 1n)),
      K.lt.le(i, List.length(&2, Sl.Slot, ss), hlt))
  +h27: {N.fits(27n, i) == True{} : Bool} = N.fits.le(27n, i, List.length(&2, Sl.Slot, ss), hle, hfit)
  u32_to_from_nat(i, N.fits.more(27n, 5n, i, h27))

def fn_depth_of.placed.go(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +f: Nt.Fn, +ar: Nat,
  hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  hpair: Sigma<&2, &2, Nt.Ins, c => {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}} : Maybe<&2, Sl.Slot>}>) ->
  {fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))) == Nt.Fn.depth(f, ds) : Nat}:
  (+c, +hat) = hpair
  +eb = slot_num.fits(ss, Sl.Num(n, f), Sl.Slot.fun{Nt.Fun{f, ar, c}}, hfit, hat)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Sl.Num(n, f))), Sl.Num(n, f), eb) :
    {slot_depth_of(Sl.At(ss, _), ds) == Nt.Fn.depth(f, ds) : Nat}
  %Equal.sym(Maybe<&2, Sl.Slot>, Sl.At(ss, Sl.Num(n, f)), Some{Sl.Slot.fun{Nt.Fun{f, ar, c}}}, hat) :
    {slot_depth_of(_, ds) == Nt.Fn.depth(f, ds) : Nat}
  {==}

def fn_depth_of.placed(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ar: Nat,
  hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  hp: Sl.Placed(fs, ss, n), hin: {Nt.Fun.is_in(fs, f, ar) == True{} : Bool}) ->
  {fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))) == Nt.Fn.depth(f, ds) : Nat}:
  fn_depth_of.placed.go(ss, n, ds, f, ar, hfit, fun_in.placed(fs, ss, n, f, ar, hp, hin))

def em_type_words.ge2(+k: Nat, h: {Nat.is_le(k, Nt.Fun.limit()) == True{} : Bool}) ->
  {U32.is_ge(Em.Type.words(k), 2) == True{} : Bool}:
  +hf32: {N.fits(32n, 2n+k) == True{} : Bool} = N.fits.le(32n, 2n+k, 32770n, h, {==})
  +eb: {U32.to_nat(U32.from_nat(2n+k)) == 2n+k : Nat} = u32_to_from_nat(2n+k, hf32)
  +e2k: {Em.Type.words(k) == U32.from_nat(2n+k) : U32} = Ft.type.nat(k)
  +hle: {U32.is_le(2, Em.Type.words(k)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(2, Em.Type.words(k)), Nat.is_le(2n, U32.to_nat(Em.Type.words(k))), Wd.u32.le.to_nat_eq(2, Em.Type.words(k))) : {_ == True{} : Bool};
     %Equal.sym(U32, Em.Type.words(k), U32.from_nat(2n+k), e2k) : {Nat.is_le(2n, U32.to_nat(_)) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, eb) : {Nat.is_le(2n, _) == True{} : Bool};
     K.le.add(2n, k))
  Op.u32.le.to_ge(Em.Type.words(k), 2, hle)

def em_ins.depth_ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +w: Nat,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hp: Sl.Placed(fs, ss, n), +hbel: {Ft.Below(fs, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  c: Nt.Ins, +k: Nat, +d: Nat, +at: Em.At,
  hv: {Nt.Ins.is_valid(c, k, fs, ds, d) == True{} : Bool}) ->
  {EmCode.depth_ok(ss, n, ds, Em.Ins.put(c, U32.from_nat(k), at), d) == True{} : Bool}:
  match c hv:
    case Nt.Ins.let{+e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), at)), d,
        em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, at, hc2))
    case Nt.Ins.if{+o, +x, +y, +h_b, +m_b} +h0:
      +h1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k) && Nt.Ins.is_valid(h_b, k, fs, ds, d), Nt.Ins.is_valid(m_b, k, fs, ds, d), h0)
      +hm0 = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k) && Nt.Ins.is_valid(h_b, k, fs, ds, d), Nt.Ins.is_valid(m_b, k, fs, ds, d), h0)
      +hh0 = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k), Nt.Ins.is_valid(h_b, k, fs, ds, d), h1)
      +hh = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, h_b, k, d, at, hh0)
      +hm = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, m_b, k, d, at, hm0)
      em_test.ok(ss, n, ds, o, x, y, at, Em.Put.if(Em.Ins.put(h_b, U32.from_nat(k), at), Em.Ins.put(m_b, U32.from_nat(k), at), Nil{}), d,
        (%Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Ins.put(h_b, U32.from_nat(k), at), d), True{}, hh) : {Bool.and(Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Ins.put(m_b, U32.from_nat(k), at), d)), True{}) == True{} : Bool};
         %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Ins.put(m_b, U32.from_nat(k), at), d), True{}, hm) : {Bool.and(_, True{}) == True{} : Bool}; {==}))
    case Nt.Ins.cell{+ty, +es, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.all_valid(es, k), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      +hrest = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, Em.At.past(at, List.length(&2, Nt.Exp, es)), hc2)
      em_cell_of.ok(Em.At.hp(at), ty, es, ss, n, ds, at, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.past(at, List.length(&2, Nt.Exp, es)))), d, hrest)
    case Nt.Ins.call{+u, +es, +c2} +h0:
      +hl1 = K.and.l(Nt.Exp.all_valid(es, k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      +hc2 = K.and.r(Nt.Exp.all_valid(es, k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      +hcall = K.and.r(Nt.Exp.all_valid(es, k), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), hl1)
      +hin = K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcall)
      +hlt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcall)
      +edep = fn_depth_of.placed(ss, n, ds, fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), hfit, hp, hin)
      +hlt_u: {Nat.is_lt(fn_depth_of(ss, ds, U32.from_nat(u)), d) == True{} : Bool} = (%Equal.sym(Nat, fn_depth_of(ss, ds, U32.from_nat(u)), Nt.Fn.depth(Nt.Fn.rt{u}, ds), edep) : {Nat.is_lt(_, d) == True{} : Bool}; hlt)
      +hrest = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, Em.At.whole(at), hc2)
      em_hp_save.ok(Em.At.hp(at), ss, n, ds, Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(List.length(&2, Nt.Exp, es))}, Em.Hp.load(Em.At.hp(at), Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at))))}), d,
        em_exps.ok(ss, n, ds, es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(List.length(&2, Nt.Exp, es))}, Em.Hp.load(Em.At.hp(at), Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at))))}, d,
          (%Equal.sym(Bool, Nat.is_lt(fn_depth_of(ss, ds, U32.from_nat(u)), d), True{}, hlt_u) : {Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Hp.load(Em.At.hp(at), Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at)))), d)) == True{} : Bool};
           em_hp_load.ok(Em.At.hp(at), ss, n, ds, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at))), d, hrest))))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2} +h0:
      +hl1 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k) && Nt.Exp.is_valid(a, k) && Nt.Exp.all_valid(es, k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      +hc2 = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k) && Nt.Exp.is_valid(a, k) && Nt.Exp.all_valid(es, k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      +hcall = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(y, k) && Nt.Exp.is_valid(a, k) && Nt.Exp.all_valid(es, k), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), hl1)
      +hin = K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcall)
      +hlt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), hcall)
      +edep = fn_depth_of.placed(ss, n, ds, fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es), hfit, hp, hin)
      +hlt_u: {Nat.is_lt(fn_depth_of(ss, ds, U32.from_nat(u)), d) == True{} : Bool} = (%Equal.sym(Nat, fn_depth_of(ss, ds, U32.from_nat(u)), Nt.Fn.depth(Nt.Fn.rt{u}, ds), edep) : {Nat.is_lt(_, d) == True{} : Bool}; hlt)
      +hrest = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, Em.At.whole(at), hc2)
      +hth = em_exp.ok(ss, n, ds, a, at, Em.Hp.fill(Em.At.hp(at), Nil{}), d, em_hp_fill.ok(Em.At.hp(at), ss, n, ds, Nil{}, d, {==}))
      +hel = em_hp_save.ok(Em.At.hp(at), ss, n, ds, Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(List.length(&2, Nt.Exp, es))}, Em.Hp.load(Em.At.hp(at), Em.Need.put(Em.At.tmp(at), Nil{}))}), d,
        em_exps.ok(ss, n, ds, es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(List.length(&2, Nt.Exp, es))}, Em.Hp.load(Em.At.hp(at), Em.Need.put(Em.At.tmp(at), Nil{}))}, d,
          (%Equal.sym(Bool, Nat.is_lt(fn_depth_of(ss, ds, U32.from_nat(u)), d), True{}, hlt_u) : {Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Hp.load(Em.At.hp(at), Em.Need.put(Em.At.tmp(at), Nil{})), d)) == True{} : Bool};
           em_hp_load.ok(Em.At.hp(at), ss, n, ds, Em.Need.put(Em.At.tmp(at), Nil{}), d, {==}))))
      em_test.ok(ss, n, ds, o, x, y, at, Em.Put.if(Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at)))), d,
        (%Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), d), True{}, hth) :
           {Bool.and(Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), d)), EmCode.depth_ok(ss, n, ds, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at))), d)) == True{} : Bool};
         %Equal.sym(Bool, EmCode.depth_ok(ss, n, ds, Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), d), True{}, hel) :
           {Bool.and(_, EmCode.depth_ok(ss, n, ds, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), Em.At.whole(at))), d)) == True{} : Bool}; hrest))
    case Nt.Ins.store{+a, +j, +e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(a, k) && Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, a, at, Em.Put.wrap(Em.Exp.put(e, at, Con{Em.Instr.store{Em.Eight(j)}, Em.Ins.put(c2, U32.from_nat(k), at)})), d,
        em_exp.ok(ss, n, ds, e, at, Con{Em.Instr.store{Em.Eight(j)}, Em.Ins.put(c2, U32.from_nat(k), at)}, d,
          em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, k, d, at, hc2)))
    case Nt.Ins.set{0n, +e, +c2} h0:
      +hc2 = K.and.r(True{} && Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Em.Hp.set(Em.At.hp(at), Em.Ins.put(c2, U32.from_nat(k), Em.At.whole(at))), d,
        em_hp_set.ok(Em.At.hp(at), ss, n, ds, Em.Ins.put(c2, U32.from_nat(k), Em.At.whole(at)), d,
          em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, k, d, Em.At.whole(at), hc2)))
    case Nt.Ins.set{1n+(+ip), +e, +c2} h0:
      +hc2 = K.and.r(Nat.is_lt(1n+ip, 8n) && Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Con{Em.Instr.reg_set{U32.from_nat(1n+ip)}, Em.Ins.put(c2, U32.from_nat(k), at)}, d,
        em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, k, d, at, hc2))
    case Nt.Ins.put{+a, +x, +e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(a, k) && Nt.Exp.is_valid(x, k) && Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, a, at, Em.Exp.put(x, at, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, Con{Em.Instr.store8{}, Em.Ins.put(c2, U32.from_nat(k), at)})))), d,
        em_exp.ok(ss, n, ds, x, at, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, Con{Em.Instr.store8{}, Em.Ins.put(c2, U32.from_nat(k), at)}))), d,
          em_exp.ok(ss, n, ds, e, at, Con{Em.Instr.store8{}, Em.Ins.put(c2, U32.from_nat(k), at)}, d,
            em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, k, d, at, hc2))))
    case Nt.Ins.grow{+e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), at)))}), d,
        em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, at, hc2))
    case Nt.Ins.flat_get{+e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), at))}), d,
        em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, at, hc2))
    case Nt.Ins.flat_set{+a, +e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(a, k) && Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, a, at, Em.Put.wrap(Em.Exp.put(e, at, Con{Em.Instr.flat_store{}, Em.Ins.put(c2, U32.from_nat(k), at)})), d,
        em_exp.ok(ss, n, ds, e, at, Con{Em.Instr.flat_store{}, Em.Ins.put(c2, U32.from_nat(k), at)}, d,
          em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, k, d, at, hc2)))
    case Nt.Ins.flat_grow{+e, +c2} h0:
      +hc2 = K.and.r(Nt.Exp.is_valid(e, k), Nt.Ins.is_valid(c2, 1n+k, fs, ds, d), h0)
      em_exp.ok(ss, n, ds, e, at, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(k), Em.Ins.put(c2, U32.inc(U32.from_nat(k)), at)))}), d,
        em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c2, 1n+k, d, at, hc2))
    case Nt.Ins.jump{+f, +es} +h0:
      +hl1 = K.and.l(Nt.Exp.all_valid(es, k) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h0)
      +hle = K.and.r(Nt.Exp.all_valid(es, k) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h0)
      +hin = K.and.r(Nt.Exp.all_valid(es, k), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), hl1)
      +edep = fn_depth_of.placed(ss, n, ds, fs, f, List.length(&2, Nt.Exp, es), hfit, hp, hin)
      +hle_f: {Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d) == True{} : Bool} = (%Equal.sym(Nat, fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), Nt.Fn.depth(f, ds), edep) : {Nat.is_le(_, d) == True{} : Bool}; hle)
      em_hp_save.ok(Em.At.hp(at), ss, n, ds, Em.Exp.puts(es, at, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}), d,
        em_exps.ok(ss, n, ds, es, at, Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}, d,
          (%Equal.sym(Bool, Nat.is_le(fn_depth_of(ss, ds, U32.from_nat(Sl.Num(n, f))), d), True{}, hle_f) : {Bool.and(_, True{}) == True{} : Bool}; {==})))
    case Nt.Ins.goto{+e, +es} +h0:
      +hl1 = K.and.l(Nt.Exp.is_valid(e, k) && Nt.Exp.all_valid(es, k) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0)
      +hlim = K.and.r(Nt.Exp.is_valid(e, k) && Nt.Exp.all_valid(es, k) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0)
      +hany = K.and.r(Nt.Exp.is_valid(e, k) && Nt.Exp.all_valid(es, k), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), hl1)
      +har_lt = Ft.takes(fs, List.length(&2, Nt.Exp, es), w, hany, hbel)
      +har_w = K.le.trans(List.length(&2, Nt.Exp, es), 1n+List.length(&2, Nt.Exp, es), w,
        (%K.add.comm(List.length(&2, Nt.Exp, es), 1n) : {Nat.is_le(List.length(&2, Nt.Exp, es), _) == True{} : Bool}; K.le.add(List.length(&2, Nt.Exp, es), 1n)),
        K.lt.le(List.length(&2, Nt.Exp, es), w, har_lt))
      +har_le = K.le.trans(List.length(&2, Nt.Exp, es), w, Nt.Fun.limit(), har_w, hw)
      +hge2 = em_type_words.ge2(List.length(&2, Nt.Exp, es), har_le)
      em_hp_save.ok(Em.At.hp(at), ss, n, ds, Em.Exp.puts(es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), d,
        em_exps.ok(ss, n, ds, es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), d,
          em_exp.ok(ss, n, ds, e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), d,
            (%Equal.sym(Bool, U32.is_ge(Em.Type.words(List.length(&2, Nt.Exp, es)), 2), True{}, hge2) : {Bool.and(Bool.and(_, Nat.is_le(Nt.Call.limit(), d)), True{}) == True{} : Bool};
             %Equal.sym(Bool, Nat.is_le(Nt.Call.limit(), d), True{}, hlim) : {Bool.and(_, True{}) == True{} : Bool}; {==}))))
    case Nt.Ins.ret{+e} _:
      em_hp_save.ok(Em.At.hp(at), ss, n, ds, Em.Exp.put(e, at, Nil{}), d, em_exp.ok(ss, n, ds, e, at, Nil{}, d, {==}))
    case Nt.Ins.trap{} _: {==}

def em_fun_body.ok(r: Em.Seen, +t: U32, +k0: Nat, +c0: Nt.Ins,
  +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +w: Nat, +d: Nat,
  +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hp: Sl.Placed(fs, ss, n), +hbel: {Ft.Below(fs, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  hv: {Nt.Ins.is_valid(c0, k0, fs, ds, d) == True{} : Bool}) ->
  {Instrs.depth_ok(ss, ds, WFunc.body(F.Fn.func(Lo.Low.fn(Em.Fun.body(r, t, U32.from_nat(k0), c0), n))), d) == True{} : Bool}:
  match r:
    case Em.Seen{+m, False{}}:
      +hem = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c0, k0, d, Em.At{m, Em.Hp.global{}}, hv)
      as_code.ok(ss, ds, Lo.Low.code(Em.Ins.put(c0, U32.from_nat(k0), Em.At{m, Em.Hp.global{}}), n), Nil{}, d,
        low_code.ok(ss, n, ds, Em.Ins.put(c0, U32.from_nat(k0), Em.At{m, Em.Hp.global{}}), d, hem), {==})
    case Em.Seen{+m, True{}}:
      +hloc = U32.inc(m)
      +hem = em_ins.depth_ok(ss, n, ds, fs, w, hfit, hp, hbel, hw, c0, k0, d, Em.At{m, Em.Hp.local{hloc, 0}}, hv)
      as_code.ok(ss, ds, Lo.Low.code(Con{Em.Instr.reg{0}, Em.Put.set(hloc, Em.Ins.put(c0, U32.from_nat(k0), Em.At{m, Em.Hp.local{hloc, 0}}))}, n), Nil{}, d,
        low_code.ok(ss, n, ds, Con{Em.Instr.reg{0}, Em.Put.set(hloc, Em.Ins.put(c0, U32.from_nat(k0), Em.At{m, Em.Hp.local{hloc, 0}}))}, d, hem), {==})

def Slot.fun_get(s: Sl.Slot, d: Nt.Fun) -> Nt.Fun:
  match s:
    case Sl.Slot.fun{x}: x
    case _: d

def Slot.is_fun(ms: Maybe<&2, Sl.Slot>) -> Bool:
  match ms:
    case Some{Sl.Slot.fun{_}}: True{}
    case _: False{}

def from.at(ss: List<&2, Sl.Slot>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>,
  hfr: Sl.From(ss, fs), hat: {Sl.At(ss, i) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}) -> Sl.In(d, fs):
  match ss i hfr hat:
    case Nil{} _ _ h0: K.none.some(Sl.Slot, Sl.In(d, fs), Sl.Slot.fun{d}, h0)
    case Con{Sl.Slot.fun{+d0}, _} 0n hfr0 h0:
      (hin, _) = hfr0
      +ed: {d0 == d : Nt.Fun} = Equal.cong(Sl.Slot, Nt.Fun, s => Slot.fun_get(s, d), Sl.Slot.fun{d0}, Sl.Slot.fun{d}, K.some.inj(Sl.Slot, Sl.Slot.fun{d0}, Sl.Slot.fun{d}, h0))
      %ed : Sl.In(_, fs)
      hin
    case Con{Sl.Slot.fun{_}, rest} 1n+j hfr0 h0:
      (_, hrest) = hfr0
      from.at(rest, j, d, fs, hrest, h0)
    case Con{Sl.Slot.alloc{}, _} 0n _ h0: K.ff(Sl.In(d, fs), Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), Some{Sl.Slot.alloc{}}, Some{Sl.Slot.fun{d}}, h0))
    case Con{Sl.Slot.alloc{}, rest} 1n+j hrest h0: from.at(rest, j, d, fs, hrest, h0)
    case Con{Sl.Slot.run{}, _} 0n _ h0: K.ff(Sl.In(d, fs), Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), Some{Sl.Slot.run{}}, Some{Sl.Slot.fun{d}}, h0))
    case Con{Sl.Slot.run{}, rest} 1n+j hrest h0: from.at(rest, j, d, fs, hrest, h0)
    case Con{Sl.Slot.save{}, _} 0n _ h0: K.ff(Sl.In(d, fs), Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), Some{Sl.Slot.save{}}, Some{Sl.Slot.fun{d}}, h0))
    case Con{Sl.Slot.save{}, rest} 1n+j hrest h0: from.at(rest, j, d, fs, hrest, h0)
    case Con{Sl.Slot.load{}, _} 0n _ h0: K.ff(Sl.In(d, fs), Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), Some{Sl.Slot.load{}}, Some{Sl.Slot.fun{d}}, h0))
    case Con{Sl.Slot.load{}, rest} 1n+j hrest h0: from.at(rest, j, d, fs, hrest, h0)
    case Con{Sl.Slot.empty{}, _} 0n _ h0: K.ff(Sl.In(d, fs), Equal.cong(Maybe<&2, Sl.Slot>, Bool, m => Slot.is_fun(m), Some{Sl.Slot.empty{}}, Some{Sl.Slot.fun{d}}, h0))
    case Con{Sl.Slot.empty{}, rest} 1n+j hrest h0: from.at(rest, j, d, fs, hrest, h0)

def FunValidProp(d: Nt.Fun, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  match d:
    case Nt.Fun{f, k, c}: {Nt.Ins.is_valid(c, k, fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}

def all_valid.at(gs: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  hav: {Nt.Fun.all_valid(gs, fs, ds) == True{} : Bool}, hget: {List.get(&2, Nt.Fun, gs, i) == Some{d} : Maybe<&2, Nt.Fun>}) ->
  FunValidProp(d, fs, ds):
  match gs i hav hget:
    case Nil{} _ _ h0: K.none.some(Nt.Fun, FunValidProp(d, fs, ds), d, h0)
    case Con{Nt.Fun{+f0, +k0, +c0}, +rest} 0n h1 h0:
      +ed: {Nt.Fun{f0, k0, c0} == d : Nt.Fun} = K.some.inj(Nt.Fun, Nt.Fun{f0, k0, c0}, d, h0)
      %ed : FunValidProp(_, fs, ds)
      K.and.r(Nat.is_lt(k0, Nt.Fun.limit()), Nt.Ins.is_valid(c0, k0, fs, ds, Nt.Fn.depth(f0, ds)),
        K.and.l(Nat.is_lt(k0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, k0, fs, ds, Nt.Fn.depth(f0, ds)), Nt.Fun.all_valid(rest, fs, ds), h1))
    case Con{Nt.Fun{+f0, +k0, +c0}, rest} 1n+j h1 h0:
      +hrest = K.and.r(Nat.is_lt(k0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, k0, fs, ds, Nt.Fn.depth(f0, ds)), Nt.Fun.all_valid(rest, fs, ds), h1)
      all_valid.at(rest, j, d, fs, ds, hrest, h0)

def slots_at.funcs(ss: List<&2, Sl.Slot>, i: Nat, +n: Nu.Nums) ->
  {List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), i) == Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, i)) : Maybe<&2, Sx.Wasm.Func>}:
  match ss i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+j: slots_at.funcs(rest, j, n)

def slots_depth_ok.fun(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +func: Sx.Wasm.Func, +f0: Nt.Fn, +k0: Nat, +c0: Nt.Ins,
  +hpl: Sl.Placed(fs, ss, n), +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hbel: {Ft.Below(fs, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hav: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
  ef0: {F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{f0, k0, c0}), n)) == func : Sx.Wasm.Func},
  hin: Sl.In(Nt.Fun{f0, k0, c0}, fs)) ->
  {Instrs.depth_ok(ss, ds, WFunc.body(func), Nt.Fn.depth(f0, ds)) == True{} : Bool}:
  (idx, hget_f) = hin
  +hv0: {Nt.Ins.is_valid(c0, k0, fs, ds, Nt.Fn.depth(f0, ds)) == True{} : Bool} = all_valid.at(fs, idx, Nt.Fun{f0, k0, c0}, fs, ds, hav, hget_f)
  +hbody = em_fun_body.ok(Em.Ins.seen(c0, U32.from_nat(k0), Em.Seen{0, False{}}), Em.Type.words(k0), k0, c0, ss, n, ds, fs, w, Nt.Fn.depth(f0, ds), hfit, hpl, hbel, hw, hv0)
  %ef0 : {Instrs.depth_ok(ss, ds, WFunc.body(_), Nt.Fn.depth(f0, ds)) == True{} : Bool}
  hbody

def slots_depth_ok.case(ms: Maybe<&2, Sl.Slot>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +u: U32, +func: Sx.Wasm.Func,
  +hpl: Sl.Placed(fs, ss, n), +hfr: Sl.From(ss, fs), +hfit: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +hbel: {Ft.Below(fs, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hav: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
  ems: {Sl.At(ss, U32.to_nat(u)) == ms : Maybe<&2, Sl.Slot>},
  emap: {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), ms) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  hdu14: {Nat.is_le(slot_depth_of(ms, ds), 14n) == True{} : Bool}) ->
  {Instrs.depth_ok(ss, ds, WFunc.body(func), slot_depth_of(ms, ds)) == True{} : Bool}:
  match ms ems emap hdu14:
    case None{} _ em0 _: K.none.some(Sx.Wasm.Func, {Instrs.depth_ok(ss, ds, WFunc.body(func), 15n) == True{} : Bool}, func, em0)
    case Some{Sl.Slot.alloc{}} _ _ h15: K.ff({Instrs.depth_ok(ss, ds, WFunc.body(func), 15n) == True{} : Bool}, h15)
    case Some{Sl.Slot.run{}} _ _ h15: K.ff({Instrs.depth_ok(ss, ds, WFunc.body(func), 15n) == True{} : Bool}, h15)
    case Some{Sl.Slot.save{}} _ _ h15: K.ff({Instrs.depth_ok(ss, ds, WFunc.body(func), 15n) == True{} : Bool}, h15)
    case Some{Sl.Slot.load{}} _ _ h15: K.ff({Instrs.depth_ok(ss, ds, WFunc.body(func), 15n) == True{} : Bool}, h15)
    case Some{Sl.Slot.empty{}} _ em0 _:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Sl.Slot.body(Sl.Slot.empty{}), n)), func, em0)
      %ef0 : {Instrs.depth_ok(ss, ds, WFunc.body(_), 0n) == True{} : Bool}
      {==}
    case Some{Sl.Slot.fun{Nt.Fun{+f0, +k0, +c0}}} hat em0 _:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Em.Fun.put(Nt.Fun{f0, k0, c0}), n)), func, em0)
      slots_depth_ok.fun(ss, n, w, fs, ds, func, f0, k0, c0, hpl, hfit, hbel, hw, hav, ef0, from.at(ss, U32.to_nat(u), Nt.Fun{f0, k0, c0}, fs, hfr, hat))

def slots_depth_ok.of(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +fx: Ex.Wasm.Fixed, +efx_f: {Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
  +hgood: Sl.Good(Sl.Linked{ss, n, w, a, r, ns}, fs), +hval: Fi.Valid(fs, ds)) ->
  Slots.depth_ok(ss, n, ds, fx):
  (_, (+hpl, (+hfr, (_, (_, (+hfit, (+hbel, (+hw, _)))))))) = hgood
  (+hav, _) = hval
  +u => +func => efunc => hdu14 =>
    +eget: {List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)) == Some{func} : Maybe<&2, Sx.Wasm.Func>} =
      Equal.trans(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), Some{func},
        Equal.trans(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), List.get(&2, Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.to_nat(u)), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u),
          Equal.cong(List<&2, Sx.Wasm.Func>, Maybe<&2, Sx.Wasm.Func>, z => List.get(&2, Sx.Wasm.Func, z, U32.to_nat(u)), F.Fns.funcs(Sl.Slots.fns(ss, n)), Ex.Wasm.Fixed.funcs(fx), Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), F.Fns.funcs(Sl.Slots.fns(ss, n)), efx_f)),
          Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), List.get(&2, Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.to_nat(u)), Sm.at.get(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u))),
        efunc)
    +emap: {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))) == Some{func} : Maybe<&2, Sx.Wasm.Func>} =
      Equal.trans(Maybe<&2, Sx.Wasm.Func>, Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))),
        List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Some{func},
        Equal.sym(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))), slots_at.funcs(ss, U32.to_nat(u), n)), eget)
    slots_depth_ok.case(Sl.At(ss, U32.to_nat(u)), ss, n, w, fs, ds, u, func, hpl, hfr, hfit, hbel, hw, hav, {==}, emap, hdu14)

def canon_count.at(m: Nat, +k: Nat, i: Nat, +c: U32, h: {List.get(&2, U32, Ar.Count(m, k), i) == Some{c} : Maybe<&2, U32>}) ->
  {c == U32.from_nat(Nat.add(k, i)) : U32}:
  match m i h:
    case 0n _ h0: K.none.some(U32, {c == U32.from_nat(Nat.add(k, i)) : U32}, c, h0)
    case 1n+_ 0n h0:
      Equal.trans(U32, c, U32.from_nat(k), U32.from_nat(Nat.add(k, 0n)),
        Equal.sym(U32, U32.from_nat(k), c, K.some.inj(U32, U32.from_nat(k), c, h0)),
        Equal.cong(Nat, U32, z => U32.from_nat(z), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k))))
    case 1n+mp 1n+(+ip) h0:
      Equal.trans(U32, c, U32.from_nat(Nat.add(1n+k, ip)), U32.from_nat(Nat.add(k, 1n+ip)),
        canon_count.at(mp, 1n+k, ip, c, h0),
        Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(1n+k, ip), Nat.add(k, 1n+ip), Equal.sym(Nat, Nat.add(k, 1n+ip), Nat.add(1n+k, ip), K.add.succ(k, ip))))

def u32_eq_of_true(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  +hcmp: {Cmp.is_eq(Nat.cmp(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(b), N.to(32n, H.bits(b)), Op.u32.to_nat.bits(b)) : {Cmp.is_eq(Nat.cmp(U32.to_nat(a), _)) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(a), N.to(32n, H.bits(a)), Op.u32.to_nat.bits(a)) : {Cmp.is_eq(Nat.cmp(_, N.to(32n, H.bits(b)))) == True{} : Bool};
     %Q.cmp.to(32n, H.bits(a), H.bits(b)) : {Cmp.is_eq(_) == True{} : Bool};
     %Op.u32.cmp.bits(a, b) : {Cmp.is_eq(_) == True{} : Bool}; h)
  +enat: {U32.to_nat(a) == U32.to_nat(b) : Nat} = K.eq.nat(U32.to_nat(a), U32.to_nat(b), hcmp)
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Op.u32.from_to_nat(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), enat),
      Op.u32.from_to_nat(b)))

def is_same.count_ge2_ne_01.go(m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, +w: Nat, +ft: U32, +t: U32,
  +ht2: {U32.is_ge(t, 2) == True{} : Bool}, +hft: {U32.is_lt(ft, 2) == True{} : Bool},
  e1: {Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), ft) == m1 : Maybe<&2, U32>},
  e2: {Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), t) == m2 : Maybe<&2, U32>},
  h: {Ex.Wasm.is_same.of(m1, m2) == True{} : Bool}) -> Empty:
  match m1 m2 e1 e2 h:
    case None{} _ _ _ h0: K.ff(Empty, h0)
    case Some{_} None{} _ _ h0: K.ff(Empty, h0)
    case Some{+c1} Some{+c2} e10 e20 h0:
      +ec1 = canon_count.at(2n+w, 0n, U32.to_nat(ft), c1, Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(ft)), Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), ft), Some{c1}, Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), ft), List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(ft)), Sm.at.get(U32, Ar.Count(2n+w, 0n), ft)), e10))
      +ec2 = canon_count.at(2n+w, 0n, U32.to_nat(t), c2, Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(t)), Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), t), Some{c2}, Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), t), List.get(&2, U32, Ar.Count(2n+w, 0n), U32.to_nat(t)), Sm.at.get(U32, Ar.Count(2n+w, 0n), t)), e20))
      +eq12: {c1 == c2 : U32} = u32_eq_of_true(c1, c2, h0)
      +eft_t: {ft == t : U32} =
        Equal.trans(U32, ft, U32.from_nat(U32.to_nat(ft)), t,
          Equal.sym(U32, U32.from_nat(U32.to_nat(ft)), ft, V.back(ft)),
          Equal.trans(U32, U32.from_nat(U32.to_nat(ft)), U32.from_nat(U32.to_nat(t)), t,
            Equal.trans(U32, U32.from_nat(U32.to_nat(ft)), c1, U32.from_nat(U32.to_nat(t)),
              Equal.sym(U32, c1, U32.from_nat(U32.to_nat(ft)), ec1),
              Equal.trans(U32, c1, c2, U32.from_nat(U32.to_nat(t)), eq12, ec2)),
            V.back(t)))
      +hlt2: {U32.is_lt(t, 2) == True{} : Bool} = (%eft_t : {U32.is_lt(_, 2) == True{} : Bool}; hft)
      +hle2: {U32.is_le(2, t) == True{} : Bool} = Op.u32.ge.to_le(t, 2, ht2)
      K.ff(Empty, Op.u32.le_lt_lt(2, t, 2, hle2, hlt2))

def is_same.count_ge2_ne_01(+w: Nat, +ft: U32, +t: U32,
  +ht2: {U32.is_ge(t, 2) == True{} : Bool}, +hft: {U32.is_lt(ft, 2) == True{} : Bool},
  h: {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), ft, t) == True{} : Bool}) -> Empty:
  is_same.count_ge2_ne_01.go(Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), ft), Ex.Wasm.at(U32, Ar.Count(2n+w, 0n), t), w, ft, t, ht2, hft, {==}, {==}, h)

def fn_depth.le14(f: Nt.Fn, +ds: List<&2, Nat>) -> {Nat.is_le(Nt.Fn.depth(f, ds), 14n) == True{} : Bool}:
  match f:
    case Nt.Fn.rt{u}:
      Sm.nat.min.le_r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u), 14n), 14n)
    case Nt.Fn.def{_, _, _}: {==}

def slots_indirect_ok.case(ms: Maybe<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +ds: List<&2, Nat>, +t: U32, +func: Sx.Wasm.Func,
  +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  emap: {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), ms) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  esame_c: {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(func), t) == True{} : Bool}) ->
  {Nat.is_le(slot_depth_of(ms, ds), 14n) == True{} : Bool}:
  match ms emap:
    case None{} em0: K.none.some(Sx.Wasm.Func, {Nat.is_le(15n, 14n) == True{} : Bool}, func, em0)
    case Some{Sl.Slot.fun{Nt.Fun{f0, _, _}}} _: fn_depth.le14(f0, ds)
    case Some{Sl.Slot.empty{}} _: {==}
    case Some{Sl.Slot.alloc{}} em0:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.alloc(), n)), func, em0)
      Empty.absurd({Nat.is_le(15n, 14n) == True{} : Bool}, is_same.count_ge2_ne_01(w, 0, t, ht2, {==}, (%Equal.sym(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.alloc(), n)), func, ef0) : {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(_), t) == True{} : Bool}; esame_c)))
    case Some{Sl.Slot.run{}} em0:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.run(), n)), func, em0)
      Empty.absurd({Nat.is_le(15n, 14n) == True{} : Bool}, is_same.count_ge2_ne_01(w, 1, t, ht2, {==}, (%Equal.sym(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.run(), n)), func, ef0) : {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(_), t) == True{} : Bool}; esame_c)))
    case Some{Sl.Slot.save{}} em0:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.save(), n)), func, em0)
      Empty.absurd({Nat.is_le(15n, 14n) == True{} : Bool}, is_same.count_ge2_ne_01(w, 0, t, ht2, {==}, (%Equal.sym(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.save(), n)), func, ef0) : {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(_), t) == True{} : Bool}; esame_c)))
    case Some{Sl.Slot.load{}} em0:
      +ef0 = K.some.inj(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.load(), n)), func, em0)
      Empty.absurd({Nat.is_le(15n, 14n) == True{} : Bool}, is_same.count_ge2_ne_01(w, 0, t, ht2, {==}, (%Equal.sym(Sx.Wasm.Func, F.Fn.func(Lo.Low.fn(Md.Export.load(), n)), func, ef0) : {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(_), t) == True{} : Bool}; esame_c)))

def slots_indirect_ok.of(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +ds: List<&2, Nat>,
  +fx: Ex.Wasm.Fixed,
  +efx_f: {Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
  +efx_c: {Ex.Wasm.Fixed.canon(fx) == Ar.Count(2n+w, 0n) : List<&2, U32>}) ->
  Slots.indirect_ok(ss, ds, fx):
  +u => +t => +func => ht2 => efunc => esame =>
    +eget: {List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)) == Some{func} : Maybe<&2, Sx.Wasm.Func>} =
      Equal.trans(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), Some{func},
        Equal.trans(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), List.get(&2, Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.to_nat(u)), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u),
          Equal.cong(List<&2, Sx.Wasm.Func>, Maybe<&2, Sx.Wasm.Func>, z => List.get(&2, Sx.Wasm.Func, z, U32.to_nat(u)), F.Fns.funcs(Sl.Slots.fns(ss, n)), Ex.Wasm.Fixed.funcs(fx), Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), F.Fns.funcs(Sl.Slots.fns(ss, n)), efx_f)),
          Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), List.get(&2, Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), U32.to_nat(u)), Sm.at.get(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u))),
        efunc)
    +emap: {Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))) == Some{func} : Maybe<&2, Sx.Wasm.Func>} =
      Equal.trans(Maybe<&2, Sx.Wasm.Func>, Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))),
        List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Some{func},
        Equal.sym(Maybe<&2, Sx.Wasm.Func>, List.get(&2, Sx.Wasm.Func, F.Fns.funcs(Sl.Slots.fns(ss, n)), U32.to_nat(u)), Maybe.map(&2, Sl.Slot, Sx.Wasm.Func, s => F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n)), Sl.At(ss, U32.to_nat(u))), slots_at.funcs(ss, U32.to_nat(u), n)), eget)
    +esame_c: {Ex.Wasm.is_same(Ar.Count(2n+w, 0n), WFunc.type(func), t) == True{} : Bool} =
      (%efx_c : {Ex.Wasm.is_same(_, WFunc.type(func), t) == True{} : Bool}; esame)
    slots_indirect_ok.case(Sl.At(ss, U32.to_nat(u)), n, w, ds, t, func, ht2, emap, esame_c)

def DepthBundle(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed) -> Data:
  Sigma<&2, &2, Nat, w =>
  Sigma<&2, &2, Nat, a =>
  Sigma<&2, &2, Nat, r =>
  Sigma<&2, &2, Bs(), ns =>
  Sigma<&2, &2, List<&2, Nt.Fun>, fs =>
    K.P2({Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
    K.P2({Ex.Wasm.Fixed.canon(fx) == Ar.Count(2n+w, 0n) : List<&2, U32>},
    K.P2(Sl.Good(Sl.Linked{ss, n, w, a, r, ns}, fs),
         Fi.Valid(fs, ds))))>>>>>

def depth_bundle.depth_ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  db: DepthBundle(ss, n, ds, fx)) -> Slots.depth_ok(ss, n, ds, fx):
  (+w, (+a, (+r, (+ns, (+fs, (+efx_f, (_, (hgood, hval)))))))) = db
  slots_depth_ok.of(ss, n, w, a, r, ns, fs, ds, fx, efx_f, hgood, hval)

def depth_bundle.indirect_ok(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  db: DepthBundle(ss, n, ds, fx)) -> Slots.indirect_ok(ss, ds, fx):
  (+w, (_, (_, (_, (_, (+efx_f, (+efx_c, _))))))) = db
  slots_indirect_ok.of(ss, n, w, ds, fx, efx_f, efx_c)

def labels.depth_ok.drop.go(lp: Maybe<&2, List<&2, Sx.Wasm.Instr>>, cs: List<&2, Sx.Wasm.Catch>,
  +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +ar: Nat, +cont: List<&2, Sx.Wasm.Instr>, +h: Nat, +rest: List<&2, Ex.Wasm.Label>, +p: Nat, +d: Nat,
  h0: {Labels.depth_ok(ss, ds, Con{Ex.Wasm.Label{ar, lp, cont, h, cs}, rest}, d) == True{} : Bool},
  rec: {Labels.depth_ok(ss, ds, rest, d) == True{} : Bool} -> {Labels.depth_ok(ss, ds, List.drop(&2, Ex.Wasm.Label, rest, p), d) == True{} : Bool}) ->
  {Labels.depth_ok(ss, ds, List.drop(&2, Ex.Wasm.Label, rest, p), d) == True{} : Bool}:
  match lp cs h0:
    case None{} Nil{} h1:
      rec(K.and.r(Instrs.depth_ok(ss, ds, cont, d), Labels.depth_ok(ss, ds, rest, d), h1))
    case Some{_} _ h1: K.ff({Labels.depth_ok(ss, ds, List.drop(&2, Ex.Wasm.Label, rest, p), d) == True{} : Bool}, h1)
    case None{} Con{_, _} h1: K.ff({Labels.depth_ok(ss, ds, List.drop(&2, Ex.Wasm.Label, rest, p), d) == True{} : Bool}, h1)

def labels.depth_ok.drop(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, lbs: List<&2, Ex.Wasm.Label>, n: Nat, +d: Nat,
  hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool}) ->
  {Labels.depth_ok(ss, ds, List.drop(&2, Ex.Wasm.Label, lbs, n), d) == True{} : Bool}:
  match lbs n hl:
    case _ 0n h0: h0
    case Nil{} 1n+_ _: {==}
    case Con{Ex.Wasm.Label{+ar, lp, +cont, +h, cs}, +rest} 1n+(+p) h0:
      labels.depth_ok.drop.go(lp, cs, ss, ds, ar, cont, h, rest, p, d, h0, hr => labels.depth_ok.drop(ss, ds, rest, p, d, hr))

def plain.no_oos(p: Ex.Wasm.Plain, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.plain(p, rest, lbs, res, locs), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match p:
    case Ex.Wasm.Plain.ok{+stk2, +s2}:
      +hf2: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{rest, lbs, res, stk2, locs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, rest, d), True{}, hr) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool}; hl)
      ih(Con{Ex.Wasm.Frame{rest, lbs, res, stk2, locs}, callers}, s2, cs, (d, (hf2, (hd, hc))), hcs, ws_e, cs_e)
    case Ex.Wasm.Plain.trap{+s2}:
      trap_ne_oos(s2, cs, ws_e, cs_e)

def step_br.nil(callers: List<&2, Ex.Wasm.Frame>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +res: Nat, +stk: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.Step.done{Ex.Wasm.results(stk, res), s}, callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match callers hc:
    case Nil{} _:
      done_ne_oos(Ex.Wasm.results(stk, res), s, cs, 1n+n_vm, ws_e, cs_e)
    case Con{Ex.Wasm.Frame{+c2, +l2, +r2, +k2, +o2}, +rest_c} hc0:
      (+d2, (+hf2, (+hd2, hc2))) = hc0
      ih(Con{Ex.Wasm.Frame{c2, l2, r2, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, Ex.Wasm.results(stk, res)), k2), o2}, rest_c}, s, cs, (d2, (hf2, (hd2, hc2))), hcs, ws_e, cs_e)

def step_br.con(lp: Maybe<&2, List<&2, Sx.Wasm.Instr>>, cs_l: List<&2, Sx.Wasm.Catch>,
  +ar: Nat, +cont: List<&2, Sx.Wasm.Instr>, +h: Nat, +rest_l: List<&2, Ex.Wasm.Label>,
  +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +res: Nat, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  h0: {Labels.depth_ok(ss, ds, Con{Ex.Wasm.Label{ar, lp, cont, h, cs_l}, rest_l}, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.br(Con{Ex.Wasm.Label{ar, lp, cont, h, cs_l}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match lp cs_l h0:
    case None{} Nil{} +h1:
      +hcont = K.and.l(Instrs.depth_ok(ss, ds, cont, d), Labels.depth_ok(ss, ds, rest_l, d), h1)
      +hrest = K.and.r(Instrs.depth_ok(ss, ds, cont, d), Labels.depth_ok(ss, ds, rest_l, d), h1)
      +kept: List<&2, Sx.Wasm.Value> = List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, ar), List.drop(&2, Sx.Wasm.Value, stk, Nat.sub(List.length(&2, Sx.Wasm.Value, stk), h)))
      +hf2: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{cont, rest_l, res, kept, locs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, cont, d), True{}, hcont) : {Bool.and(_, Labels.depth_ok(ss, ds, rest_l, d)) == True{} : Bool}; hrest)
      ih(Con{Ex.Wasm.Frame{cont, rest_l, res, kept, locs}, callers}, s, cs, (d, (hf2, (hd, hc))), hcs, ws_e, cs_e)
    case Some{+lp0} _ h1: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.br(Con{Ex.Wasm.Label{ar, Some{lp0}, cont, h, cs_l}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h1)
    case None{} Con{+c0, +cr} h1: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.br(Con{Ex.Wasm.Label{ar, None{}, cont, h, Con{c0, cr}}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h1)

def step_br.no_oos(lbs_d: List<&2, Ex.Wasm.Label>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +res: Nat, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hl: {Labels.depth_ok(ss, ds, lbs_d, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.br(lbs_d, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match lbs_d hl:
    case Nil{} _: step_br.nil(callers, ss, ds, fx, f_rem, n_vm, res, stk, s, cs, hc, ih, hcs, ws_e, cs_e)
    case Con{Ex.Wasm.Label{+ar, lp, +cont, +h, cs_l}, +rest_l} h0:
      step_br.con(lp, cs_l, ar, cont, h, rest_l, ss, ds, fx, f_rem, n_vm, res, stk, locs, s, callers, cs, d, h0, hd, hc, ih, hcs, ws_e, cs_e)

def step_end.con(lp: Maybe<&2, List<&2, Sx.Wasm.Instr>>, cs_l: List<&2, Sx.Wasm.Catch>,
  +ar: Nat, +cont: List<&2, Sx.Wasm.Instr>, +h: Nat, +rest_l: List<&2, Ex.Wasm.Label>,
  +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +res: Nat, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  h0: {Labels.depth_ok(ss, ds, Con{Ex.Wasm.Label{ar, lp, cont, h, cs_l}, rest_l}, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.end(Con{Ex.Wasm.Label{ar, lp, cont, h, cs_l}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match lp cs_l h0:
    case None{} Nil{} +h1:
      +hcont = K.and.l(Instrs.depth_ok(ss, ds, cont, d), Labels.depth_ok(ss, ds, rest_l, d), h1)
      +hrest = K.and.r(Instrs.depth_ok(ss, ds, cont, d), Labels.depth_ok(ss, ds, rest_l, d), h1)
      +hf2: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{cont, rest_l, res, stk, locs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, cont, d), True{}, hcont) : {Bool.and(_, Labels.depth_ok(ss, ds, rest_l, d)) == True{} : Bool}; hrest)
      ih(Con{Ex.Wasm.Frame{cont, rest_l, res, stk, locs}, callers}, s, cs, (d, (hf2, (hd, hc))), hcs, ws_e, cs_e)
    case Some{+lp0} _ h1: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.end(Con{Ex.Wasm.Label{ar, Some{lp0}, cont, h, cs_l}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h1)
    case None{} Con{+c0, +cr} h1: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.end(Con{Ex.Wasm.Label{ar, None{}, cont, h, Con{c0, cr}}, rest_l}, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h1)

def step_end.no_oos(lbs_d: List<&2, Ex.Wasm.Label>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +res: Nat, +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hl: {Labels.depth_ok(ss, ds, lbs_d, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.end(lbs_d, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match lbs_d hl:
    case Nil{} _: step_br.nil(callers, ss, ds, fx, f_rem, n_vm, res, stk, s, cs, hc, ih, hcs, ws_e, cs_e)
    case Con{Ex.Wasm.Label{+ar, lp, +cont, +h, cs_l}, +rest_l} h0:
      step_end.con(lp, cs_l, ar, cont, h, rest_l, ss, ds, fx, f_rem, n_vm, res, stk, locs, s, callers, cs, d, h0, hd, hc, ih, hcs, ws_e, cs_e)

def holds.grants(cs: List<&2, Nat>, +k: Nat, hcs: {Do.Holds(cs) == True{} : Bool}, hk: {Nat.is_le(k, 16n) == True{} : Bool}) ->
  {Wm.Wasm.grants.call(cs, k) == True{} : Bool}:
  match cs hcs:
    case Nil{} _: {==}
    case Con{+c, +rest} h0:
      K.le.trans(k, 16n, c, hk, K.and.l(Nat.is_le(16n, c), Do.Holds(rest), h0))

def holds.drop1(cs: List<&2, Nat>, hcs: {Do.Holds(cs) == True{} : Bool}) ->
  {Do.Holds(List.drop(&2, Nat, cs, 1n)) == True{} : Bool}:
  match cs hcs:
    case Nil{} _: {==}
    case Con{+c, +rest} h0:
      %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, rest, 0n), rest, Sm.list.drop0(Nat, rest)) : {Do.Holds(_) == True{} : Bool}
      K.and.r(Nat.is_le(16n, c), Do.Holds(rest), h0)

def depth_lt_to_le.add(+du: Nat, +d: Nat, +len_c: Nat, hlt: {Nat.is_lt(du, d) == True{} : Bool},
  hd: {Nat.is_le(Nat.add(d, len_c), 14n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(du, 1n+len_c), 14n) == True{} : Bool}:
  +h1: {Nat.is_le(1n+du, d) == True{} : Bool} = K.lt.le(du, d, hlt)
  K.le.trans(Nat.add(du, 1n+len_c), Nat.add(d, len_c), 14n,
    (%Equal.sym(Nat, Nat.add(du, 1n+len_c), 1n+Nat.add(du, len_c), K.add.succ(du, len_c)) : {Nat.is_le(_, Nat.add(d, len_c)) == True{} : Bool};
     (%K.add.comm(len_c, 1n+du) : {Nat.is_le(_, Nat.add(d, len_c)) == True{} : Bool};
      %K.add.comm(len_c, d) : {Nat.is_le(Nat.add(len_c, 1n+du), _) == True{} : Bool};
      K.le.mono(len_c, 1n+du, d, h1))), hd)

def depth_lt_to_le.du(+du: Nat, +len_c: Nat, hadd: {Nat.is_le(Nat.add(du, 1n+len_c), 14n) == True{} : Bool}) ->
  {Nat.is_le(du, 14n) == True{} : Bool}:
  K.le.trans(du, Nat.add(du, 1n+len_c), 14n, K.le.add(du, 1n+len_c), hadd)

def depth_lt_to_le.c2(+du: Nat, +len_c: Nat, hadd: {Nat.is_le(Nat.add(du, 1n+len_c), 14n) == True{} : Bool}) ->
  {Nat.is_le(2n+len_c, 16n) == True{} : Bool}:
  +hlen14: {Nat.is_le(1n+len_c, 14n) == True{} : Bool} =
    K.le.trans(1n+len_c, Nat.add(du, 1n+len_c), 14n, (%K.add.comm(1n+len_c, du) : {Nat.is_le(1n+len_c, _) == True{} : Bool}; K.le.add(1n+len_c, du)), hadd)
  K.le.trans(1n+len_c, 14n, 15n, hlen14, {==})

def invoke.call.ty(mft: Maybe<&2, Sx.Wasm.Functype>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +fls: List<&2, Sx.Wasm.Valtype>, +fbody: List<&2, Sx.Wasm.Instr>, +du: Nat,
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hadd: {Nat.is_le(Nat.add(du, 1n+List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  +hgr: {Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)) == True{} : Bool},
  +hb_ok: {Instrs.depth_ok(ss, ds, fbody, du) == True{} : Bool},
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.invoke.of(mft, fls, fbody, False{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mft:
    case None{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Functype{+pts, +rts}}:
      +callee: Ex.Wasm.Frame = Ex.Wasm.Frame{fbody, Nil{}, List.length(&2, Sx.Wasm.Valtype, rts), Nil{}, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, List.length(&2, Sx.Wasm.Valtype, pts))), Ex.Wasm.defaults(fls))}
      +caller: Ex.Wasm.Frame = Ex.Wasm.Frame{rest, lbs, res, List.drop(&2, Sx.Wasm.Value, stk, List.length(&2, Sx.Wasm.Valtype, pts)), locs}
      +hcal_ok: {Frame.depth_ok(ss, ds, callee, du) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, fbody, du), True{}, hb_ok) : {Bool.and(_, True{}) == True{} : Bool}; {==})
      +hclr_ok: {Frame.depth_ok(ss, ds, caller, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, rest, d), True{}, hr) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool}; hl)
      %Equal.sym(Bool, Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)), True{}, hgr) :
        {Wm.Wasm.call.pushed(_, Con{callee, Con{caller, callers}}, s, List.drop(&2, Nat, cs, 1n), fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}
      ih(Con{callee, Con{caller, callers}}, s, List.drop(&2, Nat, cs, 1n), (du, (hcal_ok, (hadd, (d, (hclr_ok, (hd, hc)))))), holds.drop1(cs, hcs), ws_e, cs_e)

def invoke.call.no_oos(mf: Maybe<&2, Sx.Wasm.Func>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +u: U32, +ef: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == mf : Maybe<&2, Sx.Wasm.Func>},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlt: {Nat.is_lt(fn_depth_of(ss, ds, u), d) == True{} : Bool},
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  +hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.invoke(fx, mf, False{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mf ef:
    case None{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Func{+ty, +fls, +fbody}} ef0:
      +du = fn_depth_of(ss, ds, u)
      +hadd = depth_lt_to_le.add(du, d, List.length(&2, Ex.Wasm.Frame, callers), hlt, hd)
      +hdu14 = depth_lt_to_le.du(du, List.length(&2, Ex.Wasm.Frame, callers), hadd)
      +h2c = depth_lt_to_le.c2(du, List.length(&2, Ex.Wasm.Frame, callers), hadd)
      +hgr = holds.grants(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers), hcs, h2c)
      +hb_ok = depth_bundle.depth_ok(ss, n, ds, fx, db)(u, Sx.Wasm.Func{ty, fls, fbody}, ef0, hdu14)
      invoke.call.ty(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty), ss, ds, fx, fls, fbody, du,
        f_rem, n_vm, rest, lbs, res, stk, locs, s, callers, cs, d, hadd, hgr, hb_ok, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)

def invoke.tail.ty(mft: Maybe<&2, Sx.Wasm.Functype>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +fls: List<&2, Sx.Wasm.Valtype>, +fbody: List<&2, Sx.Wasm.Instr>, +du: Nat,
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +hadd: {Nat.is_le(Nat.add(du, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  +hb_ok: {Instrs.depth_ok(ss, ds, fbody, du) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.invoke.of(mft, fls, fbody, True{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mft:
    case None{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Functype{+pts, +rts}}:
      +callee: Ex.Wasm.Frame = Ex.Wasm.Frame{fbody, Nil{}, List.length(&2, Sx.Wasm.Valtype, rts), Nil{}, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stk, List.length(&2, Sx.Wasm.Valtype, pts))), Ex.Wasm.defaults(fls))}
      +hcal_ok: {Frame.depth_ok(ss, ds, callee, du) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, fbody, du), True{}, hb_ok) : {Bool.and(_, True{}) == True{} : Bool}; {==})
      ih(Con{callee, callers}, s, cs, (du, (hcal_ok, (hadd, hc))), hcs, ws_e, cs_e)

def invoke.tail.no_oos(mf: Maybe<&2, Sx.Wasm.Func>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +u: U32, +ef: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == mf : Maybe<&2, Sx.Wasm.Func>},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hle: {Nat.is_le(fn_depth_of(ss, ds, u), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.invoke(fx, mf, True{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mf ef:
    case None{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Func{+ty, +fls, +fbody}} ef0:
      +du = fn_depth_of(ss, ds, u)
      +hadd: {Nat.is_le(Nat.add(du, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool} =
        K.le.trans(Nat.add(du, List.length(&2, Ex.Wasm.Frame, callers)), Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n,
          (%K.add.comm(List.length(&2, Ex.Wasm.Frame, callers), du) : {Nat.is_le(_, Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers))) == True{} : Bool};
           %K.add.comm(List.length(&2, Ex.Wasm.Frame, callers), d) : {Nat.is_le(Nat.add(List.length(&2, Ex.Wasm.Frame, callers), du), _) == True{} : Bool};
           K.le.mono(List.length(&2, Ex.Wasm.Frame, callers), du, d, hle)), hd)
      +hdu14: {Nat.is_le(du, 14n) == True{} : Bool} = K.le.trans(du, Nat.add(du, List.length(&2, Ex.Wasm.Frame, callers)), 14n, K.le.add(du, List.length(&2, Ex.Wasm.Frame, callers)), hadd)
      +hb_ok = depth_bundle.depth_ok(ss, n, ds, fx, db)(u, Sx.Wasm.Func{ty, fls, fbody}, ef0, hdu14)
      invoke.tail.ty(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ty), ss, ds, fx, fls, fbody, du,
        f_rem, n_vm, rest, lbs, res, stk, locs, s, callers, cs, hadd, hb_ok, hc, ih, hcs, ws_e, cs_e)

def call_indirect.tail.same(b: Bool, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +u: U32, +t: U32, +ft: U32, +fls: List<&2, Sx.Wasm.Valtype>, +fbody: List<&2, Sx.Wasm.Instr>,
  +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  +ef0: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == Some{Sx.Wasm.Func{ft, fls, fbody}} : Maybe<&2, Sx.Wasm.Func>},
  eb: {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), ft, t) == b : Bool},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlim: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.checked.if(b, s, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), ft), fls, fbody, True{}, rest, lbs, res, rstk, locs, s2)), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match b eb:
    case False{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case True{} esame:
      +hdu14 = depth_bundle.indirect_ok(ss, n, ds, fx, db)(u, t, Sx.Wasm.Func{ft, fls, fbody}, ht2, ef0, esame)
      invoke.tail.no_oos(Some{Sx.Wasm.Func{ft, fls, fbody}}, ss, n, ds, fx, db, u, ef0, f_rem, n_vm, rest, lbs, res, rstk, locs, s, callers, cs, d,
        K.le.trans(fn_depth_of(ss, ds, u), 14n, d, hdu14, hlim), hd, hc, ih, hcs, ws_e, cs_e)

def call_indirect.tail.fn(mf: Maybe<&2, Sx.Wasm.Func>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +u: U32, +t: U32, +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  ef: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == mf : Maybe<&2, Sx.Wasm.Func>},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlim: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.checked(fx, mf, t, True{}, rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mf ef:
    case None{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Func{+ft, +fls, +fbody}} ef0:
      call_indirect.tail.same(Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), ft, t), ss, n, ds, fx, db,
        u, t, ft, fls, fbody, ht2, ef0, {==}, f_rem, n_vm, rest, lbs, res, rstk, locs, s, callers, cs, d, hlim, hd, hc, ih, hcs, ws_e, cs_e)

def call_indirect.tail.val(v: Sx.Wasm.Value, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +t: U32, +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlim: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(fx, Some{v}, t, True{}, rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match v:
    case Sx.Wasm.Value.func{+u}:
      call_indirect.tail.fn(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), ss, n, ds, fx, db,
        u, t, ht2, {==}, f_rem, n_vm, rest, lbs, res, rstk, locs, s, callers, cs, d, hlim, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Value.i32{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.i64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f32{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.v128{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.null{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.exn{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.extern{_}: trap_ne_oos(s, cs, ws_e, cs_e)

def call_indirect.tail.entry(me: Maybe<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +t: U32, +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlim: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.indirect(fx, me, t, True{}, rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match me:
    case None{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{v}:
      call_indirect.tail.val(v, ss, n, ds, fx, db, t, ht2, f_rem, n_vm, rest, lbs, res, rstk, locs, s, callers, cs, d, hlim, hd, hc, ih, hcs, ws_e, cs_e)

def call_indirect.tail.no_oos(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +x: U32, +t: U32, +ht2: {U32.is_ge(t, 2) == True{} : Bool},
  +f_rem: Nat, +n_vm: Nat, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hlim: {Nat.is_le(Nt.Call.limit(), d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.call_indirect(fx, x, t, True{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{+v, +rstk}:
      call_indirect.tail.entry(Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), Ex.Wasm.addr(v)),
        ss, n, ds, fx, db, t, ht2, f_rem, n_vm, rest, lbs, res, rstk, locs, s, callers, cs, d, hlim, hd, hc, ih, hcs, ws_e, cs_e)

def step_if.branch(is_z: Bool, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +pts: List<&2, Sx.Wasm.Valtype>, +rts: List<&2, Sx.Wasm.Valtype>,
  +th: List<&2, Sx.Wasm.Instr>, +el: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hth: {Instrs.depth_ok(ss, ds, th, d) == True{} : Bool}, +hel: {Instrs.depth_ok(ss, ds, el, d) == True{} : Bool},
  +hl2: {Labels.depth_ok(ss, ds, Con{Ex.Wasm.Label{List.length(&2, Sx.Wasm.Valtype, rts), None{}, rest, Nat.sub(List.length(&2, Sx.Wasm.Value, rstk), List.length(&2, Sx.Wasm.Valtype, pts)), Nil{}}, lbs}, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.block(Some{Sx.Wasm.Functype{pts, rts}}, None{}, Nil{}, Bool.pick(List<&2, Sx.Wasm.Instr>, is_z, el, th), rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match is_z:
    case False{}:
      +lbs2: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{List.length(&2, Sx.Wasm.Valtype, rts), None{}, rest, Nat.sub(List.length(&2, Sx.Wasm.Value, rstk), List.length(&2, Sx.Wasm.Valtype, pts)), Nil{}}, lbs}
      +hf2: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{th, lbs2, res, rstk, locs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, th, d), True{}, hth) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs2, d)) == True{} : Bool}; hl2)
      ih(Con{Ex.Wasm.Frame{th, lbs2, res, rstk, locs}, callers}, s, cs, (d, (hf2, (hd, hc))), hcs, ws_e, cs_e)
    case True{}:
      +lbs2: List<&2, Ex.Wasm.Label> = Con{Ex.Wasm.Label{List.length(&2, Sx.Wasm.Valtype, rts), None{}, rest, Nat.sub(List.length(&2, Sx.Wasm.Value, rstk), List.length(&2, Sx.Wasm.Valtype, pts)), Nil{}}, lbs}
      +hf2: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{el, lbs2, res, rstk, locs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, el, d), True{}, hel) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs2, d)) == True{} : Bool}; hl2)
      ih(Con{Ex.Wasm.Frame{el, lbs2, res, rstk, locs}, callers}, s, cs, (d, (hf2, (hd, hc))), hcs, ws_e, cs_e)

def step_if.ft(mft: Maybe<&2, Sx.Wasm.Functype>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +c: U32, +th: List<&2, Sx.Wasm.Instr>, +el: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hth: {Instrs.depth_ok(ss, ds, th, d) == True{} : Bool}, +hel: {Instrs.depth_ok(ss, ds, el, d) == True{} : Bool},
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.block(mft, None{}, Nil{}, Bool.pick(List<&2, Sx.Wasm.Instr>, U32.is_zero(c), el, th), rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c2 => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c2)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match mft:
    case None{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Some{Sx.Wasm.Functype{+pts, +rts}}:
      +hl2: {Labels.depth_ok(ss, ds, Con{Ex.Wasm.Label{List.length(&2, Sx.Wasm.Valtype, rts), None{}, rest, Nat.sub(List.length(&2, Sx.Wasm.Value, rstk), List.length(&2, Sx.Wasm.Valtype, pts)), Nil{}}, lbs}, d) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, rest, d), True{}, hr) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool}; hl)
      step_if.branch(U32.is_zero(c), ss, ds, fx, f_rem, n_vm, pts, rts, th, el, rest, lbs, res, rstk, locs, s, callers, cs, d, hth, hel, hl2, hd, hc, ih, hcs, ws_e, cs_e)

def step_if.val(v: Sx.Wasm.Value, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +bt: Sx.Wasm.Blocktype, +th: List<&2, Sx.Wasm.Instr>, +el: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hth: {Instrs.depth_ok(ss, ds, th, d) == True{} : Bool}, +hel: {Instrs.depth_ok(ss, ds, el, d) == True{} : Bool},
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.if(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), th, el, rest, lbs, res, Con{v, rstk}, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match v:
    case Sx.Wasm.Value.i32{+c}:
      step_if.ft(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), ss, ds, fx, f_rem, n_vm, c, th, el, rest, lbs, res, rstk, locs, s, callers, cs, d, hth, hel, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Value.i64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f32{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.v128{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.null{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.func{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.exn{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.extern{_}: trap_ne_oos(s, cs, ws_e, cs_e)

def step_if.no_oos(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +bt: Sx.Wasm.Blocktype, +th: List<&2, Sx.Wasm.Instr>, +el: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hth: {Instrs.depth_ok(ss, ds, th, d) == True{} : Bool}, +hel: {Instrs.depth_ok(ss, ds, el, d) == True{} : Bool},
  +hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.if(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), th, el, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{v, +rstk}:
      step_if.val(v, ss, ds, fx, f_rem, n_vm, bt, th, el, rest, lbs, res, rstk, locs, s, callers, cs, d, hth, hel, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)

def step_br_if.go(is_z: Bool, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr_next: {Frame.depth_ok(ss, ds, Ex.Wasm.Frame{rest, lbs, res, rstk, locs}, d) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.br_if.if(is_z, l, rest, lbs, res, rstk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match is_z:
    case True{}: ih(Con{Ex.Wasm.Frame{rest, lbs, res, rstk, locs}, callers}, s, cs, (d, (hfr_next, (hd, hc))), hcs, ws_e, cs_e)
    case False{}:
      step_br.no_oos(List.drop(&2, Ex.Wasm.Label, lbs, U32.to_nat(l)), ss, ds, fx, f_rem, n_vm, res, rstk, locs, s, callers, cs, d,
        labels.depth_ok.drop(ss, ds, lbs, U32.to_nat(l), d, hl), hd, hc, ih, hcs, ws_e, cs_e)

def frame_next_ok(+ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +d: Nat,
  hr: {Instrs.depth_ok(ss, ds, rest, d) == True{} : Bool}, hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool}) ->
  {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool}:
  %Equal.sym(Bool, Instrs.depth_ok(ss, ds, rest, d), True{}, hr) : {Bool.and(_, Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool}
  hl

def step_local_set.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +i: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.local_set{i}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Con{+v, +rstk}: ih(Con{Ex.Wasm.Frame{rest, lbs, res, rstk, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, callers}, s, cs, (d, (hfr, (hd, hc))), hcs, ws_e, cs_e)
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)

def step_local_tee.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +i: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.local_tee{i}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Con{+v, +rstk}: ih(Con{Ex.Wasm.Frame{rest, lbs, res, Con{v, rstk}, Ex.Wasm.put(Sx.Wasm.Value, locs, i, v)}, callers}, s, cs, (d, (hfr, (hd, hc))), hcs, ws_e, cs_e)
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)

def step_br_if.val(v: Sx.Wasm.Value, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.br_if(l, rest, lbs, res, Con{v, rstk}, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match v:
    case Sx.Wasm.Value.i32{+c}:
      step_br_if.go(U32.is_zero(c), ss, ds, fx, f_rem, n_vm, l, rest, lbs, res, rstk, locs, s, callers, cs, d, hfr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Value.i64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f32{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.v128{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.null{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.func{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.exn{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.extern{_}: trap_ne_oos(s, cs, ws_e, cs_e)

def step_br_if.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_if{l}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{v, +rstk}:
      step_br_if.val(v, ss, ds, fx, f_rem, n_vm, l, rest, lbs, res, rstk, locs, s, callers, cs, d, hfr, hl, hd, hc, ih, hcs, ws_e, cs_e)

def step_br_table.val(v: Sx.Wasm.Value, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +ls: List<&2, U32>, +dl: U32, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +rstk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.br_table(ls, dl, lbs, res, Con{v, rstk}, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match v:
    case Sx.Wasm.Value.i32{+c}:
      +lbl = Ex.Wasm.br_table.target(ls, c, dl)
      step_br.no_oos(List.drop(&2, Ex.Wasm.Label, lbs, U32.to_nat(lbl)), ss, ds, fx, f_rem, n_vm, res, rstk, locs, s, callers, cs, d,
        labels.depth_ok.drop(ss, ds, lbs, U32.to_nat(lbl), d, hl), hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Value.i64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f32{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.f64{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.v128{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.null{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.func{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.exn{_}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Value.extern{_}: trap_ne_oos(s, cs, ws_e, cs_e)

def step_br_table.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +ls: List<&2, U32>, +dl: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_table{ls, dl}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{v, +rstk}:
      step_br_table.val(v, ss, ds, fx, f_rem, n_vm, ls, dl, lbs, res, rstk, locs, s, callers, cs, d, hl, hd, hc, ih, hcs, ws_e, cs_e)

def step_br_on_null.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_null{l}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{+v, +rstk}:
      step_br_if.go(Bool.not(Ex.Wasm.is_null(v)), ss, ds, fx, f_rem, n_vm, l, rest, lbs, res,
        Bool.pick(List<&2, Sx.Wasm.Value>, Ex.Wasm.is_null(v), rstk, Con{v, rstk}), locs, s, callers, cs, d, hfr, hl, hd, hc, ih, hcs, ws_e, cs_e)

def step_br_on_non_null.no_oos(stk: List<&2, Sx.Wasm.Value>, +ss: List<&2, Sl.Slot>, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +f_rem: Nat, +n_vm: Nat, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  +hfr: {Bool.and(Instrs.depth_ok(ss, ds, rest, d), Labels.depth_ok(ss, ds, lbs, d)) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  hcs: {Do.Holds(cs) == True{} : Bool}, +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_non_null{l}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match stk:
    case Nil{}: trap_ne_oos(s, cs, ws_e, cs_e)
    case Con{+v, +rstk}:
      step_br_if.go(Ex.Wasm.is_null(v), ss, ds, fx, f_rem, n_vm, l, rest, lbs, res,
        Bool.pick(List<&2, Sx.Wasm.Value>, Ex.Wasm.is_null(v), rstk, Con{v, rstk}), locs, s, callers, cs, d, hfr, hl, hd, hc, ih, hcs, ws_e, cs_e)

def step_instr.no_oos(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +f_rem: Nat, +n_vm: Nat, x: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +lbs: List<&2, Ex.Wasm.Label>, +res: Nat,
  stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, +d: Nat,
  hxs: {Instrs.depth_ok(ss, ds, Con{x, rest}, d) == True{} : Bool},
  +hl: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  +hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, x, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match x hxs:
    case Sx.Wasm.Instr.const{+v} hr: ih(Con{Ex.Wasm.Frame{rest, lbs, res, Con{v, stk}, locs}, callers}, s, cs, (d, (frame_next_ok(ss, ds, rest, lbs, d, hr, hl), (hd, hc))), hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.unop{_, +op} hr: plain.no_oos(Ex.Wasm.exec.unop(op, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.binop{_, +op} hr: plain.no_oos(Ex.Wasm.exec.binop(op, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.eqz{_} hr: plain.no_oos(Ex.Wasm.exec.eqz(stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.relop{_, +op} hr: plain.no_oos(Ex.Wasm.exec.relop(op, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.cvtop{+t, +op, _} hr: plain.no_oos(Ex.Wasm.exec.cvtop(t, op, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.vec{+op} hr: plain.no_oos(Ex.Wasm.exec.vec(Ex.Wasm.Fixed.relaxed(fx), op, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.ref_null{+ht} hr: ih(Con{Ex.Wasm.Frame{rest, lbs, res, Con{Sx.Wasm.Value.null{ht}, stk}, locs}, callers}, s, cs, (d, (frame_next_ok(ss, ds, rest, lbs, d, hr, hl), (hd, hc))), hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.ref_is_null{} hr: plain.no_oos(Ex.Wasm.exec.is_null(stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.ref_as_non_null{} hr: plain.no_oos(Ex.Wasm.exec.as_non_null(stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.ref_func{+f} hr: ih(Con{Ex.Wasm.Frame{rest, lbs, res, Con{Sx.Wasm.Value.func{f}, stk}, locs}, callers}, s, cs, (d, (frame_next_ok(ss, ds, rest, lbs, d, hr, hl), (hd, hc))), hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.nop{} hr: ih(Con{Ex.Wasm.Frame{rest, lbs, res, stk, locs}, callers}, s, cs, (d, (frame_next_ok(ss, ds, rest, lbs, d, hr, hl), (hd, hc))), hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.unreachable{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case Sx.Wasm.Instr.drop{} hr: plain.no_oos(Ex.Wasm.exec.drop(stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.select{_} hr: plain.no_oos(Ex.Wasm.exec.select(stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.local_get{+i} hr: ih(Con{Ex.Wasm.Frame{rest, lbs, res, Con{Maybe.default(&2, Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, locs, i), Sx.Wasm.Value.i32{0}), stk}, locs}, callers}, s, cs, (d, (frame_next_ok(ss, ds, rest, lbs, d, hr, hl), (hd, hc))), hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.local_set{+i} hr: step_local_set.no_oos(stk, ss, ds, fx, f_rem, n_vm, i, rest, lbs, res, locs, s, callers, cs, d, frame_next_ok(ss, ds, rest, lbs, d, hr, hl), hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.local_tee{+i} hr: step_local_tee.no_oos(stk, ss, ds, fx, f_rem, n_vm, i, rest, lbs, res, locs, s, callers, cs, d, frame_next_ok(ss, ds, rest, lbs, d, hr, hl), hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.global_get{+i} hr: plain.no_oos(Ex.Wasm.exec.global_get(i, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.global_set{+i} hr: plain.no_oos(Ex.Wasm.exec.global_set(i, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_get{+t} hr: plain.no_oos(Ex.Wasm.exec.table_get(t, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_set{+t} hr: plain.no_oos(Ex.Wasm.exec.table_set(t, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_size{+t} hr: plain.no_oos(Ex.Wasm.exec.table_size(t, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_grow{+t} hr: plain.no_oos(Ex.Wasm.exec.table_grow(t, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_fill{+t} hr: plain.no_oos(Ex.Wasm.exec.table_fill(t, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_copy{+t, +u} hr: plain.no_oos(Ex.Wasm.exec.table_copy(t, u, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.table_init{+t, +e} hr: plain.no_oos(Ex.Wasm.exec.table_init(t, e, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.elem_drop{+e} hr: plain.no_oos(Ex.Wasm.exec.elem_drop(e, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.load{+t, +pk, +ma} hr: plain.no_oos(Ex.Wasm.exec.load(t, pk, ma, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.store{_, +bits, +ma} hr: plain.no_oos(Ex.Wasm.exec.store(bits, ma, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.vload{+how, +ma} hr: plain.no_oos(Ex.Wasm.exec.vload(how, ma, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.vload_lane{+k, +ma, +i} hr: plain.no_oos(Ex.Wasm.exec.vload_lane(k, ma, i, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.vstore{+ma} hr: plain.no_oos(Ex.Wasm.exec.vstore(ma, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.vstore_lane{+k, +ma, +i} hr: plain.no_oos(Ex.Wasm.exec.vstore_lane(k, ma, i, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.memory_size{+m} hr: plain.no_oos(Ex.Wasm.exec.memory_size(m, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.memory_grow{+m} hr: plain.no_oos(Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), m, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.memory_fill{+m} hr: plain.no_oos(Ex.Wasm.exec.memory_fill(m, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.memory_copy{+m, +m2} hr: plain.no_oos(Ex.Wasm.exec.memory_copy(m, m2, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.memory_init{+m, +m2} hr: plain.no_oos(Ex.Wasm.exec.memory_init(m, m2, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.data_drop{+m} hr: plain.no_oos(Ex.Wasm.exec.data_drop(m, stk, s), ss, ds, fx, f_rem, n_vm, rest, lbs, res, locs, callers, cs, d, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.block{+bt, +body} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.block{bt, body}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.loop{+bt, +body} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.loop{bt, body}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.if{+bt, +th, +el} +h0:
      +hl1 = K.and.l(Instrs.depth_ok(ss, ds, th, d) && Instrs.depth_ok(ss, ds, el, d), Instrs.depth_ok(ss, ds, rest, d), h0)
      +hr = K.and.r(Instrs.depth_ok(ss, ds, th, d) && Instrs.depth_ok(ss, ds, el, d), Instrs.depth_ok(ss, ds, rest, d), h0)
      step_if.no_oos(ss, ds, fx, f_rem, n_vm, bt, th, el, rest, lbs, res, stk, locs, s, callers, cs, d,
        K.and.l(Instrs.depth_ok(ss, ds, th, d), Instrs.depth_ok(ss, ds, el, d), hl1),
        K.and.r(Instrs.depth_ok(ss, ds, th, d), Instrs.depth_ok(ss, ds, el, d), hl1), hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.try_table{+bt, +cs_t, +body} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.try_table{bt, cs_t, body}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.br{+l} _:
      step_br.no_oos(List.drop(&2, Ex.Wasm.Label, lbs, U32.to_nat(l)), ss, ds, fx, f_rem, n_vm, res, stk, locs, s, callers, cs, d,
        labels.depth_ok.drop(ss, ds, lbs, U32.to_nat(l), d, hl), hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.br_if{+l} hr: step_br_if.no_oos(stk, ss, ds, fx, f_rem, n_vm, l, rest, lbs, res, locs, s, callers, cs, d, frame_next_ok(ss, ds, rest, lbs, d, hr, hl), hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.br_table{+ls, +dl} _: step_br_table.no_oos(stk, ss, ds, fx, f_rem, n_vm, ls, dl, rest, lbs, res, locs, s, callers, cs, d, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.br_on_null{+l} hr: step_br_on_null.no_oos(stk, ss, ds, fx, f_rem, n_vm, l, rest, lbs, res, locs, s, callers, cs, d, frame_next_ok(ss, ds, rest, lbs, d, hr, hl), hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.br_on_non_null{+l} hr: step_br_on_non_null.no_oos(stk, ss, ds, fx, f_rem, n_vm, l, rest, lbs, res, locs, s, callers, cs, d, frame_next_ok(ss, ds, rest, lbs, d, hr, hl), hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.return{} _:
      step_br.no_oos(Nil{}, ss, ds, fx, f_rem, n_vm, res, stk, locs, s, callers, cs, d, {==}, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.call{+u} +h0:
      +hlt = K.and.l(Nat.is_lt(fn_depth_of(ss, ds, u), d), Instrs.depth_ok(ss, ds, rest, d), h0)
      +hr = K.and.r(Nat.is_lt(fn_depth_of(ss, ds, u), d), Instrs.depth_ok(ss, ds, rest, d), h0)
      invoke.call.no_oos(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), ss, n, ds, fx, db, u, {==}, f_rem, n_vm, rest, lbs, res, stk, locs, s, callers, cs, d, hlt, hr, hl, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.call_ref{+t} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.call_ref{t}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.call_indirect{+t, +y} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.call_indirect{t, y}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.return_call{+u} h0:
      +hle = K.and.l(Nat.is_le(fn_depth_of(ss, ds, u), d), Instrs.depth_ok(ss, ds, rest, d), h0)
      invoke.tail.no_oos(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u), ss, n, ds, fx, db, u, {==}, f_rem, n_vm, rest, lbs, res, stk, locs, s, callers, cs, d, hle, hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.return_call_ref{+t} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.return_call_ref{t}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.return_call_indirect{+x, +t} h0:
      +hl1 = K.and.l(U32.is_ge(t, 2) && Nat.is_le(Nt.Call.limit(), d), Instrs.depth_ok(ss, ds, rest, d), h0)
      call_indirect.tail.no_oos(ss, n, ds, fx, db, x, t, K.and.l(U32.is_ge(t, 2), Nat.is_le(Nt.Call.limit(), d), hl1), f_rem, n_vm, rest, lbs, res, stk, locs, s, callers, cs, d, K.and.r(U32.is_ge(t, 2), Nat.is_le(Nt.Call.limit(), d), hl1), hd, hc, ih, hcs, ws_e, cs_e)
    case Sx.Wasm.Instr.throw{+t} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw{t}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)
    case Sx.Wasm.Instr.throw_ref{} h0: K.ff({Wm.Wasm.call.stepped(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw_ref{}, rest, lbs, res, stk, locs, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(f_rem, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}, h0)

def call_go.code(code: List<&2, Sx.Wasm.Instr>, +fp: Nat, +n_vm: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +lbs: List<&2, Ex.Wasm.Label>, +res: Nat, stk: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  callers: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +d: Nat,
  hcode: {Instrs.depth_ok(ss, ds, code, d) == True{} : Bool}, +hlbs: {Labels.depth_ok(ss, ds, lbs, d) == True{} : Bool},
  +hd: {Nat.is_le(Nat.add(d, List.length(&2, Ex.Wasm.Frame, callers)), 14n) == True{} : Bool},
  hc: Frames.depth_ok(ss, ds, callers),
  ih: @+frs2: List<&2, Ex.Wasm.Frame> -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> ->
      Frames.depth_ok(ss, ds, frs2) -> {Do.Holds(cs2) == True{} : Bool} ->
      @+ws_e: Ex.Wasm.Store -> @+cs_e: List<&2, Nat> ->
      {Wm.Wasm.call.go(fp, 1n+n_vm, fx, frs2, s2, cs2) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call},
  +hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.stepped(Ex.Wasm.step(fx, Ex.Wasm.Frame{code, lbs, res, stk, locs}, s), callers, cs, 1n+n_vm, fs => st => c => Wm.Wasm.call.go(fp, 1n+n_vm, fx, fs, st, c)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match code hcode:
    case Nil{} _:
      step_end.no_oos(lbs, ss, ds, fx, fp, n_vm, res, stk, locs, s, callers, cs, d, hlbs, hd, hc, ih, hcs, ws_e, cs_e)
    case Con{x, +rest} hc0:
      step_instr.no_oos(ss, n, ds, fx, db, fp, n_vm, x, rest, lbs, res, stk, locs, s, callers, cs, d, hc0, hlbs, hd, hc, ih, hcs, ws_e, cs_e)

def call_go.no_oos(fuel: Nat, +n_vm: Nat, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  frs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hf: Frames.depth_ok(ss, ds, frs), +hcs: {Do.Holds(cs) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call.go(fuel, n_vm, fx, frs, s, cs) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match fuel frs hf:
    case 0n _ _: nd_ne_oos(ws_e, cs_e)
    case 1n+_ Nil{} _: trap_ne_oos(s, cs, ws_e, cs_e)
    case 1n+(+fp) Con{Ex.Wasm.Frame{+code, +lbs, +res, stk, +locs}, callers} hf_con:
      (+d, (+hf0, (+hd, hc))) = hf_con
      call_go.code(code, fp, n_vm, ss, n, ds, fx, db, lbs, res, stk, locs, callers, s, cs, d,
        K.and.l(Instrs.depth_ok(ss, ds, code, d), Labels.depth_ok(ss, ds, lbs, d), hf0),
        K.and.r(Instrs.depth_ok(ss, ds, code, d), Labels.depth_ok(ss, ds, lbs, d), hf0),
        hd, hc,
        +frs2 => +s2 => +cs2 => hf2 => hcs2 => +we => +ce => call_go.no_oos(fp, 1n+n_vm, ss, n, ds, fx, db, frs2, s2, cs2, hf2, hcs2, we, ce),
        hcs, ws_e, cs_e)

def replicate_16.holds(m: Nat) -> {Do.Holds(List.replicate(Nat, m, 16n)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p: replicate_16.holds(p)

def valid_no_vm_oos.fn(func: Sx.Wasm.Func, +ss: List<&2, Sl.Slot>, +n: Nu.Nums, +ds: List<&2, Nat>, +fx: Ex.Wasm.Fixed,
  +db: DepthBundle(ss, n, ds, fx),
  +du: Nat, +f_vm: Nat, +args: List<&2, Sx.Wasm.Value>, +ws0: Ex.Wasm.Store,
  +hdu14: {Nat.is_le(du, 14n) == True{} : Bool},
  hb_ok: {Instrs.depth_ok(ss, ds, WFunc.body(func), du) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call(f_vm, fx, 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  match func hb_ok:
    case Sx.Wasm.Func{+ft, +fls, +fbody} hb0:
      +fr0: Ex.Wasm.Frame = Ex.Wasm.Frame{fbody, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(fls))}
      +hf0: {Frame.depth_ok(ss, ds, fr0, du) == True{} : Bool} =
        (%Equal.sym(Bool, Instrs.depth_ok(ss, ds, fbody, du), True{}, hb0) : {Bool.and(_, True{}) == True{} : Bool}; {==})
      +hd0: {Nat.is_le(Nat.add(du, 0n), 14n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(du, 0n), du, K.add.zero(du)) : {Nat.is_le(_, 14n) == True{} : Bool}; hdu14)
      %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, List.replicate(Nat, f_vm, 16n), 0n), List.replicate(Nat, f_vm, 16n), Sm.list.drop0(Nat, List.replicate(Nat, f_vm, 16n))) :
        {Wm.Wasm.call.go(f_vm, 0n, fx, [fr0], ws0, _) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}
      call_go.no_oos(f_vm, 0n, ss, n, ds, fx, db, [fr0], ws0, List.replicate(Nat, f_vm, 16n), (du, (hf0, (hd0, Unit{}))), replicate_16.holds(f_vm), ws_e, cs_e)

def valid_no_vm_oos(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +fx: Ex.Wasm.Fixed,
  +efx_f: {Ex.Wasm.Fixed.funcs(fx) == F.Fns.funcs(Sl.Slots.fns(ss, n)) : List<&2, Sx.Wasm.Func>},
  +efx_c: {Ex.Wasm.Fixed.canon(fx) == Ar.Count(2n+w, 0n) : List<&2, U32>},
  +hgood: Sl.Good(Sl.Linked{ss, n, w, a, r, ns}, fs), +hval: Fi.Valid(fs, ds),
  +u: U32, +f_vm: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +ws0: Ex.Wasm.Store,
  +efunc: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), u) == Some{func} : Maybe<&2, Sx.Wasm.Func>},
  +hdu14: {Nat.is_le(fn_depth_of(ss, ds, u), 14n) == True{} : Bool},
  +ws_e: Ex.Wasm.Store, +cs_e: List<&2, Nat>) ->
  {Wm.Wasm.call(f_vm, fx, 1n, func, args, ws0, List.replicate(Nat, 1n+f_vm, 16n)) != Wm.Wasm.Call.out_of_stack{ws_e, cs_e} : Wm.Wasm.Call}:
  +db: DepthBundle(ss, n, ds, fx) = (w, (a, (r, (ns, (fs, (efx_f, (efx_c, (hgood, hval))))))))
  valid_no_vm_oos.fn(func, ss, n, ds, fx, db, fn_depth_of(ss, ds, u), f_vm, args, ws0, hdu14, depth_bundle.depth_ok(ss, n, ds, fx, db)(u, func, efunc, hdu14), ws_e, cs_e)

# ---------------------------------------------------------------------------
# 4. DirectCall: unified Stage 1 (Ic.Calls) + Stage 2B (Sm.sim.call_export) bridge
# ---------------------------------------------------------------------------

def DirectOut(r: Nt.Res, +k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>) -> Data:
  match r:
    case Nt.Res.ret{+wd, +s2}:
      +B = Nat.mul(1n+q, Sm.K_step(Sm.SimWorld.w(sw)))
      Either<&2, &2,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, XE.State, s_pre =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
          K.P2({XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
          K.P2({Nat.is_le(1n+k_x86, B) == True{} : Bool},
               {X8.X86.holds(Sm.SimWorld.e0_calls(sw), 16n) == False{} : Bool})))>>,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo =>
        Sigma<&2, &2, Pc.Values(), gl2 => Sigma<&2, &2, Ms.Two, mem2 =>
        Sigma<&2, &2, Mc.Env, e_end => Sigma<&2, &2, XE.Regs, rs_end =>
        Sigma<&2, &2, XM.Bytes, xb_end => Sigma<&2, &2, List<&2, Bool>, bits_end =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), Mc.StateOf(e_end, rs_end, xb_end, bits_end)),
          K.P2({Nat.is_le(k_x86, B) == True{} : Bool},
          K.P2(Re.Is(Sm.SimWorld.n(sw), wd, hi, lo),
          K.P2({XE.Regs.get(rs_end, 0) == H.W64(hi, lo) : Word(64n)},
          K.P2({XE.Regs.rip(rs_end) == Sm.SimWorld.rip_top(sw) : Word(64n)},
          K.P2(Iv.PinnedRegs(rs_end, Sm.SimWorld.rsp_top(sw), Sm.SimWorld.rbp_top(sw)),
          K.P2({Mc.Env.depth(e_end) == 0n : Nat},
          K.P2(Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl2, mem2, s2),
               Sm.SimEnv<sw, e_end, xb_end, Do.Store(o, gl2, mem2, s2)>))))))))>>>>>>>>>>
    case Nt.Res.trap{}:
      +B = Nat.mul(1n+q, Sm.K_step(Sm.SimWorld.w(sw)))
      Either<&2, &2,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, XE.State, s_pre =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
          K.P2({XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
          K.P2({Nat.is_le(1n+k_x86, B) == True{} : Bool},
               {X8.X86.holds(Sm.SimWorld.e0_calls(sw), 16n) == False{} : Bool})))>>,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, XE.State, s_pre =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
          K.P2({XE.Exec.step(s_pre) == XE.Step.trap{} : XE.Step},
               {Nat.is_le(1n+k_x86, B) == True{} : Bool}))>>>
    case Nt.Res.more{}:
      Either<&2, &2,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, XE.State, s_pre =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_pre),
          K.P2({XE.Exec.step(s_pre) == XE.Step.out_of_stack{} : XE.Step},
               {X8.X86.holds(Sm.SimWorld.e0_calls(sw), 16n) == False{} : Bool}))>>,
        Sigma<&2, &2, Nat, k_x86 => Sigma<&2, &2, XE.State, s_end =>
          K.P2(XSt.Steps(k_x86, Mc.StateOf(e0, rs0, xb0, bits0), s_end),
               {Nat.is_le(k, k_x86) == True{} : Bool})>>>
    case Nt.Res.wrong{}:
      Unit

def wasm_call.eq_resume(+fuel: Nat, +fx: Ex.Wasm.Fixed, +ty: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  +args: List<&2, Sx.Wasm.Value>, +ws0: Ex.Wasm.Store) ->
  {Wm.Wasm.call(fuel, fx, 1n, Sx.Wasm.Func{ty, ls, body}, args, ws0, List.replicate(Nat, 1n+fuel, 16n)) ==
   R.resume(fuel, 0n, fx, S.At(S.Env.top(Nil{}, List.replicate(Nat, fuel, 16n)), body, Nil{}, WCa.Locals(args, ls), ws0)) : Wm.Wasm.Call}:
  %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, List.replicate(Nat, fuel, 16n), 0n), List.replicate(Nat, fuel, 16n), Sm.list.drop0(Nat, List.replicate(Nat, fuel, 16n))) :
    {Wm.Wasm.call.go(fuel, 0n, fx, [Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], ws0, _) ==
     R.resume(fuel, 0n, fx, S.At(S.Env.top(Nil{}, List.replicate(Nat, fuel, 16n)), body, Nil{}, WCa.Locals(args, ls), ws0)) : Wm.Wasm.Call}
  {==}

def refuse.absurd(-X: Type, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +a: Nat, m: Nat,
  h: Do.Refuse(fx, c, a, List.replicate(Nat, m, 16n))) -> X:
  (hf, _) = h
  K.ft(X, Equal.trans(Bool, True{}, Do.Holds(List.replicate(Nat, m, 16n)), False{}, Equal.sym(Bool, Do.Holds(List.replicate(Nat, m, 16n)), True{}, replicate_16.holds(m)), hf))

def call_eq.done_not_trap(+rs: List<&2, Sx.Wasm.Value>, +ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +n1: Nat,
  +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, e: {Wm.Wasm.Call.done{rs, ws1, cs1, n1} == Wm.Wasm.Call.trap{ws2, cs2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_done(c), Wm.Wasm.Call.done{rs, ws1, cs1, n1}, Wm.Wasm.Call.trap{ws2, cs2}, e))

def call_eq.done_not_nd(+rs: List<&2, Sx.Wasm.Value>, +ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +n1: Nat,
  e: {Wm.Wasm.Call.done{rs, ws1, cs1, n1} == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_done(c), Wm.Wasm.Call.done{rs, ws1, cs1, n1}, Wm.Wasm.Call.not_done{}, e))

def call_eq.done_not_oos(+rs: List<&2, Sx.Wasm.Value>, +ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +n1: Nat,
  +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, e: {Wm.Wasm.Call.done{rs, ws1, cs1, n1} == Wm.Wasm.Call.out_of_stack{ws2, cs2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_done(c), Wm.Wasm.Call.done{rs, ws1, cs1, n1}, Wm.Wasm.Call.out_of_stack{ws2, cs2}, e))

def call_eq.done_v(+v1: Sx.Wasm.Value, +ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +n1: Nat,
  +v2: Sx.Wasm.Value, +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +n2: Nat,
  e: {Wm.Wasm.Call.done{[v1], ws1, cs1, n1} == Wm.Wasm.Call.done{[v2], ws2, cs2, n2} : Wm.Wasm.Call}) ->
  {v1 == v2 : Sx.Wasm.Value}:
  Equal.cong(Wm.Wasm.Call, Sx.Wasm.Value, c => Call.done_v(c, v1), Wm.Wasm.Call.done{[v1], ws1, cs1, n1}, Wm.Wasm.Call.done{[v2], ws2, cs2, n2}, e)

def call_eq.done_s(+v1: Sx.Wasm.Value, +ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +n1: Nat,
  +v2: Sx.Wasm.Value, +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +n2: Nat,
  e: {Wm.Wasm.Call.done{[v1], ws1, cs1, n1} == Wm.Wasm.Call.done{[v2], ws2, cs2, n2} : Wm.Wasm.Call}) ->
  {ws1 == ws2 : Ex.Wasm.Store}:
  Equal.cong(Wm.Wasm.Call, Ex.Wasm.Store, c => Call.done_s(c, ws1), Wm.Wasm.Call.done{[v1], ws1, cs1, n1}, Wm.Wasm.Call.done{[v2], ws2, cs2, n2}, e)

def call_eq.trap_not_done(+ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +rs: List<&2, Sx.Wasm.Value>, +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +n2: Nat,
  e: {Wm.Wasm.Call.trap{ws1, cs1} == Wm.Wasm.Call.done{rs, ws2, cs2, n2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_trap(c), Wm.Wasm.Call.trap{ws1, cs1}, Wm.Wasm.Call.done{rs, ws2, cs2, n2}, e))

def call_eq.trap_not_nd(+ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>,
  e: {Wm.Wasm.Call.trap{ws1, cs1} == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_trap(c), Wm.Wasm.Call.trap{ws1, cs1}, Wm.Wasm.Call.not_done{}, e))

def call_eq.trap_not_oos(+ws1: Ex.Wasm.Store, +cs1: List<&2, Nat>, +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>,
  e: {Wm.Wasm.Call.trap{ws1, cs1} == Wm.Wasm.Call.out_of_stack{ws2, cs2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_trap(c), Wm.Wasm.Call.trap{ws1, cs1}, Wm.Wasm.Call.out_of_stack{ws2, cs2}, e))

def call_eq.nd_not_done(+rs: List<&2, Sx.Wasm.Value>, +ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +n2: Nat,
  e: {Wm.Wasm.Call.not_done{} == Wm.Wasm.Call.done{rs, ws2, cs2, n2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_nd(c), Wm.Wasm.Call.not_done{}, Wm.Wasm.Call.done{rs, ws2, cs2, n2}, e))

def call_eq.nd_not_trap(+ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>,
  e: {Wm.Wasm.Call.not_done{} == Wm.Wasm.Call.trap{ws2, cs2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_nd(c), Wm.Wasm.Call.not_done{}, Wm.Wasm.Call.trap{ws2, cs2}, e))

def call_eq.nd_not_oos(+ws2: Ex.Wasm.Store, +cs2: List<&2, Nat>,
  e: {Wm.Wasm.Call.not_done{} == Wm.Wasm.Call.out_of_stack{ws2, cs2} : Wm.Wasm.Call}) -> Empty:
  K.ft(Empty, Equal.cong(Wm.Wasm.Call, Bool, c => Call.is_nd(c), Wm.Wasm.Call.not_done{}, Wm.Wasm.Call.out_of_stack{ws2, cs2}, e))

def direct_call.ret(+k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>,
  +wd: Nt.Wd, +s2: Nt.State, +v: Sx.Wasm.Value, +gl2: Pc.Values(), +mem2: Ms.Two, +ds2: Do.Asks(), +used: Nat,
  hg2: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl2, mem2, s2),
  ew_q: {Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)) == Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used} : Wm.Wasm.Call},
  exp: Sm.ExportOut<sw, q, e0, rs0, xb0, bits0, ws0, func, reg_vs>,
  hv: Sa.Val(Sm.SimWorld.n(sw), wd, v)) ->
  DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0):
  match exp:
    case Sm.ExportOut.x86_oos{+k_x, +s_pre, hst, hoos, hhi, hhf}:
      Inl{(k_x, (s_pre, (hst, (hoos, (hhi, hhf)))))}
    case Sm.ExportOut.done{+k_x, +n_e, +v_ret, +e_end, +rs_end, +xb_end, +bits_end, +ws_end, +cs_end, ew_e, hst, _, hhi, _, erax, erip, hpin, edepth, senv_end}:
      (+hi, (+lo, (+ev_w, ri))) = hv
      +ec = Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used},
        Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)),
        Wm.Wasm.Call.done{[v_ret], ws_end, cs_end, n_e},
        Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, ew_q), ew_e)
      +ev = call_eq.done_v(v, Do.Store(o, gl2, mem2, s2), ds2, used, v_ret, ws_end, cs_end, n_e, ec)
      +ews = call_eq.done_s(v, Do.Store(o, gl2, mem2, s2), ds2, used, v_ret, ws_end, cs_end, n_e, ec)
      +erax_w: {XE.Regs.get(rs_end, 0) == H.W64(hi, lo) : Word(64n)} =
        Equal.trans(Word(64n), XE.Regs.get(rs_end, 0), St.Val64(v_ret), H.W64(hi, lo), erax,
          Equal.cong(Sx.Wasm.Value, Word(64n), z => St.Val64(z), v_ret, Sx.Wasm.Value.i64{H.W64(hi, lo)},
            Equal.trans(Sx.Wasm.Value, v_ret, v, Sx.Wasm.Value.i64{H.W64(hi, lo)}, Equal.sym(Sx.Wasm.Value, v, v_ret, ev), ev_w)))
      +senv2: Sm.SimEnv<sw, e_end, xb_end, Do.Store(o, gl2, mem2, s2)> =
        (%Equal.sym(Ex.Wasm.Store, Do.Store(o, gl2, mem2, s2), ws_end, ews) : Sm.SimEnv<sw, e_end, xb_end, _>; senv_end)
      Inr{(k_x, (hi, (lo, (gl2, (mem2, (e_end, (rs_end, (xb_end, (bits_end, (hst, (hhi, (ri, (erax_w, (erip, (hpin, (edepth, (hg2, senv2)))))))))))))))))}
    case Sm.ExportOut.trap{_, _, +ws_e, +cs_e, ew_e, _, _, _}:
      Empty.absurd(DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.done_not_trap([v], Do.Store(o, gl2, mem2, s2), ds2, used, ws_e, cs_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.trap{ws_e, cs_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, ew_q), ew_e)))
    case Sm.ExportOut.not_done{_, _, ew_e, _, _}:
      Empty.absurd(DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.done_not_nd([v], Do.Store(o, gl2, mem2, s2), ds2, used,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.not_done{},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, ew_q), ew_e)))
    case Sm.ExportOut.vm_oos{+ws_e, +cs_e, ew_e}:
      Empty.absurd(DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.done_not_oos([v], Do.Store(o, gl2, mem2, s2), ds2, used, ws_e, cs_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.out_of_stack{ws_e, cs_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, ew_q), ew_e)))

def direct_call.trap(+k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>,
  +ws_t: Ex.Wasm.Store, +cs_t: Do.Asks(),
  ew_q: {Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)) == Wm.Wasm.Call.trap{ws_t, cs_t} : Wm.Wasm.Call},
  exp: Sm.ExportOut<sw, q, e0, rs0, xb0, bits0, ws0, func, reg_vs>) ->
  DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0):
  match exp:
    case Sm.ExportOut.x86_oos{+k_x, +s_pre, hst, hoos, hhi, hhf}:
      Inl{(k_x, (s_pre, (hst, (hoos, (hhi, hhf)))))}
    case Sm.ExportOut.trap{+k_x, +s_pre, _, _, _, hst, htrap, hhi}:
      Inr{(k_x, (s_pre, (hst, (htrap, hhi))))}
    case Sm.ExportOut.done{_, +n_e, +v_ret, _, _, _, _, +ws_e, +cs_e, ew_e, _, _, _, _, _, _, _, _, _}:
      Empty.absurd(DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.trap_not_done(ws_t, cs_t, [v_ret], ws_e, cs_e, n_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.trap{ws_t, cs_t}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.done{[v_ret], ws_e, cs_e, n_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.trap{ws_t, cs_t}, ew_q), ew_e)))
    case Sm.ExportOut.not_done{_, _, ew_e, _, _}:
      Empty.absurd(DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.trap_not_nd(ws_t, cs_t,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.trap{ws_t, cs_t}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.not_done{},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.trap{ws_t, cs_t}, ew_q), ew_e)))
    case Sm.ExportOut.vm_oos{+ws_e, +cs_e, ew_e}:
      Empty.absurd(DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.trap_not_oos(ws_t, cs_t, ws_e, cs_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.trap{ws_t, cs_t}, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.out_of_stack{ws_e, cs_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), Wm.Wasm.Call.trap{ws_t, cs_t}, ew_q), ew_e)))

def direct_call.more(+k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +func: Sx.Wasm.Func, +reg_vs: List<&2, Sx.Wasm.Value>,
  ew_k: {Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)) == Wm.Wasm.Call.not_done{} : Wm.Wasm.Call},
  exp: Sm.ExportOut<sw, k, e0, rs0, xb0, bits0, ws0, func, reg_vs>) ->
  DirectOut(Nt.Res.more{}, k, q, sw, o, e0, rs0, xb0, bits0):
  match exp:
    case Sm.ExportOut.x86_oos{+k_x, +s_pre, hst, hoos, _, hhf}:
      Inl{(k_x, (s_pre, (hst, (hoos, hhf))))}
    case Sm.ExportOut.not_done{+k_x, +s_end, _, hst, hlo}:
      Inr{(k_x, (s_end, (hst, hlo)))}
    case Sm.ExportOut.done{_, +n_e, +v_ret, _, _, _, _, +ws_e, +cs_e, ew_e, _, _, _, _, _, _, _, _, _}:
      Empty.absurd(DirectOut(Nt.Res.more{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.nd_not_done([v_ret], ws_e, cs_e, n_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.not_done{}, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.done{[v_ret], ws_e, cs_e, n_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.not_done{}, ew_k), ew_e)))
    case Sm.ExportOut.trap{_, _, +ws_e, +cs_e, ew_e, _, _, _}:
      Empty.absurd(DirectOut(Nt.Res.more{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.nd_not_trap(ws_e, cs_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.not_done{}, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.trap{ws_e, cs_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.not_done{}, ew_k), ew_e)))
    case Sm.ExportOut.vm_oos{+ws_e, +cs_e, ew_e}:
      Empty.absurd(DirectOut(Nt.Res.more{}, k, q, sw, o, e0, rs0, xb0, bits0), call_eq.nd_not_oos(ws_e, cs_e,
        Equal.trans(Wm.Wasm.Call, Wm.Wasm.Call.not_done{}, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.out_of_stack{ws_e, cs_e},
          Equal.sym(Wm.Wasm.Call, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, func, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), Wm.Wasm.Call.not_done{}, ew_k), ew_e)))

def direct_call.ret_ended(+k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +ty: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +reg_vs: List<&2, Sx.Wasm.Value>,
  +wd: Nt.Wd, +s2: Nt.State, +v: Sx.Wasm.Value, +gl2: Pc.Values(), +mem2: Ms.Two, +ds2: Do.Asks(),
  hv: Sa.Val(Sm.SimWorld.n(sw), wd, v), hg2: Do.Glob(Sm.SimWorld.fx(sw), Sm.SimWorld.n(sw), gl2, mem2, s2),
  hen: Ts.Ended(R.End.done{[v]}, Do.Store(o, gl2, mem2, s2), ds2, q, q, R.resume(q, 0n, Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0))),
  exp: Sm.ExportOut<sw, q, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs>) ->
  DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0):
  match hen:
    case Inl{hl0}:
      (_, hlt) = hl0
      K.ff(DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0), Equal.trans(Bool, False{}, Nat.is_eq(q, q), True{}, Equal.sym(Bool, Nat.is_eq(q, q), False{}, K.lt.ne(q, q, hlt)), K.eq.refl(q)))
    case Inr{hr0}:
      (+used, (eres, _)) = hr0
      +c_q = S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0)
      +ew_q = Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, Sx.Wasm.Func{ty, ls, body}, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), R.resume(q, 0n, Sm.SimWorld.fx(sw), c_q), Wm.Wasm.Call.done{[v], Do.Store(o, gl2, mem2, s2), ds2, used}, wasm_call.eq_resume(q, Sm.SimWorld.fx(sw), ty, ls, body, reg_vs, ws0), eres)
      direct_call.ret(k, q, sw, o, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs, wd, s2, v, gl2, mem2, ds2, used, hg2, ew_q, exp, hv)

def direct_call.trap_ended(+k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +ty: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +reg_vs: List<&2, Sx.Wasm.Value>,
  +ws_t: Ex.Wasm.Store, +cs_t: Do.Asks(),
  hen: Ts.Ended(R.End.trap{}, ws_t, cs_t, q, q, R.resume(q, 0n, Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0))),
  exp: Sm.ExportOut<sw, q, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs>) ->
  DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0):
  match hen:
    case Inl{hl0}:
      (_, hlt) = hl0
      K.ff(DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0), Equal.trans(Bool, False{}, Nat.is_eq(q, q), True{}, Equal.sym(Bool, Nat.is_eq(q, q), False{}, K.lt.ne(q, q, hlt)), K.eq.refl(q)))
    case Inr{hr0}:
      (_, (eres, _)) = hr0
      +c_q = S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0)
      +ew_q = Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(q, Sm.SimWorld.fx(sw), 1n, Sx.Wasm.Func{ty, ls, body}, reg_vs, ws0, List.replicate(Nat, 1n+q, 16n)), R.resume(q, 0n, Sm.SimWorld.fx(sw), c_q), Wm.Wasm.Call.trap{ws_t, cs_t}, wasm_call.eq_resume(q, Sm.SimWorld.fx(sw), ty, ls, body, reg_vs, ws0), eres)
      direct_call.trap(k, q, sw, o, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs, ws_t, cs_t, ew_q, exp)

def direct_call.go(r: Nt.Res, +k: Nat, +q: Nat, +sw: Sm.SimWorld, +o: Ms.Out,
  +e0: Mc.Env, +rs0: XE.Regs, +xb0: XM.Bytes, +bits0: List<&2, Bool>, +ws0: Ex.Wasm.Store,
  +ty: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +reg_vs: List<&2, Sx.Wasm.Value>,
  hdoes_q: Do.Does(r, k, Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0), q, o, Sm.SimWorld.n(sw), Nil{}, List.replicate(Nat, q, 16n)),
  hdoes_k: Do.Does(r, k, Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, k, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0), q, o, Sm.SimWorld.n(sw), Nil{}, List.replicate(Nat, k, 16n)),
  fexp: @+f_vm: Nat -> Sm.ExportOut<sw, f_vm, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs>) ->
  DirectOut(r, k, q, sw, o, e0, rs0, xb0, bits0):
  match r hdoes_q hdoes_k:
    case Nt.Res.wrong{} _ _: Unit{}
    case Nt.Res.ret{+wd, +s2} Inl{href} _:
      refuse.absurd(DirectOut(Nt.Res.ret{wd, s2}, k, q, sw, o, e0, rs0, xb0, bits0), Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0), q, q, href)
    case Nt.Res.ret{+wd, +s2} Inr{hr0} _:
      (+v, (+gl2, (+mem2, (+ds2, (hv, (hg2, (_, hgoes))))))) = hr0
      +c_q = S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0)
      direct_call.ret_ended(k, q, sw, o, e0, rs0, xb0, bits0, ws0, ty, ls, body, reg_vs, wd, s2, v, gl2, mem2, ds2, hv, hg2,
        Ts.ended(q, Sm.SimWorld.fx(sw), c_q, R.End.done{[v]}, Do.Store(o, gl2, mem2, s2), ds2, q, {==}, hgoes), fexp(q))
    case Nt.Res.trap{} Inl{href} _:
      refuse.absurd(DirectOut(Nt.Res.trap{}, k, q, sw, o, e0, rs0, xb0, bits0), Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0), q, q, href)
    case Nt.Res.trap{} Inr{hr0} _:
      (+ws_t, (+cs_t, hgoes)) = hr0
      +c_q = S.At(S.Env.top(Nil{}, List.replicate(Nat, q, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0)
      direct_call.trap_ended(k, q, sw, o, e0, rs0, xb0, bits0, ws0, ty, ls, body, reg_vs, ws_t, cs_t,
        Ts.ended(q, Sm.SimWorld.fx(sw), c_q, R.End.trap{}, ws_t, cs_t, q, {==}, hgoes), fexp(q))
    case Nt.Res.more{} _ Inl{href}:
      refuse.absurd(DirectOut(Nt.Res.more{}, k, q, sw, o, e0, rs0, xb0, bits0), Sm.SimWorld.fx(sw), S.At(S.Env.top(Nil{}, List.replicate(Nat, k, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0), q, k, href)
    case Nt.Res.more{} _ Inr{hlong}:
      +c_k = S.At(S.Env.top(Nil{}, List.replicate(Nat, k, 16n)), body, Nil{}, WCa.Locals(reg_vs, ls), ws0)
      +ew_k = Equal.trans(Wm.Wasm.Call, Wm.Wasm.call(k, Sm.SimWorld.fx(sw), 1n, Sx.Wasm.Func{ty, ls, body}, reg_vs, ws0, List.replicate(Nat, 1n+k, 16n)), R.resume(k, 0n, Sm.SimWorld.fx(sw), c_k), Wm.Wasm.Call.not_done{}, wasm_call.eq_resume(k, Sm.SimWorld.fx(sw), ty, ls, body, reg_vs, ws0), R.not_done(k, Sm.SimWorld.fx(sw), c_k, hlong, 0n))
      direct_call.more(k, q, sw, o, e0, rs0, xb0, bits0, ws0, Sx.Wasm.Func{ty, ls, body}, reg_vs, ew_k, fexp(k))
