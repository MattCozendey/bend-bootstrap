import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/double.bend as Dou
import ../../../shared/proofs/word.bend as Wp
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/start.bend as Ss
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../impl.bend as Lk
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./head.bend as Hd
import ./decode.bend as De
import ./decode_answers.bend as Dec
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./layout.bend as La
import ./may_slots.bend as Ms
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_answer.bend as Am
import ../../Machine/proofs/may_start.bend as Mst
import ../../Machine/proofs/may_wide.bend as Mw
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/starts.bend as Be
import ../../Machine/proofs/answers.bend as An
import ./host_step.bend as Hs
import ../../../../Shared/proofs/nums.bend as Nms

# L8 simulation of startup (pc = 0) and Boot.out
# ==============================================
#
# Proves:
# 1. `start.entry`: Md.Start(EntryCode(two, linked), ...) executes Ma.Op.go at pc = 0 and reaches pc = 6.
# 2. `boot.run`: Boot.out(Frames.pages(top)) either OOMs (if a grow is refused or exceeds most)
#    or establishes Sp.Inv + word 5 == 0 and jumps to Fn.turn().
# 3. `boot.ok` and `start.boot.ok`: when frames_pages, Rt.Start.pages(), 1 <= most < 65536
#    and Spirv.grants(grows) == True, Boot.out never OOMs and reaches Fn.turn() with Sp.Inv
#    and word 5 == 0.

# Nat / U32 arithmetic helpers
# ----------------------------

def least.le.r(a: Nat, b: Nat) -> Li.Le(Sv.Spirv.least(a, b), b):
  match a b:
    case 0n b0:
      K.le.add(0n, b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      least.le.r(p, q)

def u32.add.to(+a: U32, +b: U32, +hfit: {N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +ea : {U32.add(a, b) == Gr.U(Nat.add(na, nb)) : U32} =
    (%Equal.sym(U32, a, Gr.U(na), Nu.of(a)) : {U32.add(_, b) == Gr.U(Nat.add(na, nb)) : U32};
     %Equal.sym(U32, b, Gr.U(nb), Nu.of(b)) : {U32.add(Gr.U(na), _) == Gr.U(Nat.add(na, nb)) : U32};
     Equal.sym(U32, Gr.U(Nat.add(na, nb)), U32.add(Gr.U(na), Gr.U(nb)), Gr.nat(na, nb)))
  Equal.trans(Nat, U32.to_nat(U32.add(a, b)), U32.to_nat(Gr.U(Nat.add(na, nb))), Nat.add(na, nb),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(a, b), Gr.U(Nat.add(na, nb)), ea), Nu.to(Nat.add(na, nb), hfit))

def u32.le.of.nat(+a: U32, +b: U32, h: Li.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), Na.le.to(a, b)) : {_ == True{} : Bool}
  h

def u32.le.refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  u32.le.of.nat(a, a, K.le.refl(U32.to_nat(a)))

def u32.to_nat.pow2(+w: Nat, +hw: Li.Le(Nat.add(w, 1n), Nms.n32())) -> {U32.to_nat(O.Left(1, w)) == Q.times2(w, 1n) : Nat}:
  +e : {O.Left(Gr.U(1n), w) == Gr.U(Q.times2(w, 1n)) : U32} = Nu.left(w, 1n)
  +fw : {N.fits(Nat.add(w, 1n), Q.times2(w, 1n)) == True{} : Bool} = Dou.fits.times2(w, 1n, 1n, {==})
  +f32 : {N.fits(Nms.n32(), Q.times2(w, 1n)) == True{} : Bool} = Nu.small(Nat.add(w, 1n), Q.times2(w, 1n), hw, fw)
  %Equal.sym(U32, O.Left(Gr.U(1n), w), Gr.U(Q.times2(w, 1n)), e) : {U32.to_nat(_) == Q.times2(w, 1n) : Nat}
  Nu.to(Q.times2(w, 1n), f32)

def u32.to_nat.most() -> {U32.to_nat(65536) == Q.times2(Nms.n16(), 1n) : Nat}:
  %Equal.sym(U32, 65536, O.Left(1, Nms.n16()), {==}) : {U32.to_nat(_) == Q.times2(Nms.n16(), 1n) : Nat}
  u32.to_nat.pow2(Nms.n16(), {==})

def u32.lt_most.fits16(+x: U32, h: {U32.is_lt(x, 65536) == True{} : Bool}) -> {N.fits(Nms.n16(), U32.to_nat(x)) == True{} : Bool}:
  Wr.lt.fits.of(Nms.n16(), U32.to_nat(x),
    K.lt.le(U32.to_nat(x), Q.times2(Nms.n16(), 1n),
      (%u32.to_nat.most() : {Nat.is_lt(U32.to_nat(x), _) == True{} : Bool}; Q.lt.nat(x, 65536, h))))

def u32.mul.page.le(+a: U32, +b: U32, +hle: {U32.is_le(a, b) == True{} : Bool}, +hb: {U32.is_lt(b, 65536) == True{} : Bool}) ->
  {U32.is_le(U32.mul(a, 16384), U32.mul(b, 16384)) == True{} : Bool}:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +hnab = Q.le.nat(a, b, hle)
  +hfb : {N.fits(Nms.n16(), nb) == True{} : Bool} = u32.lt_most.fits16(b, hb)
  +hfa : {N.fits(Nms.n16(), na) == True{} : Bool} = N.fits.le(Nms.n16(), na, nb, hnab, hfb)
  +ea : {U32.mul(a, 16384) == Gr.U(Q.times2(14n, na)) : U32} =
    (%Na.from.to(a) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, na)) : U32}; Fr.u32.mul.page(na, hfa))
  +eb : {U32.mul(b, 16384) == Gr.U(Q.times2(14n, nb)) : U32} =
    (%Na.from.to(b) : {U32.mul(_, 16384) == Gr.U(Q.times2(14n, nb)) : U32}; Fr.u32.mul.page(nb, hfb))
  +f30b = Dou.fits.times2(14n, Nms.n16(), nb, hfb)
  +f30a = Dou.fits.times2(14n, Nms.n16(), na, hfa)
  +hle14 : Li.Le(Q.times2(14n, na), Q.times2(14n, nb)) =
    (%Fr.mul.times2(14n, na) : Li.Le(_, Q.times2(14n, nb));
     %Fr.mul.times2(14n, nb) : Li.Le(Nat.mul(na, Q.times2(14n, 1n)), _);
     Fr.mul.le.l(na, nb, Q.times2(14n, 1n), hnab))
  +ecmp = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(Gr.U(Q.times2(14n, na)), Gr.U(Q.times2(14n, nb))), Nat.cmp(Q.times2(14n, na), Q.times2(14n, nb)),
    Nu.cmp(Q.times2(14n, na), Q.times2(14n, nb), Nu.small(Nms.n30(), Q.times2(14n, na), {==}, f30a), Nu.small(Nms.n30(), Q.times2(14n, nb), {==}, f30b)))
  %Equal.sym(U32, U32.mul(a, 16384), Gr.U(Q.times2(14n, na)), ea) : {U32.is_le(_, U32.mul(b, 16384)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(b, 16384), Gr.U(Q.times2(14n, nb)), eb) : {U32.is_le(Gr.U(Q.times2(14n, na)), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_le(Gr.U(Q.times2(14n, na)), Gr.U(Q.times2(14n, nb))), Nat.is_le(Q.times2(14n, na), Q.times2(14n, nb)), True{}, ecmp, hle14)

def u32.inc.from(+k: Nat) -> {U32.inc(U32.from_nat(k)) == U32.from_nat(1n+k) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.inc(_) == U32.from_nat(1n+k) : U32}
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.inc(Gr.U(k)) == _ : U32}
  {==}

# Spirv.grown bounds and non-OOM guarantee
# ----------------------------------------

def grown.bounds.if(b: Bool, +k: Nat, +old: U32, +req: U32, +most: U32,
  +hold: {U32.is_le(old, most) == True{} : Bool},
  +eb: {U32.is_lt(U32.sub(most, old), req) == b : Bool}) ->
  K.P2({U32.is_le(old, Bool.pick(U32, b, old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req)))))))) == True{} : Bool},
    {U32.is_le(Bool.pick(U32, b, old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))), most) == True{} : Bool}):
  match b eb:
    case True{} _:
      (u32.le.refl(old), hold)
    case False{} +ef:
      +room = U32.sub(most, old)
      +hreq_room = Oi.u32.lt_not_le(room, req, ef)
      +er = Wp.u32.sub.to_nat(most, old, hold)
      +ed = Wp.u32.sub.to_nat(room, req, hreq_room)
      +ex = Sv.Spirv.least(k, U32.to_nat(U32.sub(room, req)))
      +hle_ex = least.le.r(k, U32.to_nat(U32.sub(room, req)))
      +hfit_ex = N.fits.le(Nms.n32(), ex, U32.to_nat(U32.sub(room, req)), hle_ex, Na.to.fits(U32.sub(room, req)))
      +eex : {U32.to_nat(U32.from_nat(ex)) == ex : Nat} = U321.to.from(ex, hfit_ex)
      +hsum1_le : Li.Le(Nat.add(U32.to_nat(req), ex), U32.to_nat(room)) =
        (%K.le.sub(U32.to_nat(req), U32.to_nat(room), Q.le.nat(req, room, hreq_room)) : Li.Le(Nat.add(U32.to_nat(req), ex), _);
         Li.le([U32.to_nat(req), ex, Nat.sub(U32.to_nat(room), U32.to_nat(req))],
           [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}},
           ((%ed : Li.Le(ex, _); hle_ex), Unit{}), {==}))
      +hfit1 : {N.fits(Nms.n32(), Nat.add(U32.to_nat(req), U32.to_nat(U32.from_nat(ex)))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.from_nat(ex)), ex, eex) : {N.fits(Nms.n32(), Nat.add(U32.to_nat(req), _)) == True{} : Bool};
         N.fits.le(Nms.n32(), Nat.add(U32.to_nat(req), ex), U32.to_nat(room), hsum1_le, Na.to.fits(room)))
      +es1 : {U32.to_nat(U32.add(req, U32.from_nat(ex))) == Nat.add(U32.to_nat(req), ex) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.add(req, U32.from_nat(ex))), Nat.add(U32.to_nat(req), U32.to_nat(U32.from_nat(ex))), Nat.add(U32.to_nat(req), ex),
          u32.add.to(req, U32.from_nat(ex), hfit1), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(req), z), U32.to_nat(U32.from_nat(ex)), ex, eex))
      +hsum2_le : Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), U32.to_nat(most)) =
        (%Equal.sym(Nat, U32.to_nat(U32.add(req, U32.from_nat(ex))), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Nat.add(U32.to_nat(old), _), U32.to_nat(most));
         %K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, hold)) : Li.Le(Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex)), _);
         %er : Li.Le(Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex)), Nat.add(U32.to_nat(old), _));
         Li.le([U32.to_nat(old), Nat.add(U32.to_nat(req), ex), U32.to_nat(room)],
           [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (hsum1_le, Unit{}), {==}))
      +hfit2 = N.fits.le(Nms.n32(), Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), U32.to_nat(most), hsum2_le, Na.to.fits(most))
      +es2 = u32.add.to(old, U32.add(req, U32.from_nat(ex)), hfit2)
      (u32.le.of.nat(old, U32.add(old, U32.add(req, U32.from_nat(ex))),
         (%Equal.sym(Nat, U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex)))), Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), es2) : Li.Le(U32.to_nat(old), _);
          Li.le([U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}))),
       u32.le.of.nat(U32.add(old, U32.add(req, U32.from_nat(ex))), most,
         (%Equal.sym(Nat, U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex)))), Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), es2) : Li.Le(_, U32.to_nat(most));
          hsum2_le)))

# LAW: Spirv.grown always returns a value in [old, most] whenever old <= most
def grown.bounds(x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: {U32.is_le(old, most) == True{} : Bool}) ->
  K.P2({U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool},
    {U32.is_le(Sv.Spirv.grown(x, old, req, most), most) == True{} : Bool}):
  match x:
    case None{}:
      (u32.le.refl(old), hold)
    case Some{+k}:
      %Equal.sym(Bool, U32.is_le(old, most), True{}, hold) :
        K.P2({U32.is_le(old, Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, old), req), old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))), old)) == True{} : Bool},
          {U32.is_le(Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, old), req), old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))), old), most) == True{} : Bool})
      grown.bounds.if(U32.is_lt(U32.sub(most, old), req), k, old, req, most, hold, {==})

def grown.ge.old(+x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: {U32.is_le(old, most) == True{} : Bool}) ->
  {U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool}:
  K.p2.fst({U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool},
    {U32.is_le(Sv.Spirv.grown(x, old, req, most), most) == True{} : Bool},
    grown.bounds(x, old, req, most, hold))

def grown.le.most(+x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: {U32.is_le(old, most) == True{} : Bool}) ->
  {U32.is_le(Sv.Spirv.grown(x, old, req, most), most) == True{} : Bool}:
  K.p2.snd({U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool},
    {U32.is_le(Sv.Spirv.grown(x, old, req, most), most) == True{} : Bool},
    grown.bounds(x, old, req, most, hold))

def grown.ge.lt.if(le: Bool, x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold_lt: {U32.is_lt(old, 65536) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +ele: {U32.is_le(old, most) == le : Bool}) ->
  K.P2({U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool},
    {U32.is_lt(Sv.Spirv.grown(x, old, req, most), 65536) == True{} : Bool}):
  match le x ele:
    case True{} +x0 +elt:
      (grown.ge.old(x0, old, req, most, elt), Q.le.lt.trans(Sv.Spirv.grown(x0, old, req, most), most, 65536, grown.le.most(x0, old, req, most, elt), hmost_lt))
    case False{} None{} _:
      (u32.le.refl(old), hold_lt)
    case False{} Some{+k} +elf:
      %Equal.sym(Bool, U32.is_le(old, most), False{}, elf) :
        K.P2({U32.is_le(old, Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, old), req), old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))), old)) == True{} : Bool},
          {U32.is_lt(Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, old), req), old, U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))), old), 65536) == True{} : Bool})
      (u32.le.refl(old), hold_lt)

def grown.ge.lt(+x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold_lt: {U32.is_lt(old, 65536) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool}) ->
  K.P2({U32.is_le(old, Sv.Spirv.grown(x, old, req, most)) == True{} : Bool},
    {U32.is_lt(Sv.Spirv.grown(x, old, req, most), 65536) == True{} : Bool}):
  grown.ge.lt.if(U32.is_le(old, most), x, old, req, most, hold_lt, hmost_lt, {==})

# LAW: when grants(gs) == True, Spirv.answer(gs) is Some and grants(rest(gs)) == True (CPS)
def grants.split.cps(-R: Type, gs: List<&2, Maybe<&2, Nat>>, h: {Sv.Spirv.grants(gs) == True{} : Bool},
  go: @+k: Nat -> {Sv.Spirv.answer(gs) == Some{k} : Maybe<&2, Nat>} -> {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, gs)) == True{} : Bool} -> R) -> R:
  match gs h go:
    case Nil{} _ g0:
      g0(0n)({==})({==})
    case Con{None{}, _} hf _:
      K.ff(R, hf)
    case Con{Some{+k}, _} ht g0:
      g0(k)({==})(ht)

# LAW: when answer is Some{k} and old + req <= most (without U32 overflow), grown >= old + req
def grown.ok(+k: Nat, +old: U32, +req: U32, +most: U32,
  +hold: {U32.is_le(old, most) == True{} : Bool},
  +htot: Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(most))) ->
  {U32.is_lt(Sv.Spirv.grown(Some{k}, old, req, most), U32.add(old, req)) == False{} : Bool}:
  +room = U32.sub(most, old)
  +er = Wp.u32.sub.to_nat(most, old, hold)
  +hsub = K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, hold))
  +hreq_room_nat : Li.Le(U32.to_nat(req), U32.to_nat(room)) =
    (%Equal.sym(Nat, U32.to_nat(room), Nat.sub(U32.to_nat(most), U32.to_nat(old)), er) : Li.Le(U32.to_nat(req), _);
     Li.le([U32.to_nat(old), U32.to_nat(req), Nat.sub(U32.to_nat(most), U32.to_nat(old))],
       [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}],
       Li.E.v{1n}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(U32.to_nat(old), Nat.sub(U32.to_nat(most), U32.to_nat(old))), U32.to_nat(most), hsub) : Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), _); htot), Unit{}), {==}))
  +hreq_room = u32.le.of.nat(req, room, hreq_room_nat)
  +hnlt : {U32.is_lt(room, req) == False{} : Bool} = Q.le.not(req, room, hreq_room)
  +ed = Wp.u32.sub.to_nat(room, req, hreq_room)
  +ex = Sv.Spirv.least(k, U32.to_nat(U32.sub(room, req)))
  +hle_ex = least.le.r(k, U32.to_nat(U32.sub(room, req)))
  +hfit_ex = N.fits.le(Nms.n32(), ex, U32.to_nat(U32.sub(room, req)), hle_ex, Na.to.fits(U32.sub(room, req)))
  +eex = U321.to.from(ex, hfit_ex)
  +hsum1_le : Li.Le(Nat.add(U32.to_nat(req), ex), U32.to_nat(room)) =
    (%K.le.sub(U32.to_nat(req), U32.to_nat(room), hreq_room_nat) : Li.Le(Nat.add(U32.to_nat(req), ex), _);
     Li.le([U32.to_nat(req), ex, Nat.sub(U32.to_nat(room), U32.to_nat(req))],
       [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}},
       ((%ed : Li.Le(ex, _); hle_ex), Unit{}), {==}))
  +hfit1 : {N.fits(Nms.n32(), Nat.add(U32.to_nat(req), U32.to_nat(U32.from_nat(ex)))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(ex)), ex, eex) : {N.fits(Nms.n32(), Nat.add(U32.to_nat(req), _)) == True{} : Bool};
     N.fits.le(Nms.n32(), Nat.add(U32.to_nat(req), ex), U32.to_nat(room), hsum1_le, Na.to.fits(room)))
  +es1 : {U32.to_nat(U32.add(req, U32.from_nat(ex))) == Nat.add(U32.to_nat(req), ex) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.add(req, U32.from_nat(ex))), Nat.add(U32.to_nat(req), U32.to_nat(U32.from_nat(ex))), Nat.add(U32.to_nat(req), ex),
      u32.add.to(req, U32.from_nat(ex), hfit1), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(req), z), U32.to_nat(U32.from_nat(ex)), ex, eex))
  +hsum2_le : Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), U32.to_nat(most)) =
    (%Equal.sym(Nat, U32.to_nat(U32.add(req, U32.from_nat(ex))), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Nat.add(U32.to_nat(old), _), U32.to_nat(most));
     %K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, hold)) : Li.Le(Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex)), _);
     %er : Li.Le(Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex)), Nat.add(U32.to_nat(old), _));
     Li.le([U32.to_nat(old), Nat.add(U32.to_nat(req), ex), U32.to_nat(room)],
       [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (hsum1_le, Unit{}), {==}))
  +hfit2 = N.fits.le(Nms.n32(), Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), U32.to_nat(most), hsum2_le, Na.to.fits(most))
  +es2 = u32.add.to(old, U32.add(req, U32.from_nat(ex)), hfit2)
  +hfit_or = N.fits.le(Nms.n32(), Nat.add(U32.to_nat(old), U32.to_nat(req)), U32.to_nat(most), htot, Na.to.fits(most))
  +esor = u32.add.to(old, req, hfit_or)
  +hle_res : {U32.is_le(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex)))) == True{} : Bool} =
    u32.le.of.nat(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex))),
      (%Equal.sym(Nat, U32.to_nat(U32.add(old, req)), Nat.add(U32.to_nat(old), U32.to_nat(req)), esor) : Li.Le(_, U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex)))));
       %Equal.sym(Nat, U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex)))), Nat.add(U32.to_nat(old), U32.to_nat(U32.add(req, U32.from_nat(ex)))), es2) : Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), _);
       %Equal.sym(Nat, U32.to_nat(U32.add(req, U32.from_nat(ex))), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Nat.add(U32.to_nat(old), U32.to_nat(req)), Nat.add(U32.to_nat(old), _));
       Li.le([U32.to_nat(old), U32.to_nat(req), ex], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==})))
  %Equal.sym(Bool, U32.is_le(old, most), True{}, hold) :
    {U32.is_lt(Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(room, req), old, U32.add(old, U32.add(req, U32.from_nat(ex)))), old), U32.add(old, req)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(room, req), False{}, hnlt) : {U32.is_lt(Bool.pick(U32, _, old, U32.add(old, U32.add(req, U32.from_nat(ex)))), U32.add(old, req)) == False{} : Bool}
  Q.le.not(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex))), hle_res)

# Frames.pages -> Fr.Frame.end(top) <= 8192 * Frames.pages(top)
# -------------------------------------------------------------

def half.le.dbl(k: Nat) -> Li.Le(1n+k, Nat.double(1n+Q.half(k))):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+m:
      half.le.dbl(m)

def halved.bound(w: Nat, +k: Nat) -> Li.Le(1n+k, Q.times2(w, 1n+Q.halved(w, k))):
  match w:
    case 0n:
      K.le.refl(1n+k)
    case 1n++p:
      +ih = halved.bound(p, Q.half(k))
      %Q.times2.out(p, 1n+Q.halved(p, Q.half(k))) : Li.Le(1n+k, _)
      +h2 : Li.Le(Nat.double(1n+Q.half(k)), Nat.double(Q.times2(p, 1n+Q.halved(p, Q.half(k))))) =
        (%Equal.sym(Nat, Nat.double(1n+Q.half(k)), Nat.add(1n+Q.half(k), 1n+Q.half(k)), Q.twice(1n+Q.half(k))) : Li.Le(_, Nat.double(Q.times2(p, 1n+Q.halved(p, Q.half(k)))));
         %Equal.sym(Nat, Nat.double(Q.times2(p, 1n+Q.halved(p, Q.half(k)))), Nat.add(Q.times2(p, 1n+Q.halved(p, Q.half(k))), Q.times2(p, 1n+Q.halved(p, Q.half(k)))), Q.twice(Q.times2(p, 1n+Q.halved(p, Q.half(k))))) : Li.Le(Nat.add(1n+Q.half(k), 1n+Q.half(k)), _);
         Li.le([1n+Q.half(k), Q.times2(p, 1n+Q.halved(p, Q.half(k)))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
           Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ih, (ih, Unit{})), {==}))
      K.le.trans(1n+k, Nat.double(1n+Q.half(k)), Nat.double(Q.times2(p, 1n+Q.halved(p, Q.half(k)))), half.le.dbl(k), h2)

def mul32.dbl(top: Nat) -> {Nat.mul(Nms.n32(), top) == Nat.mul(Nms.n16(), Nat.double(top)) : Nat}:
  match top:
    case 0n:
      {==}
    case 1n++p:
      +e1 : {Nat.mul(Nms.n16(), 2n+Nat.double(p)) == Nat.add(Nms.n32(), Nat.mul(Nms.n16(), Nat.double(p))) : Nat} =
        (%Li.mul.flip(2n+Nat.double(p), Nms.n16()) : {_ == Nat.add(Nms.n32(), Nat.mul(Nms.n16(), Nat.double(p))) : Nat};
         %Li.mul.flip(Nat.double(p), Nms.n16()) : {Nat.add(Nms.n16(), Nat.add(Nms.n16(), Nat.mul(Nat.double(p), Nms.n16()))) == Nat.add(Nms.n32(), _) : Nat};
         {==})
      %Equal.sym(Nat, Nat.mul(Nms.n16(), 2n+Nat.double(p)), Nat.add(Nms.n32(), Nat.mul(Nms.n16(), Nat.double(p))), e1) : {Nat.mul(Nms.n32(), 1n+p) == _ : Nat}
      +e2 : {Nat.mul(Nms.n32(), 1n+p) == Nat.add(Nms.n32(), Nat.mul(Nms.n32(), p)) : Nat} =
        (%Li.mul.flip(1n+p, Nms.n32()) : {_ == Nat.add(Nms.n32(), Nat.mul(Nms.n32(), p)) : Nat};
         %Li.mul.flip(p, Nms.n32()) : {Nat.add(Nms.n32(), Nat.mul(p, Nms.n32())) == Nat.add(Nms.n32(), _) : Nat}; {==})
      %Equal.sym(Nat, Nat.mul(Nms.n32(), 1n+p), Nat.add(Nms.n32(), Nat.mul(Nms.n32(), p)), e2) : {_ == Nat.add(Nms.n32(), Nat.mul(Nms.n16(), Nat.double(p))) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(Nms.n32(), x), Nat.mul(Nms.n32(), p), Nat.mul(Nms.n16(), Nat.double(p)), mul32.dbl(p))

def shrn.comm(k: Nat, w: Word(Nms.n32())) -> {Word.shr(Nms.n32(), Sd.Word.shr_by(Nms.n32(), k, w)) == Sd.Word.shr_by(Nms.n32(), 1n+k, w) : Word(Nms.n32())}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shrn.comm(p, Word.shr(Nms.n32(), w))

def u32.shr.right(+p: Nat, x: U32) -> {U32.shr(O.Right(x, p)) == O.Right(x, 1n+p) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.shr(Nms.n32(), Sd.Word.shr_by(Nms.n32(), p, w)), Sd.Word.shr_by(Nms.n32(), 1n+p, w), shrn.comm(p, w))

def u32.shrn.eq(k: Nat, +x: U32) -> {U32.shrn(x, k) == O.Right(x, k) : U32}:
  match k:
    case 0n:
      match x:
        case U32{_}:
          {==}
    case 1n++p:
      %Equal.sym(U32, U32.shrn(x, p), O.Right(x, p), u32.shrn.eq(p, x)) : {U32.shr(_) == O.Right(x, 1n+p) : U32}
      u32.shr.right(p, x)

def halved.le(w: Nat, +k: Nat) -> Li.Le(Q.halved(w, k), k):
  match w:
    case 0n:
      K.le.refl(k)
    case 1n++p:
      K.le.trans(Q.halved(p, Q.half(k)), Q.half(k), k, halved.le(p, Q.half(k)), Q.half.le(k))

# LAW: when top fits in 24 bits, Frame.end(top) <= 8192 * Frames.pages(top)
def frames.pages.end(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) ->
  Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(Lk.Frames.pages(U32.from_nat(top))))):
  +m32 = Nat.mul(Nms.n32(), top)
  +em32 : {Nat.mul(top, Nms.n32()) == Q.times2(5n, top) : Nat} = Fr.mul.times2(5n, top)
  +f29m : {N.fits(Nms.n29(), m32) == True{} : Bool} =
    (%Li.mul.flip(top, Nms.n32()) : {N.fits(Nms.n29(), _) == True{} : Bool};
     %Equal.sym(Nat, Nat.mul(top, Nms.n32()), Q.times2(5n, top), em32) : {N.fits(Nms.n29(), _) == True{} : Bool};
     Dou.fits.times2(5n, Nms.n24(), top, ht))
  +k = Nat.add(Nms.n63(), m32)
  +hfk : {N.fits(Nms.n30(), k) == True{} : Bool} = Su.fits.sum(Nms.n63(), m32, Nms.n29(), {==}, f29m)
  +f32k = Nu.small(Nms.n30(), k, {==}, hfk)
  +ek_u32 : {U32.add(63, U32.mul(32, U32.from_nat(top))) == Gr.U(k) : U32} =
    (%Equal.sym(U32, U32.mul(U32.from_nat(Nms.n32()), U32.from_nat(top)), Gr.U(m32), Wr.u32.mul.nat(Nms.n32(), top, {==})) :
      {U32.add(63, _) == Gr.U(k) : U32};
     Equal.sym(U32, Gr.U(k), U32.add(Gr.U(Nms.n63()), Gr.U(m32)), Gr.nat(Nms.n63(), m32)))
  +hsh : {U32.shrn(Gr.U(k), 13n) == Gr.U(Q.halved(13n, k)) : U32} =
    Equal.trans(U32, U32.shrn(Gr.U(k), 13n), O.Right(Gr.U(k), 13n), Gr.U(Q.halved(13n, k)),
      u32.shrn.eq(13n, Gr.U(k)), Nu.right(13n, k, f32k))
  +hfp : {Lk.Frames.pages(U32.from_nat(top)) == U32.from_nat(1n+Q.halved(13n, k)) : U32} =
    (%Equal.sym(U32, U32.add(63, U32.mul(32, U32.from_nat(top))), Gr.U(k), ek_u32) : {U32.inc(U32.shrn(_, 13n)) == U32.from_nat(1n+Q.halved(13n, k)) : U32};
     %Equal.sym(U32, U32.shrn(Gr.U(k), 13n), Gr.U(Q.halved(13n, k)), hsh) : {U32.inc(_) == U32.from_nat(1n+Q.halved(13n, k)) : U32};
     %Equal.sym(U32, U32.from_nat(1n+Q.halved(13n, k)), Gr.U(1n+Q.halved(13n, k)), N.u32.from(1n+Q.halved(13n, k))) : {U32.inc(Gr.U(Q.halved(13n, k))) == _ : U32}; {==})
  +f30h : {N.fits(Nms.n30(), Q.halved(13n, k)) == True{} : Bool} =
    N.fits.le(Nms.n30(), Q.halved(13n, k), k, halved.le(13n, k), hfk)
  +f32h1 : {N.fits(Nms.n32(), 1n+Q.halved(13n, k)) == True{} : Bool} =
    Nu.small(Nms.n31(), 1n+Q.halved(13n, k), {==}, Su.fits.sum(1n, Q.halved(13n, k), Nms.n30(), {==}, f30h))
  +efp_nat : {U32.to_nat(Lk.Frames.pages(U32.from_nat(top))) == 1n+Q.halved(13n, k) : Nat} =
    Equal.trans(Nat, U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), U32.to_nat(U32.from_nat(1n+Q.halved(13n, k))), 1n+Q.halved(13n, k),
      Equal.cong(U32, Nat, u => U32.to_nat(u), Lk.Frames.pages(U32.from_nat(top)), U32.from_nat(1n+Q.halved(13n, k)), hfp),
      U321.to.from(1n+Q.halved(13n, k), f32h1))
  %Equal.sym(Nat, U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), 1n+Q.halved(13n, k), efp_nat) : Li.Le(Fr.Frame.end(top), Q.times2(13n, _))
  %mul32.dbl(top) : Li.Le(Nat.add(Nms.n64(), _), Q.times2(13n, 1n+Q.halved(13n, k)))
  halved.bound(13n, k)

# LAW: 64 + ((2 * top) >> 1) == Fr.Alt(0n, top, False{}) when top fits in 24 bits
def alt.start.eq(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) ->
  {U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)) == U32.from_nat(Fr.Alt(0n, top, False{})) : U32}:
  +emul : {U32.mul(2, U32.from_nat(top)) == Gr.U(Nat.double(top)) : U32} =
    (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : {U32.mul(2, U32.from_nat(top)) == Gr.U(_) : U32};
     Equal.trans(U32, U32.mul(U32.from_nat(2n), U32.from_nat(top)), Gr.U(Nat.mul(2n, top)), Gr.U(Nat.add(top, top)),
       Wr.u32.mul.nat(2n, top, {==}),
       Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(top, Nat.add(top, 0n)), Nat.add(top, top),
         Equal.cong(Nat, Nat, y => Nat.add(top, y), Nat.add(top, 0n), top, K.add.zero(top)))))
  +f31t : {N.fits(Nms.n31(), top) == True{} : Bool} = N.fits.more(Nms.n24(), 7n, top, ht)
  +er : {O.Right(U32.mul(2, U32.from_nat(top)), 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, U32.mul(2, U32.from_nat(top)), Gr.U(Nat.double(top)), emul) : {O.Right(_, 1n) == Gr.U(top) : U32};
     Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top),
       Nu.right(1n, Nat.double(top), Q.fits.double(top, Nms.n31(), f31t)),
       Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, Rf.half.double(top))))
  %Equal.sym(U32, O.Right(U32.mul(2, U32.from_nat(top)), 1n), Gr.U(top), er) : {U32.add(64, _) == U32.from_nat(Nat.add(Nms.n64(), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Nms.n64(), top)), Gr.U(Nat.add(Nms.n64(), top)), N.u32.from(Nat.add(Nms.n64(), top))) : {U32.add(64, Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nms.n64(), top)), U32.add(Gr.U(Nms.n64()), Gr.U(top)), Gr.nat(Nms.n64(), top))

# Re.Ok for Rp.Start.regs() (zero unary blowup)
# ---------------------------------------------

def u32.fits.add(+a: U32, +b: U32, +hge: {U32.is_ge(U32.add(a, b), b) == True{} : Bool}) ->
  {N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}:
  +e1 : {Bool.not(H.carry(a, b)) == True{} : Bool} =
    Equal.trans(Bool, Bool.not(H.carry(a, b)), U32.is_ge(U32.add(a, b), b), True{},
      Equal.sym(Bool, U32.is_ge(U32.add(a, b), b), Bool.not(H.carry(a, b)), Su.over(a, b)), hge)
  +e2 : {H.carry(a, b) == Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b)))) : Bool} =
    (%Na.from.to(a) : {H.carry(_, b) == Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b)))) : Bool};
     %Na.from.to(b) : {H.carry(U32.from_nat(U32.to_nat(a)), _) == Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b)))) : Bool};
     Su.carry(U32.to_nat(a), U32.to_nat(b), Na.to.fits(a), Na.to.fits(b)))
  +e3 : {Bool.not(Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))))) == True{} : Bool} =
    (%e2 : {Bool.not(_) == True{} : Bool}; e1)
  Equal.trans(Bool, N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))),
    Bool.not(Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))))), True{},
    Equal.sym(Bool, Bool.not(Bool.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))))), N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))),
      Bo.not.not(N.fits(Nms.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))))), e3)

def adr.ok(+n: Re.Nums, +k: Nat, +h: {N.fits(Nms.n32(), k) == True{} : Bool}) -> Re.Ok(n, Nt.Wd.adr{k}):
  (%Equal.sym(Bool, Nt.Nat.fits(k), N.fits(Nms.n32(), k), Wp.nat.fits.eq(k)) : {Nt.Op.fit(_, Nt.Wd.adr{k}) == Some{Nt.Wd.adr{k}} : Maybe<&2, Nt.Wd>};
   %Equal.sym(Bool, N.fits(Nms.n32(), k), True{}, h) : {Nt.Op.fit(_, Nt.Wd.adr{k}) == Some{Nt.Wd.adr{k}} : Maybe<&2, Nt.Wd>};
   {==}, Unit{})

def sub.le.l(a: Nat, b: Nat) -> Li.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.le.refl(1n+p)
    case 1n++p 1n++q:
      K.le.succ(Nat.sub(p, q), p, sub.le.l(p, q))

def word.fits(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), h: {Sd.Word.high(k, m, w) == Word.zero(m) : Word(m)}) ->
  {N.fits(k, N.to(Nat.add(k, m), w)) == True{} : Bool}:
  +lo = Sd.Word.low(k, m, w)
  +ew : {w == Sd.Word.pad(k, m, lo) : Word(Nat.add(k, m))} =
    Equal.trans(Word(Nat.add(k, m)), w, Sd.Word.cat(k, m, lo, Word.zero(m)), Sd.Word.pad(k, m, lo),
      Equal.trans(Word(Nat.add(k, m)), w, Sd.Word.cat(k, m, lo, Sd.Word.high(k, m, w)), Sd.Word.cat(k, m, lo, Word.zero(m)),
        Equal.sym(Word(Nat.add(k, m)), Sd.Word.cat(k, m, lo, Sd.Word.high(k, m, w)), w, Wd.cat.eta(k, m, w)),
        Equal.cong(Word(m), Word(Nat.add(k, m)), hi => Sd.Word.cat(k, m, lo, hi), Sd.Word.high(k, m, w), Word.zero(m), h)),
      Equal.sym(Word(Nat.add(k, m)), Sd.Word.pad(k, m, lo), Sd.Word.cat(k, m, lo, Word.zero(m)), Wd.pad.cat(k, m, lo)))
  +et : {N.to(Nat.add(k, m), w) == N.to(k, lo) : Nat} =
    Equal.trans(Nat, N.to(Nat.add(k, m), w), N.to(Nat.add(k, m), Sd.Word.pad(k, m, lo)), N.to(k, lo),
      Equal.cong(Word(Nat.add(k, m)), Nat, u => N.to(Nat.add(k, m), u), w, Sd.Word.pad(k, m, lo), ew),
      N.to.pad(k, m, lo))
  %Equal.sym(Nat, N.to(Nat.add(k, m), w), N.to(k, lo), et) : {N.fits(k, _) == True{} : Bool}
  Dou.fits.to(k, lo)

def u32.hi16(x: U32) -> Word(Nms.n16()):
  match x:
    case U32{w}:
      Sd.Word.high(Nms.n16(), Nms.n16(), w)

def u32.fits16(x: U32, h: {u32.hi16(x) == Word.zero(Nms.n16()) : Word(Nms.n16())}) -> {N.fits(Nms.n16(), U32.to_nat(x)) == True{} : Bool}:
  match x h:
    case U32{+w} h0:
      word.fits(Nms.n16(), Nms.n16(), w, h0)

def u32.hi30(x: U32) -> Word(2n):
  match x:
    case U32{w}:
      Sd.Word.high(Nms.n30(), 2n, w)

def u32.fits30(x: U32, h: {u32.hi30(x) == Word.zero(2n) : Word(2n)}) -> {N.fits(Nms.n30(), U32.to_nat(x)) == True{} : Bool}:
  match x h:
    case U32{+w} h0:
      word.fits(Nms.n30(), 2n, w, h0)

def fits30.of.le(+n: Nat, +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)}, +hle: Li.Le(n, U32.to_nat(lim))) -> {N.fits(Nms.n30(), n) == True{} : Bool}:
  N.fits.le(Nms.n30(), n, U32.to_nat(lim), hle, u32.fits30(lim, hl))

def AllOk(ws: List<&2, Nt.Wd>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(Re.Ok(n, w), AllOk(rest, n))

def page.words.eq() -> {Nt.Page.words() == Q.times2(13n, 1n) : Nat}:
  {==}

def start.pages.eq() -> {Rt.Start.pages(~Tune.layout()) == U32.to_nat(33) : Nat}:
  {==}

def start.pages.fits() -> {N.fits(Nms.n32(), Rt.Start.pages(~Tune.layout())) == True{} : Bool}:
  %Equal.sym(Nat, Rt.Start.pages(~Tune.layout()), U32.to_nat(33), start.pages.eq()) : {N.fits(Nms.n32(), _) == True{} : Bool}
  Na.to.fits(33)

def LayoutFits(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{+start, +nursery, _, slack, pages, _, _, _}:
      K.P2({U32.is_ge(U32.add(start, nursery), nursery) == True{} : Bool},
        K.P2({U32.is_ge(U32.add(slack, U32.add(start, nursery)), U32.add(start, nursery)) == True{} : Bool},
          {u32.hi16(pages) == Word.zero(Nms.n16()) : Word(Nms.n16())}))

def start.regs.ok.of(+start: U32, +nursery: U32, +spare: U32, +slack: U32, +pages: U32, +gr: U32, +inp: U32, +extra: Nat, +n: Re.Nums,
  h_old: {U32.is_ge(U32.add(start, nursery), nursery) == True{} : Bool},
  h_so: {U32.is_ge(U32.add(slack, U32.add(start, nursery)), U32.add(start, nursery)) == True{} : Bool},
  h_pg: {u32.hi16(pages) == Word.zero(Nms.n16()) : Word(Nms.n16())}) ->
  AllOk(Gc.Regs.words(Gc.Start.regs(Rt.Layout{start, nursery, spare, slack, pages, gr, inp, extra})), n):
  +x_ns = U32.to_nat(start)
  +x_old = Nat.add(x_ns, U32.to_nat(nursery))
  +x_lim = Nat.sub(x_old, U32.to_nat(spare))
  +x_so = Nat.add(U32.to_nat(slack), x_old)
  +x_pg = U32.to_nat(pages)
  +f_ns : {N.fits(Nms.n32(), x_ns) == True{} : Bool} = Na.to.fits(start)
  +f_old : {N.fits(Nms.n32(), x_old) == True{} : Bool} = u32.fits.add(start, nursery, h_old)
  +f_lim : {N.fits(Nms.n32(), x_lim) == True{} : Bool} =
    N.fits.le(Nms.n32(), x_lim, x_old, sub.le.l(x_old, U32.to_nat(spare)), f_old)
  +e_old : {U32.to_nat(U32.add(start, nursery)) == x_old : Nat} = u32.add.to(start, nursery, f_old)
  +f_so : {N.fits(Nms.n32(), x_so) == True{} : Bool} =
    (%e_old : {N.fits(Nms.n32(), Nat.add(U32.to_nat(slack), _)) == True{} : Bool};
     u32.fits.add(slack, U32.add(start, nursery), h_so))
  +f_pg16 : {N.fits(Nms.n16(), x_pg) == True{} : Bool} = u32.fits16(pages, h_pg)
  +f_end : {N.fits(Nms.n32(), Nat.mul(x_pg, Nt.Page.words())) == True{} : Bool} =
    (%Equal.sym(Nat, Nt.Page.words(), Q.times2(13n, 1n), page.words.eq()) : {N.fits(Nms.n32(), Nat.mul(x_pg, _)) == True{} : Bool};
     Nu.small(Nms.n29(), Nat.mul(x_pg, Q.times2(13n, 1n)), {==},
       (%Equal.sym(Nat, Nat.mul(x_pg, Q.times2(13n, 1n)), Q.times2(13n, x_pg), Fr.mul.times2(13n, x_pg)) : {N.fits(Nms.n29(), _) == True{} : Bool};
        Dou.fits.times2(13n, Nms.n16(), x_pg, f_pg16))))
  (adr.ok(n, x_ns, f_ns),
   (adr.ok(n, x_lim, f_lim),
    (adr.ok(n, x_old, f_old),
     (adr.ok(n, x_so, f_so),
      (adr.ok(n, x_old, f_old),
       (adr.ok(n, x_so, f_so),
        (adr.ok(n, Nat.mul(x_pg, Nt.Page.words()), f_end),
         (({==}, Unit{}), Unit{}))))))))

def start.regs.ok.layout(y: Rt.Layout, +n: Re.Nums, h: LayoutFits(y)) ->
  AllOk(Gc.Regs.words(Gc.Start.regs(y)), n):
  match y:
    case Rt.Layout{+start, +nursery, +spare, +slack, +pages, +gr, +inp, +extra}:
      (h_old, h1) = h
      (h_so, h_pg) = h1
      start.regs.ok.of(start, nursery, spare, slack, pages, gr, inp, extra, n, h_old, h_so, h_pg)

# LAW: every word in Rp.Start.regs() satisfies Re.Ok(n, w)
def start.regs.ok(+n: Re.Nums) -> AllOk(Rp.Start.regs(~Tune.layout()), n):
  %Equal.sym(List<&2, Nt.Wd>, Rp.Start.regs(~Tune.layout()), Gc.Regs.words(Gc.Start.regs(Tune.layout())), Ss.regs.main(~Tune.layout())) : AllOk(_, n)
  start.regs.ok.layout(Tune.layout(), n, ({==}, ({==}, {==})))

# Initial buffers (Sv.Spirv.first) and pc = 0 -> pc = 6
# -----------------------------------------------------

def first.read0(+code: List<&2, U32>, +i: U32, +hlt: {U32.is_lt(i, 16384) == True{} : Bool}) ->
  Ov.Reads(Sv.Spirv.first(code), 0, i, 0):
  +h30 : {U32.is_lt(i, 1073741824) == True{} : Bool} = Q.lt.trans(i, 16384, 1073741824, hlt, {==})
  +hhas : {Me.Has(Sv.Spirv.buffer(16384, Nil{}), i) == True{} : Bool} = K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, 16384), h30, hlt)
  %Equal.sym(Bool, Me.Has(Sv.Spirv.buffer(16384, Nil{}), i), True{}, hhas) :
    {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(Nms.n32()), Tr.Tree.get(Word(Nms.n32()), Tr.Tree.none{}, i), Word.zero(Nms.n32()))}}, None{}) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Word(Nms.n32())>, Tr.Tree.get(Word(Nms.n32()), Tr.Tree.none{}, i), None{}, Tp.none(Word(Nms.n32()), i)) :
    {Some{U32{Maybe.default(&2, Word(Nms.n32()), _, Word.zero(Nms.n32()))}} == Some{0} : Maybe<&2, U32>}
  {==}

# LAW: Sv.Spirv.first(code) holds all words of code in buffer 3 starting at 0
def first.code(+code: List<&2, U32>, +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: {Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim)) == True{} : Bool}) ->
  De.Code(code, Sv.Spirv.first(code), 0):
  De.first.code.go(code, 0n, List.length(&2, U32, code), Tr.Tree.none{}, Sv.Spirv.first(code), {==}, K.le.refl(List.length(&2, U32, code)),
    fits30.of.le(List.length(&2, U32, code), lim, hl, hlim))

# First-dispatch Load (control word 7 == 0 -> pc = 0, fp = 64, alt = 64 + (two >> 1), sp = 0, acc = 4294967295)
def FirstVars(left: U32, +two: U32) -> List<&2, U32>:
  [1, left, 0, 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def load.start(+m: Mm.Buffers, +left: U32, +two: U32,
  r2: Ov.Reads(m, 0, 2, left), r4: Ov.Reads(m, 3, 4, two),
  r6: Ov.Reads(m, 0, 6, 0), +r7: Ov.Reads(m, 0, 7, 0), r8: Ov.Reads(m, 0, 8, 0), r9: Ov.Reads(m, 0, 9, 0), r10: Ov.Reads(m, 0, 10, 0)) ->
  {Md.Load(m) == Some{Me.St{FirstVars(left, two), m}} : Maybe<&2, Me.St>}:
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Run(), Ma.K(1), Ma.Let(Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))))))), 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 1, {==},
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))))))), 0, 0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, left, r2,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))))), 0, 0, [1, left, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, two, r4,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))))), 0, 0, [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, r7,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))), 0, 0, [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, r6,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))), 0, 0, [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 64,
    R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(7)}, Ma.K(64), [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, 0, 64, {==}, r7, {==}),
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())), 0, 0, [1, left, 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, U32.add(64, O.Right(two, 1n)),
    R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(8)}, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1)), [1, left, 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, 0, U32.add(64, O.Right(two, 1n)), {==}, r8,
      R.bin(Sh.Bin.add{}, Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1), [1, left, 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 64, O.Right(two, 1n), U32.add(64, O.Right(two, 1n)), {==}, Hr.half(two), {==})),
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()), 0, 0, [1, left, 0, 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, r9,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{FirstVars(left, two), m}} : R.End()}, Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End(), 0, 0, [1, left, 0, 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 4294967295,
    R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(10)}, Ma.K(4294967295), [1, left, 0, 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 0, 0, 4294967295, {==}, r10, {==}),
    {==})))))))))

def SizeMost(+m: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Sigma<&2, &2, U32, q => K.P2({W.Size(m, b) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, {U32.is_le(q, most) == True{} : Bool})>

def size.most.same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +most: U32,
  e: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}, h: SizeMost(m, b, most)) -> SizeMost(m2, b, most):
  (+q, (hsz, hle)) = h
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(q, 16384)}, e, hsz), hle))

def le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: L.Le(a, b), h2: L.Le(c, d)) -> L.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le([a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (h1, (h2, Unit{})), {==})

def EntryCode(two: U32, linked: List<&2, U32>) -> List<&2, U32>:
  Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{two, linked}}}}}

def start.entry.of(+two: U32, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +m_r: Mm.Buffers, +s3: Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), m_r),
  +lr: Lo.Lows(Ov.Given(Sv.Spirv.turn(rounds)), Sv.Spirv.first(EntryCode(two, linked)), m_r),
  +emr: {m_r == Md.Ready(Sv.Spirv.first(EntryCode(two, linked)), Sv.Spirv.turn(rounds)) : Mm.Buffers},
  hcr: De.Code(EntryCode(two, linked), m_r, 0)) ->
  Sigma<&2, &2, Mm.Buffers, mr =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), mr),
      K.P2(Bf.SameBuf2(Sv.Spirv.first(EntryCode(two, linked)), mr),
        K.P2(Aw.Calm(mr, two),
          K.P2(Ov.Reads(mr, 0, 5, 0),
            K.P2({W.Size(mr, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(mr, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(mr, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, mr, 5),
                    Aw.At(Sure.Step(Md.Start(EntryCode(two, linked), rounds, grows, ins), most),
                      mr, 6, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, grows, ins, Nil{})))))))))>:
  (+h0, (+h1, (h2, (h3, (+h4, hrest))))) = hcr
  +code = EntryCode(two, linked)
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(rounds)
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +hcalm : Aw.Calm(m_r, two) =
    (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Aw.Calm(_, two);
     Sp.calm.ready(m0, t, two, g0, first.read0(code, 1, {==}),
       (%emr : Ov.Reads(_, 3, 4, two); h4)))
  +r2 : Ov.Reads(m_r, 0, 2, U32.from_nat(t)) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 2, U32.from_nat(t)); Ov.turns(m0, t, g0))
  +r5 : Ov.Reads(m_r, 0, 5, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 5, 0); Ov.after(m0, t, 5, 0, g0, {==}, {==}, first.read0(code, 5, {==})))
  +r6 : Ov.Reads(m_r, 0, 6, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 6, 0); Ov.after(m0, t, 6, 0, g0, {==}, {==}, first.read0(code, 6, {==})))
  +r7 : Ov.Reads(m_r, 0, 7, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 7, 0); Ov.after(m0, t, 7, 0, g0, {==}, {==}, first.read0(code, 7, {==})))
  +r8 : Ov.Reads(m_r, 0, 8, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 8, 0); Ov.after(m0, t, 8, 0, g0, {==}, {==}, first.read0(code, 8, {==})))
  +r9 : Ov.Reads(m_r, 0, 9, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 9, 0); Ov.after(m0, t, 9, 0, g0, {==}, {==}, first.read0(code, 9, {==})))
  +r10 : Ov.Reads(m_r, 0, 10, 0) = (%Equal.sym(Mm.Buffers, m_r, Md.Ready(m0, t), emr) : Ov.Reads(_, 0, 10, 0); Ov.after(m0, t, 10, 0, g0, {==}, {==}, first.read0(code, 10, {==})))
  +hload = load.start(m_r, U32.from_nat(t), two, r2, h4, r6, r7, r8, r9, r10)
  +hlive : Lv.Live(Md.Start(code, rounds, grows, ins), T.Kept{1, U32.from_nat(t), 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, m_r}, 1n+t, Ov.Later(rounds, grows, ins, Nil{})) =
    (%emr : Lv.Live(Md.On(Md.Load(_), 1n+t, Ov.Later(rounds, grows, ins, Nil{})), T.Kept{1, U32.from_nat(t), 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, m_r}, 1n+t, Ov.Later(rounds, grows, ins, Nil{}));
     %Equal.sym(Maybe<&2, Me.St>, Md.Load(m_r), Some{Me.St{FirstVars(U32.from_nat(t), two), m_r}}, hload) :
      Lv.Live(Md.On(_, 1n+t, Ov.Later(rounds, grows, ins, Nil{})), T.Kept{1, U32.from_nat(t), 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, m_r}, 1n+t, Ov.Later(rounds, grows, ins, Nil{}));
     (Lv.Other{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, {==}))
  +hup : Aw.Up(Md.Start(code, rounds, grows, ins), m_r, U32.from_nat(t), 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, 1n+t, Ov.Later(rounds, grows, ins, Nil{})) =
    (hlive, Na.bits.le(t))
  +hins : S.Ins(two, m_r, 0, 64, 61, 0, 6, 1341, 0, 1341, 0) =
    (1341, (0, (0, (O.Mode.const{}, (O.Mode.const{},
      ((h0, (h1, (h2, h3))), (({==}, ({==}, ({==}, {==}))), ((h0, h1), (h0, h1)))))))))
  hturn = D.none(61, two, 0, 64, U32.add(64, O.Right(two, 1n)), 0, 4294967295, 0, 6, 1341, 0, 1341, 0, m_r,
    False{}, 6, 64, U32.add(64, O.Right(two, 1n)), 0, 4294967295, 6, 1341, 0, 64, m_r, hins,
    Ch.go(two, 0, 64, U32.add(64, O.Right(two, 1n)), 0, 4294967295, 0, 6, 1341, 0, 1341, 0, m_r), ({==}, {==}))
  +hat6 = Aw.going(Md.Start(code, rounds, grows, ins), U32.from_nat(t), two, 0, 64, U32.add(64, O.Right(two, 1n)), 0, 4294967295, m_r,
    6, 64, U32.add(64, O.Right(two, 1n)), 0, 4294967295, m_r, 1n+t, Sv.Spirv.rest(Sv.Spirv.Round, rounds), grows, ins, Nil{}, most, hup, hturn)
  (m_r, (s3, (Bf.same2.low(Ov.Given(t), m0, m_r, lr), (hcalm, (r5,
    (Lo.size(Ov.Given(t), m0, m_r, 0, lr),
     (Lo.size(Ov.Given(t), m0, m_r, 1, lr),
      (Lo.size(Ov.Given(t), m0, m_r, 2, lr),
       (hrest, hat6)))))))))

# LAW: Md.Start on a linked program executes Ma.Op.go at pc = 0 in 1 step and reaches pc = 6
def start.entry(+two: U32, +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: {Nat.is_le(List.length(&2, U32, EntryCode(two, linked)), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, Mm.Buffers, m_r =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), m_r),
      K.P2(Bf.SameBuf2(Sv.Spirv.first(EntryCode(two, linked)), m_r),
        K.P2(Aw.Calm(m_r, two),
          K.P2(Ov.Reads(m_r, 0, 5, 0),
            K.P2({W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, m_r, 5),
                    Aw.At(Sure.Step(Md.Start(EntryCode(two, linked), rounds, grows, ins), most),
                      m_r, 6, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, grows, ins, Nil{})))))))))>:
  +code = EntryCode(two, linked)
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(rounds)
  +m_r = Md.Ready(m0, t)
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +lr = Ov.ready(m0, t, g0)
  +s3 = Bl.same3.low(Ov.Given(t), m0, m_r, lr)
  start.entry.of(two, linked, rounds, grows, ins, most, m_r, s3, lr, {==}, Bl.code.same3(code, m0, m_r, 0, s3, first.code(code, lim, hl, hlim)))

# Boot step primitives: grow, test, Stop(5), Reg.put, Regs.fill, Jump
# -------------------------------------------------------------------

def GrowBridge(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +q2: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws1 =>
    Sigma<&2, &2, Mm.Buffers, m_res => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
      Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
        K.P2(Lo.Lows(ws1, m, m5), K.P2({m_res == Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
          K.P2(Lo.Lows(ws2, m_res, m_fin), Sigma<&2, &2, U32, szb => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}>)))>>>>>>

def BootGrow(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +io: Sp.Streams, +most: U32) -> Data:
  +nsz0 = Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)
  +nsz1 = Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)
  +nsz2 = Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 3n),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(Bf.SameBuf2(m, m_fin),
          K.P2(Aw.Calm(m_fin, two),
            K.P2(Ov.Reads(m_fin, 0, 4, q2),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2({W.Size(m_fin, 0) == Some{nsz0} : Maybe<&2, U32>},
                  K.P2({W.Size(m_fin, 1) == Some{nsz1} : Maybe<&2, U32>},
                    K.P2({W.Size(m_fin, 2) == Some{nsz2} : Maybe<&2, U32>},
                      K.P2(GrowBridge(m, m_fin, b, q2),
                        Aw.At(Sure.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))))))))>>

# Preserve W.Size(m, c) and W.Holds on control slot j >= 6 across a GrowBridge for b != c (and b != 0)
def size.grow.other(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +c: U32, +q2: U32,
  +hne: {U32.is_eq(c, b) == False{} : Bool}, hbr: GrowBridge(m, m_fin, b, q2)) ->
  {W.Size(m_fin, c) == W.Size(m, c) : Maybe<&2, U32>}:
  (+m5, (+ws1, (+m_res, (+ws2, (+tws, (+tcs, (l1, (er, (l2, _))))))))) = hbr
  Equal.trans(Maybe<&2, U32>, W.Size(m_fin, c), W.Size(m_res, c), W.Size(m, c),
    Lo.size(ws2, m_res, m_fin, c, l2),
    Equal.trans(Maybe<&2, U32>, W.Size(m_res, c), W.Size(m5, c), W.Size(m, c),
      (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), er) : {W.Size(_, c) == W.Size(m5, c) : Maybe<&2, U32>};
       Hs.resize.size.other(m5, b, c, U32.mul(q2, 16384), tws, tcs, hne)),
      Lo.size(ws1, m, m5, c, l1)))

# the word of the machine's own state that says how many frames there are stays when a buffer of the host grows
def read.grow.other(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +q2: U32,
  +hne: {U32.is_eq(3, b) == False{} : Bool}, hbr: GrowBridge(m, m_fin, b, q2)) ->
  {Me.Read(m_fin, 3, 4) == Me.Read(m, 3, 4) : Maybe<&2, U32>}:
  (+m5, (+ws1, (+m_res, (+ws2, (+tws, (+tcs, (l1, (er, (l2, _))))))))) = hbr
  Equal.trans(Maybe<&2, U32>, Me.Read(m_fin, 3, 4), Me.Read(m_res, 3, 4), Me.Read(m, 3, 4),
    Bl.same3.read(m_res, m_fin, 4, Bl.same3.low(ws2, m_res, m_fin, l2)),
    Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 3, 4), Me.Read(m5, 3, 4), Me.Read(m, 3, 4),
      (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), er) : {Me.Read(_, 3, 4) == Me.Read(m5, 3, 4) : Maybe<&2, U32>};
       Hs.resize.read.other(m5, b, 3, 4, U32.mul(q2, 16384), tws, tcs, hne)),
      Bl.same3.read(m, m5, 4, Bl.same3.low(ws1, m, m5, l1))))

# two for each local, in words and in numbers
def two.double(+top: Nat) -> {U32.mul(2, U32.from_nat(top)) == U32.from_nat(Nat.double(top)) : U32}:
  Equal.trans(U32, U32.mul(2, U32.from_nat(top)), Gr.U(Nat.mul(2n, top)), U32.from_nat(Nat.double(top)), Wr.u32.mul.nat(2n, top, {==}),
    Equal.trans(U32, Gr.U(Nat.mul(2n, top)), Gr.U(Nat.double(top)), U32.from_nat(Nat.double(top)),
      Equal.cong(Nat, U32, z => Gr.U(z), Nat.mul(2n, top), Nat.double(top),
        Equal.trans(Nat, Nat.add(top, Nat.add(top, 0n)), Nat.add(top, top), Nat.double(top),
          Equal.cong(Nat, Nat, z => Nat.add(top, z), Nat.add(top, 0n), top, K.add.zero(top)), Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)))),
      Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top)))))

# the same word, in terms of the locals of one frame
def calm.frames(+m: Mm.Buffers, +top: Nat, +two: U32, +e: {two == U32.from_nat(Nat.double(top)) : U32}, h: Aw.Calm(m, two)) -> F.At(m, 3, 4, U32.from_nat(Nat.double(top))):
  (_, (_, (_, r4))) = h
  %e : F.At(m, 3, 4, _)
  r4

def holds.grow.other(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +q2: U32, +j: Nat, +lo: U32, +hi: U32,
  +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hj: {N.fits(Nms.n31(), j) == True{} : Bool}, +hge: Li.Le(6n, j),
  hbr: GrowBridge(m, m_fin, b, q2),
  hh: W.Holds(m, 0, St.At(j), lo, hi)) -> W.Holds(m_fin, 0, St.At(j), lo, hi):
  (+m5, (+ws1, (+m_res, (+ws2, (+tws, (+tcs, (l1, (er, (l2, _))))))))) = hbr
  +hh5 = St.holds.low(ws1, m, m5, 0, St.At(j), lo, hi, l1, St.at.far.lo(j, hj, hge), St.at.far.hi(j, hj, hge), hh)
  +r0 = K.p2.fst(Ov.Reads(m5, 0, St.At(j), lo), Ov.Reads(m5, 0, U32.add(St.At(j), 1), hi), hh5)
  +r1 = K.p2.snd(Ov.Reads(m5, 0, St.At(j), lo), Ov.Reads(m5, 0, U32.add(St.At(j), 1), hi), hh5)
  +hh_res : W.Holds(m_res, 0, St.At(j), lo, hi) =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), er) : W.Holds(_, 0, St.At(j), lo, hi);
     (Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), 0, St.At(j)), Me.Read(m5, 0, St.At(j)), Some{lo},
        Hs.resize.read.other(m5, b, 0, St.At(j), U32.mul(q2, 16384), tws, tcs, hb0), r0),
      Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), 0, U32.add(St.At(j), 1)), Me.Read(m5, 0, U32.add(St.At(j), 1)), Some{hi},
        Hs.resize.read.other(m5, b, 0, U32.add(St.At(j), 1), U32.mul(q2, 16384), tws, tcs, hb0), r1)))
  St.holds.low(ws2, m_res, m_fin, 0, St.At(j), lo, hi, l2, St.at.far.lo(j, hj, hge), St.at.far.hi(j, hj, hge), hh_res)

def counts.grow.other(+w: Bool, +m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +c: U32, +i: Nat, +pg: Nat, +q2: U32,
  +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hne: {U32.is_eq(c, b) == False{} : Bool},
  +hi: {N.fits(Nms.n31(), 1n+i) == True{} : Bool}, +hge: Li.Le(6n, i),
  +hbr: GrowBridge(m, m_fin, b, q2), hcnt: St.Counts(w, m, c, i, pg)) -> St.Counts(w, m_fin, c, i, pg):
  (+q, (hle, (hlt, (hsz, (hp, hq))))) = hcnt
  +hi0 = N.fits.le(Nms.n31(), i, 1n+i, Li.le([i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hi)
  (q, (hle, (hlt, (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, c), W.Size(m, c), Some{U32.mul(U32.from_nat(q), 16384)}, size.grow.other(m, m_fin, b, c, q2, hne, hbr), hsz),
    (holds.grow.other(m, m_fin, b, q2, i, St.Shown(w, pg), 0, hb0, hi0, hge, hbr, hp),
     holds.grow.other(m, m_fin, b, q2, 1n+i, St.Shown(w, q), 0, hb0, hi, K.le.succ(6n, i, hge), hbr, hq))))))

def bridge.append(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +q2: U32,
  +ws2: List<&2, Lo.Low>, +lw2: Lo.Lows(ws2, m1, m2), hbr1: GrowBridge(m, m1, b, q2)) -> GrowBridge(m, m2, b, q2):
  (+m5, (+ws_pre, (+m_res, (+ws_post, (+tws, (+tcs, (l_pre, (emres, (l_post, had))))))))) = hbr1
  (m5, (ws_pre, (m_res, (List.append(&2, Lo.Low, ws_post, ws2), (tws, (tcs, (l_pre, (emres, (Lo.join(ws_post, ws2, m_res, m1, m2, l_post, lw2), had)))))))))

def size.resize.pick(is_c: Bool, +m5: Mm.Buffers, +b: U32, +c: U32, +szc: U32, +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +ec: {U32.is_eq(c, b) == is_c : Bool}, hszc: {W.Size(m5, c) == Some{szc} : Maybe<&2, U32>}) ->
  {W.Size(Hs.Resize(m5, b, sz2, tws, tcs), c) == Some{Bool.pick(U32, is_c, sz2, szc)} : Maybe<&2, U32>}:
  match is_c ec:
    case True{} ect:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, ect)) : {W.Size(Hs.Resize(m5, b, sz2, tws, tcs), _) == Some{sz2} : Maybe<&2, U32>}
      Hs.resize.size.same(m5, b, sz2, tws, tcs)
    case False{} ecf:
      Equal.trans(Maybe<&2, U32>, W.Size(Hs.Resize(m5, b, sz2, tws, tcs), c), W.Size(m5, c), Some{szc},
        Hs.resize.size.other(m5, b, c, sz2, tws, tcs, ecf), hszc)

def boot.grow.fin.go(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws1: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +szb: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +io: Sp.Streams, +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +hk: L.Le(k, 3n),
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +emres: {m_res == Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
  +w4: Hr.Wrote(m_res, 4, q2, m6),
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws_r =>
    K.P2(Lo.Lows(ws_r, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, q2), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(Sure.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, io, most):
  (+m_fin, (+ws_r, (+l_r, (hcalm_f, (r4c_f, (r5_f, hat_f)))))) = hnext
  +l_post = Lo.join([Lo.Low{4, q2}], ws_r, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l_r)
  +ws_post = List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws_r)
  +bne3 : {U32.is_eq(3, b) == False{} : Bool} = Q.eq.sym(b, 3, False{}, Q.lt.ne(b, 3, hb))
  +s3_res : Bl.Same3(m5, m_res) =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : Bl.Same3(m5, _);
     Hs.resize.at.other(m5, b, 3, U32.mul(q2, 16384), tws, tcs, bne3))
  +s3_all = Bf.trans(3, m_fin, m_res, m,
    Bl.same3.low(ws_post, m_res, m_fin, l_post),
    Bf.trans(3, m_res, m5, m,
      s3_res, Bl.same3.low(ws1, m, m5, l1)))
  +s2_res : Bf.SameBuf2(m5, m_res) =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : Bf.SameBuf2(m5, _);
     Hs.same2.resize(m5, b, szb, U32.mul(q2, 16384), tws, tcs, hat))
  +s2_all = Bf.same2.trans(m, m5, m_fin, Bf.same2.low(ws1, m, m5, l1),
    Bf.same2.trans(m5, m_res, m_fin, s2_res, Bf.same2.low(ws_post, m_res, m_fin, l_post)))
  +hsz0_r : {W.Size(m_res, 0) == Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)} : Maybe<&2, U32>} =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, 0) == Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)} : Maybe<&2, U32>};
     size.resize.pick(U32.is_eq(0, b), m5, b, 0, sz0, U32.mul(q2, 16384), tws, tcs, {==}, hsz0_5))
  +hsz1_r : {W.Size(m_res, 1) == Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)} : Maybe<&2, U32>} =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, 1) == Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)} : Maybe<&2, U32>};
     size.resize.pick(U32.is_eq(1, b), m5, b, 1, sz1, U32.mul(q2, 16384), tws, tcs, {==}, hsz1_5))
  +hsz2_r : {W.Size(m_res, 2) == Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)} : Maybe<&2, U32>} =
    (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, 2) == Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)} : Maybe<&2, U32>};
     size.resize.pick(U32.is_eq(2, b), m5, b, 2, sz2, U32.mul(q2, 16384), tws, tcs, {==}, hsz2_5))
  (k, (m_fin, (hk, (s3_all, (s2_all, (hcalm_f, (r4c_f, (r5_f,
    (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 0), W.Size(m_res, 0), Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)}, Lo.size(ws_post, m_res, m_fin, 0, l_post), hsz0_r),
     (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m_res, 1), Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)}, Lo.size(ws_post, m_res, m_fin, 1, l_post), hsz1_r),
      (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m_res, 2), Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)}, Lo.size(ws_post, m_res, m_fin, 2, l_post), hsz2_r),
       ((m5, (ws1, (m_res, (ws_post, (tws, (tcs, (l1, (emres, (l_post, (szb, hat)))))))))),
        Aw.begun.at(Sure.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), hat_f)))))))))))))

def boot.grow.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws1: List<&2, Lo.Low>, +ts: List<&2, Sv.Spirv.Round>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +szb: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +io: Sp.Streams, +most: U32,
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +hk: L.Le(k, 3n),
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  ec: {Sure.Steps(k, c, most) == Md.Serve(4, m5, b, req, Sp.Rest(ts, io), most) : Md.Cfg},
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +g_res: Lo.Big(m_res), one_res: Ov.Reads(m_res, 0, 1, 0), r5_res: Ov.Reads(m_res, 0, 5, 0), r4_res: Ov.Reads(m_res, 3, 4, two),
  hkept_res: Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc),
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(szb, 16384), req, most) : U32},
  +emres: {m_res == Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
  +em6: {m6 == Sv.Spirv.with_control(m_res, 4, q2) : Mm.Buffers}) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, io, most):
  +w4 : Hr.Wrote(m_res, 4, q2, m6) = (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : Hr.Wrote(m_res, 4, q2, _); Lo.wrote(m_res, 4, q2, g_res, {==}))
  +g6 = Lo.big.move(m_res, m6, g_res, W.size(m_res, 0, 4, q2, m6, 0, w4))
  +one6 = Ov.stays(m_res, 4, q2, m6, 1, 0, w4, {==}, one_res)
  +r4c6 = W.there(m_res, 0, 4, q2, m6, w4)
  +r5_6 = Ov.stays(m_res, 4, q2, m6, 5, 0, w4, {==}, r5_res)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m_res, 3, 4), Some{two}, W.other(m_res, 0, 4, q2, m6, 3, 4, w4, {==}), r4_res)
  +hkept6 = Hs.kept.stay4(m_res, q2, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept_res)
  +egrow : {Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most) == Some{m6} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : {Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most) == Some{_} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most) == Some{Sv.Spirv.with_control(_, 4, q2)} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(U32, q2, Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(szb, 16384), req, most), eq2) : {Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most) == Some{Sv.Spirv.with_control(Hs.Resize(m5, b, U32.mul(_, 16384), tws, tcs), 4, _)} : Maybe<&2, Mm.Buffers>};
     Hs.grow.step.ok(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most, szb, tws, tcs, hb, hat))
  +ec2 : {Sure.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most), Md.Pages(m5, b, req, Sp.Rest(ts, io), most),
      Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}),
        Md.Granted(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6},
        Equal.trans(Maybe<&2, Mm.Buffers>, Md.Granted(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most), Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6}, Md.granted.host(m5, b, req, Sv.Spirv.answer(Sp.grants(io)), most, hm), egrow)))
  boot.grow.fin.go(c, m, m5, m_res, m6, ws1, k, pc, fp, alt, sp, two, acc, b, szb, q2, sz0, sz1, sz2, tws, tcs, io, most,
    hb, hk, l1, hsz0_5, hsz1_5, hsz2_5, hat, emres, w4,
    Hs.next.at4(Sure.Steps(k, c, most), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), U32.add(pc, 4), fp, alt, sp, two, acc, q2, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def boot.grow.b0(is0: Bool, +c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws1: List<&2, Lo.Low>, +ts: List<&2, Sv.Spirv.Round>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +szb: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +io: Sp.Streams, +most: U32,
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +hk: L.Le(k, 3n),
  +q2_le: {U32.is_le(szb, U32.mul(q2, 16384)) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  ec: {Sure.Steps(k, c, most) == Md.Serve(4, m5, b, req, Sp.Rest(ts, io), most) : Md.Cfg},
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +e0: {U32.is_eq(0, b) == is0 : Bool},
  +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_res: Ov.Reads(m_res, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(szb, 16384), req, most) : U32},
  +emres: {m_res == Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
  +em6: {m6 == Sv.Spirv.with_control(m_res, 4, q2) : Mm.Buffers}) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, io, most):
  match is0 e0:
    case True{} e0t:
      (+szg, (+hszg, hltg)) = g5
      (k6, (k7, (k8, (k9, k10)))) = hkept
      +eb0 : {0 == b : U32} = Q.eq.of(0, b, e0t)
      +hat0 : {Mm.Buffers.at(m5, 0) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>} =
        (%Equal.sym(U32, 0, b, eb0) : {Mm.Buffers.at(m5, _) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}; hat)
      +emres0 : {m_res == Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers} =
        (%Equal.sym(U32, 0, b, eb0) : {m_res == Hs.Resize(m5, _, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers}; emres)
      +hsz_res0 : {W.Size(m_res, 0) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>} =
        (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : {W.Size(_, 0) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>};
         Hs.resize.size.same(m5, 0, U32.mul(q2, 16384), tws, tcs))
      +esz : {szb == szg : U32} =
        K.some.inj(U32, szb, szg,
          Equal.trans(Maybe<&2, U32>, Some{szb}, W.Size(m5, 0), Some{szg},
            Equal.sym(Maybe<&2, U32>, W.Size(m5, 0), Some{szb},
              Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
                Mm.Buffers.at(m5, 0), Some{Mm.Buffer{szb, tws, tcs}}, hat0)), hszg))
      +g_res : Lo.Big(m_res) =
        (U32.mul(q2, 16384), (hsz_res0, Q.lt.le.trans(127, szb, U32.mul(q2, 16384), (%Equal.sym(U32, szb, szg, esz) : Ov.Yes(U32.is_lt(127, _)); hltg), q2_le)))
      +one_res : Ov.Reads(m_res, 0, 1, 0) =
        (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 1, 0); Hs.resize.read.same(m5, 0, 1, 0, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, one5))
      +r5_res : Ov.Reads(m_res, 0, 5, 0) =
        (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 5, 0); Hs.resize.read.same(m5, 0, 5, 0, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, r5_5))
      +hkept_res : Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc) =
        ((%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 6, U32.add(pc, 4)); Hs.resize.read.same(m5, 0, 6, U32.add(pc, 4), szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k6)),
         ((%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 7, fp); Hs.resize.read.same(m5, 0, 7, fp, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k7)),
          ((%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 8, alt); Hs.resize.read.same(m5, 0, 8, alt, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k8)),
           ((%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 9, sp); Hs.resize.read.same(m5, 0, 9, sp, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k9)),
            (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 10, acc); Hs.resize.read.same(m5, 0, 10, acc, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k10))))))
      boot.grow.fin(c, m, m5, m_res, m6, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, szb, q2, sz0, sz1, sz2, tws, tcs, io, most, hm,
        hb, hk, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g_res, one_res, r5_res, r4_res, hkept_res, hat, eq2, emres, em6)
    case False{} +e0f:
      (k6, (k7, (k8, (k9, k10)))) = hkept
      +g_res = Lo.big.move(m5, m_res, g5, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, 0) == W.Size(m5, 0) : Maybe<&2, U32>}; Hs.resize.size.other(m5, b, 0, U32.mul(q2, 16384), tws, tcs, e0f)))
      +one_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 1), Me.Read(m5, 0, 1), Some{0},
        (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 1) == Me.Read(m5, 0, 1) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 1, U32.mul(q2, 16384), tws, tcs, e0f)), one5)
      +r5_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 5), Me.Read(m5, 0, 5), Some{0},
        (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 5) == Me.Read(m5, 0, 5) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 5, U32.mul(q2, 16384), tws, tcs, e0f)), r5_5)
      +hkept_res : Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc) =
        (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 6), Me.Read(m5, 0, 6), Some{U32.add(pc, 4)}, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 6) == Me.Read(m5, 0, 6) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 6, U32.mul(q2, 16384), tws, tcs, e0f)), k6),
         (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 7), Me.Read(m5, 0, 7), Some{fp}, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 7) == Me.Read(m5, 0, 7) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 7, U32.mul(q2, 16384), tws, tcs, e0f)), k7),
          (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 8), Me.Read(m5, 0, 8), Some{alt}, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 8) == Me.Read(m5, 0, 8) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 8, U32.mul(q2, 16384), tws, tcs, e0f)), k8),
           (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 9), Me.Read(m5, 0, 9), Some{sp}, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 9) == Me.Read(m5, 0, 9) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 9, U32.mul(q2, 16384), tws, tcs, e0f)), k9),
            Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 10), Me.Read(m5, 0, 10), Some{acc}, (%Equal.sym(Mm.Buffers, m_res, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 10) == Me.Read(m5, 0, 10) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 10, U32.mul(q2, 16384), tws, tcs, e0f)), k10)))))
      boot.grow.fin(c, m, m5, m_res, m6, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, szb, q2, sz0, sz1, sz2, tws, tcs, io, most, hm,
        hb, hk, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g_res, one_res, r5_res, r4_res, hkept_res, hat, eq2, emres, em6)

def num.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _, _}:
      {==}

def code.link4(n: Re.Nums, +w0: U32, +w1: U32, +w2: U32, +w3: Cd.Word32, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words([Cd.Word32.k{w0}, Cd.Word32.k{w1}, Cd.Word32.k{w2}, w3], n, Nil{}), m, pc)) ->
  De.Code([w0, w1, w2, Re.Number(n, w3)], m, pc):
  match n hc:
    case Re.Nums{_, _, _} hc0:
      hc0

def host.const.ins(+two: U32, +b: U32, +req: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, rest}, n, m, pc, kc)) ->
  S.Ins(two, m, pc, fp, 70, 0, 4, b, 0, req, 0):
  (hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
  +a2 = U32.add(at, 2)
  +my = Cd.Ref.mode(Cd.Const(req, 0), a2)
  +ew_app : {De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}, Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}) == List.append(&2, U32, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}), De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{})) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}, Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}),
      De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{})),
      List.append(&2, U32, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}), De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{})),
      Bl.link.append([Cd.Word32.k{b}, Cd.Word32.k{0}], [Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}),
      Bl.link.words.app([Cd.Word32.k{b}, Cd.Word32.k{0}], n, De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{})))
  +hk_split = Bl.code.split(De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}), De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}), m, kc,
    (%ew_app : De.Code(_, m, kc); hk))
  +hkx = K.p2.fst(De.Code(De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}), m, kc),
    De.Code(De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}), m, U32.add(kc, U32.from_nat(List.length(&2, U32, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}))))), hk_split)
  +hky0 = K.p2.snd(De.Code(De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}), m, kc),
    De.Code(De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}), m, U32.add(kc, U32.from_nat(List.length(&2, U32, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{}))))), hk_split)
  +elen2 : {List.length(&2, U32, De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{})) == 2n : Nat} = La.link.len.nil([Cd.Word32.k{b}, Cd.Word32.k{0}], n)
  +hky : De.Code(De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}), m, U32.add(kc, 2)) =
    (%elen2 : De.Code(De.Link.words([Cd.Word32.k{req}, Cd.Word32.k{0}], n, Nil{}), m, U32.add(kc, U32.from_nat(_))); hky0)
  +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, n, m, at, 0, pc, fp, kc, Bl.u32.sub.cancel(pc, kc), hkx)
  +hy = Bl.const.arg(two, Cd.Word32.k{req}, Cd.Word32.k{0}, Nil{}, n, m, a2, 0, pc, fp, U32.add(kc, 2), Bl.u32.sub.cancel.off(pc, kc, 2), hky)
  +e1 = num.k(n, b)
  +e2 = num.k(n, 0)
  +e3 = num.k(n, req)
  +e4 = num.k(n, 4)
  %e4 : S.Ins(two, m, pc, fp, 70, 0, _, b, 0, req, 0)
  De.instr(two, m, pc, fp, Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, n, O.Mode.const{}, O.Mode.const{}, b, 0, req, 0, {==}, {==}, {==}, hc,
    (%e1 : O.Arg(O.Mode.const{}, two, at, 0, pc, fp, m, _, 0); %e2 : O.Arg(O.Mode.const{}, two, at, 0, pc, fp, m, Re.Number(n, Cd.Word32.k{b}), _); hx),
    (%e3 : O.Arg(O.Mode.const{}, two, a2, 0, pc, fp, m, _, 0); %e2 : O.Arg(O.Mode.const{}, two, a2, 0, pc, fp, m, Re.Number(n, Cd.Word32.k{req}), _); hy))

def boot.grow.split(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws1: List<&2, Lo.Low>, +ts: List<&2, Sv.Spirv.Round>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +hk: L.Le(k, 3n),
  +eold: {U32.div(szb, 16384) == old : U32},
  +q2_le: {U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), old, req, most), 16384)) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  ec: {Sure.Steps(k, c, most) == Md.Serve(4, m5, b, req, Sp.Rest(ts, io), most) : Md.Cfg},
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  hspl: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), old, req, most), sz0, sz1, sz2, io, most):
  (+tws, (+tcs, +hat_b)) = hspl
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), old, req, most)
  +m_res = Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs)
  +m6 = Sv.Spirv.with_control(m_res, 4, q2)
  +bne3 = Q.eq.sym(b, 3, False{}, Q.lt.ne(b, 3, hb))
  +r4_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 3, 4), Me.Read(m5, 3, 4), Some{two}, Hs.resize.read.other(m5, b, 3, 4, U32.mul(q2, 16384), tws, tcs, bne3), r4_5)
  boot.grow.b0(U32.is_eq(0, b), c, m, m5, m_res, m6, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, szb, q2, sz0, sz1, sz2, tws, tcs, io, most, hm,
    hb, hk, q2_le, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, {==}, g5, one5, r5_5, r4_res, hkept, hat_b,
    Equal.cong(U32, U32, o => Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), o, req, most), old, U32.div(szb, 16384), Equal.sym(U32, U32.div(szb, 16384), old, eold)), {==}, {==})

def stale.plain(+b: U32, +c: Md.Cfg, +most: U32, h: {Md.Plain(most) == True{} : Bool}) -> {Sure.Stale(Md.Gives(most), b, c) == c : Md.Cfg}:
  %Equal.sym(Bool, Md.Gives(most), False{}, Md.plain.not(most, h)) : {Sure.Stale(_, b, c) == c : Md.Cfg}
  {==}

def boot.grow.served(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +eold: {U32.div(szb, 16384) == old : U32},
  +hszb: {W.Size(m, b) == Some{szb} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  +q2_le: {U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), old, req, most), 16384)) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hsrv: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 4, b, req, io, most)) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), old, req, most), sz0, sz1, sz2, io, most):
  (+k, (+m5, (+ws1, (+ts, ((+hk, _), (ec0, (+l1, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hsrv
  +ec = {(%stale.plain(b, Md.Serve(4, m5, b, req, Sp.Rest(ts, io), most), most, hm) : {Sure.Steps(k, c, most) == _ : Md.Cfg}; ec0) : {Sure.Steps(k, c, most) == Md.Serve(4, m5, b, req, Sp.Rest(ts, io), most) : Md.Cfg}}
  +hszb5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, b), W.Size(m, b), Some{szb}, Lo.size(ws1, m, m5, b, l1), hszb)
  +hsz0_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 0), W.Size(m, 0), Some{sz0}, Lo.size(ws1, m, m5, 0, l1), hsz0)
  +hsz1_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 1), W.Size(m, 1), Some{sz1}, Lo.size(ws1, m, m5, 1, l1), hsz1)
  +hsz2_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 2), W.Size(m, 2), Some{sz2}, Lo.size(ws1, m, m5, 2, l1), hsz2)
  boot.grow.split(c, m, m5, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, old, szb, sz0, sz1, sz2, io, most, hm,
    hb, hk, eold, q2_le, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g5, one5, r5_5, r4_5, hkept, Hs.buf.split(Mm.Buffers.at(m5, b), szb, hszb5))

# LAW: execute Host.put(4, Const(b, 0), Const(req, 0)) during Boot
def boot.grow(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +eold: {U32.div(szb, 16384) == old : U32},
  +hszb: {W.Size(m, b) == Some{szb} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  +q2_le: {U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), 16384)) == True{} : Bool},
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), +nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, Sp.Streams{gs, xs, qs}, most):
  boot.grow.served(c, m, pc, fp, alt, sp, two, acc, b, req, old, szb, sz0, sz1, sz2, Sp.Streams{gs, xs, qs}, most, hm,
    hb, eold, hszb, hsz0, hsz1, hsz2, q2_le, nz,
    Hs.host.serve(c, m, pc, fp, alt, sp, two, acc, 4, b, 0, req, 0, gs, xs, qs, most, hcalm, r5, nz, hat, Md.plain.quiet(Sure.Question.of(4, b), most, hm),
      +m1 => +ws0 => l0 => host.const.ins(two, b, req, rest, n, m1, pc, kc, fp, Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}, rest}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl))))

# Stop(5, End()) -> Outcome.out_of_memory
def Stop5Instr() -> Cd.Instr:
  Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}

def BootOom.of(+bound: Nat, -c: Md.Cfg, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), Hs.Stop(c, k, Oc.Outcome.out_of_memory{}, qs, most))>

def boot.oom.weaken(+b1: Nat, +b2: Nat, +c: Md.Cfg, +qs: Md.Bytes(), +most: U32, hle: L.Le(b1, b2), h: BootOom.of(b1, c, qs, most)) -> BootOom.of(b2, c, qs, most):
  (+k, (hk, ec)) = h
  (k, (K.le.trans(k, b1, b2, hk, hle), ec))

def stop5.ins(+two: U32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Stop5Instr(), Nil{}}, n, m, pc, kc)) ->
  S.Ins(two, m, pc, fp, 70, 0, 5, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)
  +e5 = num.k(n, 5)
  +hc2 : De.Code([w0, 0, 0, 5], m, pc) = (%e5 : De.Code([w0, 0, 0, _], m, pc); code.link4(n, w0, 0, 0, Cd.Word32.k{5}, m, pc, hc))
  +hxy = Bl.any.arg(two, w0, 0, 0, 5, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %e5 : S.Ins(two, m, pc, fp, 70, 0, _, w0, 0, w0, 0)
  De.instr(two, m, pc, fp, Ma.Op.host{}, Cd.Ref.mode(Cd.Ref.any{}, at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.k{5}, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

def boot.stop5.of(+c: Md.Cfg, +most: U32,
  +qs: Md.Bytes(), h: Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hs.Stop(c, k, Oc.Outcome.out_of_memory{}, qs, most))>) -> BootOom.of(3n, c, qs, most):
  h

# LAW: Stop(5, End()) reaches Outcome.out_of_memory
def boot.stop5(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Stop5Instr(), Nil{}}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> BootOom.of(3n, c, qs, most):
  +w0 = De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)
  boot.stop5.of(c, most, qs,
    Hs.serve.oom(c, m, pc, fp, alt, sp, two, acc, w0, w0, gs, xs, qs, most,
      Hs.host.serve(c, m, pc, fp, alt, sp, two, acc, 5, w0, 0, w0, 0, gs, xs, qs, most, hcalm, r5, nz, hat, {==},
        +m1 => +ws0 => l0 => stop5.ins(two, n, m1, pc, kc, fp,
          Bl.block.same3(Con{Stop5Instr(), Nil{}}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl)))))

# Test(no{lt}, Reg.answer(), Const(k_req, 0), d)
def test.ans.ins(+two: U32, +k_req: U32, +d: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +ans: U32,
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  An.step_Ins(two, m, pc, fp, 129, 0, d, ans, 0, k_req, 0):
  (hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Lk.Reg.answer(), at)
  +my = Cd.Ref.mode(Cd.Const(k_req, 0), U32.add(at, 0))
  +hx : An.operand_Arg(two, O.Mode.reg{}, 2, 0, pc, fp, m, ans, 0) = ({==}, (r4c, r5))
  +hy = Bl.const.arg(two, Cd.Word32.k{k_req}, Cd.Word32.k{0}, Nil{}, n, m, U32.add(at, 0), 0, pc, fp, kc,
    (%Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at)) : {U32.add(pc, _) == kc : U32}; Bl.u32.sub.cancel(pc, kc)), hk)
  +ek = num.k(n, k_req)
  +e0 = num.k(n, 0)
  +ed = num.k(n, d)
  %ed : An.step_Ins(two, m, pc, fp, 129, 0, _, ans, 0, k_req, 0)
  Dec.decode_instr(two, m, pc, fp, Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{d}, Nil{}, n, O.Mode.reg{}, O.Mode.const{}, ans, 0, k_req, 0, {==}, {==}, {==}, hc, hx,
    (%ek : O.Arg(O.Mode.const{}, two, U32.add(at, 0), 0, pc, fp, m, _, 0); %e0 : O.Arg(O.Mode.const{}, two, U32.add(at, 0), 0, pc, fp, m, Re.Number(n, Cd.Word32.k{k_req}), _); hy))

def mt.next.no(b: Bool, +pc: U32, +d: U32) -> {Mt.Next(True{}, b, pc, d) == Bool.pick(U32, b, U32.add(pc, d), U32.add(pc, 4)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def boot.test.no_lt.woke(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +k_req: U32, +d: U32, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc),
  wk: Hs.Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 2n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
      Sp.At(Sure.Steps(k, c, most), m2, Bool.pick(U32, U32.is_lt(ans, k_req), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, io))))))>>>:
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (hcalm2, (+r4c2, (+r5_2, hup))))))))))) = wk
  +hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, rest}, n, m, m2, pc, kc, Bl.same3.low(ws, m, m2, lw), hbl)
  +hins = test.ans.ins(two, k_req, d, rest, n, m2, pc, kc, fp, ans, r4c2, r5_2, hbl2)
  hturn = An.tests_turn(1, True{}, U32.is_lt(ans, k_req), ans, 0, k_req, 0, m2, two, pc, fp, alt, sp, acc, 0, d, hins,
    Mt.lt(ans, 0, k_req, 0, m2, True{}, two, pc, fp, alt, sp, acc, 0, d), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
  +hat2 = Aw.going.begins(Sure.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m2,
    Mt.Next(True{}, U32.is_lt(ans, k_req), pc, d), fp, alt, sp, acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hup, hturn)
  (1n+k1, (m2, (ws, (hk1, (lw, (hcalm2, (r4c2, (r5_2,
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k1, c, most), Sure.Step(Sure.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
      Sp.At(_, m2, Bool.pick(U32, U32.is_lt(ans, k_req), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, io);
    %mt.next.no(U32.is_lt(ans, k_req), pc, d) : Sp.At(Sure.Step(Sure.Steps(k1, c, most), most), m2, _, fp, alt, sp, two, acc, io);
    hat2))))))))

# LAW: Test(no{lt}, Reg.answer(), Const(k_req, 0), d) steps to pc+4 if !(ans < k_req), else pc+d
def boot.test.no_lt(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +k_req: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 2n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Sure.Steps(k, c, most), m2, Bool.pick(U32, U32.is_lt(ans, k_req), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, gs, xs, qs))))))>>>:
  boot.test.no_lt.woke(c, n, m, pc, kc, fp, alt, sp, two, acc, ans, k_req, d, rest, Sp.Streams{gs, xs, qs}, most, hq, hbl,
    Hs.wake45(c, m, pc, fp, alt, sp, two, acc, ans, Sp.Streams{gs, xs, qs}, most, hcalm, r4c, r5, nz, hat))

# Combined Pages.ask(b, req, k_req, r): OOM if q2 < k_req, else continues at pc + 8 with q2 >= k_req
def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def StopAt(+n: Re.Nums, +m: Mm.Buffers, +pc_s: U32) -> Data:
  Sigma<&2, &2, U32, kc_s => Bl.Block(Con{Stop5Instr(), Nil{}}, n, m, pc_s, kc_s)>

def stop.same3(+n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +pc_s: U32, s3: Bl.Same3(m, m2), h: StopAt(n, m, pc_s)) -> StopAt(n, m2, pc_s):
  (+kc_s, hbl) = h
  (kc_s, Bl.block.same3(Con{Stop5Instr(), Nil{}}, n, m, m2, pc_s, kc_s, s3, hbl))

def AskOk(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32, +r: Cd.Out,
  +io: Sp.Streams, +most: U32) -> Data:
  +nsz0 = Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)
  +nsz1 = Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)
  +nsz2 = Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 5n),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(Bf.SameBuf2(m, m_fin),
          K.P2(Aw.Calm(m_fin, two),
            K.P2(Ov.Reads(m_fin, 0, 4, q2),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2({W.Size(m_fin, 0) == Some{nsz0} : Maybe<&2, U32>},
                  K.P2({W.Size(m_fin, 1) == Some{nsz1} : Maybe<&2, U32>},
                    K.P2({W.Size(m_fin, 2) == Some{nsz2} : Maybe<&2, U32>},
                      K.P2(GrowBridge(m, m_fin, b, q2),
                        K.P2(Bl.Block(Out.xs(r), n, m_fin, U32.add(pc, 8), U32.add(kc, 6)),
                          Aw.At(Sure.Steps(k, c, most), m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)))))))))))))>>

def boot.oom.chain(+c: Md.Cfg, +k1: Nat, +k2: Nat, +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 2n),
  hoom: BootOom.of(3n, Sure.Steps(k2, Sure.Steps(k1, c, most), most), qs, most)) -> BootOom.of(8n, c, qs, most):
  (+k3, (hk3, ec3)) = hoom
  +k12 = Nat.add(k1, k2)
  (Nat.add(k12, k3),
    (le.add(k12, 5n, k3, 3n, le.add(k1, 3n, k2, 2n, hk1, hk2), hk3),
     Hs.stop.after(k12, k3, c, Oc.Outcome.out_of_memory{}, qs, most,
       (%Equal.sym(Md.Cfg, Sure.Steps(k12, c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Hs.Stop(_, k3, Oc.Outcome.out_of_memory{}, qs, most); ec3))))

def boot.pages.ask.oom(+c: Md.Cfg, +n: Re.Nums, +m2: Mm.Buffers, +k1: Nat, +k2: Nat,
  +pc_s: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 2n),
  hcalm2: Aw.Calm(m2, two), r5_2: Ov.Reads(m2, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hat_t: Sp.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, pc_s, fp, alt, sp, two, acc, io),
  hstop2: StopAt(n, m2, pc_s)) -> BootOom.of(8n, c, Sp.replies(io), most):
  (+kc_s, hstop_bl) = hstop2
  boot.oom.chain(c, k1, k2, Sp.replies(io), most, hk1, hk2,
    boot.stop5(Sure.Steps(k2, Sure.Steps(k1, c, most), most), n, m2, pc_s, kc_s, fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hcalm2, r5_2, nz, hstop_bl, hat_t))

def boot.pages.ask.branch(lt: Bool, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  +ws2: List<&2, Lo.Low>, +k1: Nat, +k2: Nat,
  +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +d: U32, +sz0: U32, +sz1: U32, +sz2: U32, +r: Cd.Out,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 2n),
  +s3_1: Bl.Same3(m, m1), +s2_1: Bf.SameBuf2(m, m1), +lw2: Lo.Lows(ws2, m1, m2),
  +hcalm2: Aw.Calm(m2, two), r4c2: Ov.Reads(m2, 0, 4, q2), r5_2: Ov.Reads(m2, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  +hsz0_1: {W.Size(m1, 0) == Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)} : Maybe<&2, U32>},
  +hsz1_1: {W.Size(m1, 1) == Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)} : Maybe<&2, U32>},
  +hsz2_1: {W.Size(m1, 2) == Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)} : Maybe<&2, U32>},
  hbr1: GrowBridge(m, m1, b, q2),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), d)),
  hbl_r: Bl.Block(Out.xs(r), n, m, U32.add(pc, 8), U32.add(kc, 6)),
  hat2: Aw.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, Bool.pick(U32, lt, U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4)), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))) ->
  Bool.pick(Data, lt, BootOom.of(8n, c, Sp.replies(io), most), AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, io, most)):
  match lt hat2:
    case True{} hat_t:
      +s3_all = Bf.trans(3, m2, m1, m, Bl.same3.low(ws2, m1, m2, lw2), s3_1)
      boot.pages.ask.oom(c, n, m2, k1, k2, U32.add(U32.add(pc, 4), d), fp, alt, sp, two, acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
        hk1, hk2, hcalm2, r5_2, nz, hat_t, stop.same3(n, m, m2, U32.add(U32.add(pc, 4), d), s3_all, hstop))
    case False{} hat_f:
      +s3_all = Bf.trans(3, m2, m1, m, Bl.same3.low(ws2, m1, m2, lw2), s3_1)
      +s2_all = Bf.same2.trans(m, m1, m2, s2_1, Bf.same2.low(ws2, m1, m2, lw2))
      +hbr2 = bridge.append(m, m1, m2, b, q2, ws2, lw2, hbr1)
      +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==})
      (Nat.add(k1, k2), (m2, (le.add(k1, 3n, k2, 2n, hk1, hk2), (s3_all, (s2_all, (hcalm2, (r4c2, (r5_2,
        (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m1, 0), Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)}, Lo.size(ws2, m1, m2, 0, lw2), hsz0_1),
         (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)}, Lo.size(ws2, m1, m2, 1, lw2), hsz1_1),
          (Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)}, Lo.size(ws2, m1, m2, 2, lw2), hsz2_1),
           (hbr2, (Bl.block.same3(Out.xs(r), n, m, m2, U32.add(pc, 8), U32.add(kc, 6), s3_all, hbl_r),
             %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
               Aw.At(_, m2, U32.add(pc, 8), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io));
             %epc8 : Aw.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, _, fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io));
             hat_f)))))))))))))

def boot.pages.ask.tested(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +m1: Mm.Buffers, +k1: Nat,
  +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +k_req: U32, +d: U32, +sz0: U32, +sz1: U32, +sz2: U32, +r: Cd.Out,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +s3_1: Bl.Same3(m, m1), +s2_1: Bf.SameBuf2(m, m1), nz: Ov.Yes(U32.is_ne(fp, 0)),
  +hsz0_1: {W.Size(m1, 0) == Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)} : Maybe<&2, U32>},
  +hsz1_1: {W.Size(m1, 1) == Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)} : Maybe<&2, U32>},
  +hsz2_1: {W.Size(m1, 2) == Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)} : Maybe<&2, U32>},
  hbr1: GrowBridge(m, m1, b, q2),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), d)),
  hbl_r: Bl.Block(Out.xs(r), n, m, U32.add(pc, 8), U32.add(kc, 6)),
  htest: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(L.Le(k2, 2n), K.P2(Lo.Lows(ws2, m1, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, q2), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, Bool.pick(U32, U32.is_lt(q2, k_req), U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4)), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)))))))>>>) ->
  Bool.pick(Data, U32.is_lt(q2, k_req), BootOom.of(8n, c, Sp.replies(io), most), AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, io, most)):
  (+k2, (+m2, (+ws2, (hk2, (+lw2, (hcalm2, (r4c2, (r5_2, hat2)))))))) = htest
  boot.pages.ask.branch(U32.is_lt(q2, k_req), c, n, m, m1, m2, ws2, k1, k2, pc, kc, fp, alt, sp, two, acc, b, q2, d, sz0, sz1, sz2, r, io, most,
    hk1, hk2, s3_1, s2_1, lw2, hcalm2, r4c2, r5_2, nz, hsz0_1, hsz1_1, hsz2_1, hbr1, hstop, hbl_r, hat2)

def boot.pages.ask.grown(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +k_req: U32, +sz0: U32, +sz1: U32, +sz2: U32, r: Cd.Out, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +nz: Ov.Yes(U32.is_ne(fp, 0)),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), 1), 2n))),
  hbl_test0: Bl.Block(Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, r)), n, m, U32.add(pc, 4), U32.add(kc, 4)),
  hbl_r: Bl.Block(Out.xs(r), n, m, U32.add(pc, 8), U32.add(kc, 6)),
  hgrow: BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, io, most)) ->
  Bool.pick(Data, U32.is_lt(q2, k_req), BootOom.of(8n, c, Sp.replies(io), most), AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, io, most)):
  match r hstop hbl_test0 hbl_r:
    case Cd.Out{+cnt, +t, +xs_r} hstop0 hbl_t0 hbl_r0:
      (+k1, (+m1, (hk1, (+s3_1, (s2_1, (hcalm1, (r4c1, (r5_1, (hsz0_1, (hsz1_1, (hsz2_1, (hbr1, hat1)))))))))))) = hgrow
      +d = U32.shln(U32.sub(U32.inc(cnt), 1), 2n)
      +rest1 = Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, Cd.Out{cnt, t, xs_r}))
      +hbl_test1 = Bl.block.same3(rest1, n, m, m1, U32.add(pc, 4), U32.add(kc, 4), s3_1, hbl_t0)
      boot.pages.ask.tested(c, n, m, m1, k1, pc, kc, fp, alt, sp, two, acc, b, q2, k_req, d, sz0, sz1, sz2, Cd.Out{cnt, t, xs_r}, io, most,
        hk1, s3_1, s2_1, nz, hsz0_1, hsz1_1, hsz2_1, hbr1, hstop0, hbl_r0,
        boot.test.no_lt(Sure.Steps(k1, c, most), n, m1, U32.add(pc, 4), U32.add(kc, 4), fp, alt, sp, two, acc, q2, k_req, d, xs_r,
          Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), most, hq, hcalm1, r4c1, r5_1, nz, hbl_test1, hat1))

def dup.block.pair(-R: Type, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  p: K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)),
  k: Bl.Block(xs, n, m, pc, kc) -> Bl.Block(xs, n, m, pc, kc) -> R) -> R:
  (h1, h2) = p
  k(h1)(h2)

def dup.block.mk(-A: Data, -B: Data, -C: Data, +a: A, +b: B, p: K.P2(C, C)) -> K.P2(K.P2(A, K.P2(B, C)), K.P2(A, K.P2(B, C))):
  (t1, t2) = p
  ((a, (b, t1)), (a, (b, t2)))

def dup.block(xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc)) -> K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)):
  match xs h:
    case Nil{} Unit{}:
      (Unit{}, Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, rest} Tuple{+c1, Tuple{+c2, tail}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
      dup.block.mk(
        De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e, d, Nil{}), n, Nil{}), m, pc),
        De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, kc),
        Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my))),
        c1, c2, dup.block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my)), tail))

def with.dup.block(-R: Type, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc),
  k: Bl.Block(xs, n, m, pc, kc) -> Bl.Block(xs, n, m, pc, kc) -> R) -> R:
  dup.block.pair(R, xs, n, m, pc, kc, dup.block(xs, n, m, pc, kc, h), k)

def pages.ask.peel1(+b: U32, +req: U32, +k_req: U32, +cnt: U32, +t: Nat, +xs_r: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl0_a: Bl.Block(Out.xs(Lk.Pages.ask(b, req, k_req, Cd.Out{cnt, t, xs_r})), n, m, pc, kc)) ->
  Bl.Block(Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, Cd.Out{cnt, t, xs_r})), n, m, U32.add(pc, 4), U32.add(kc, 4)):
  (_, (_, hbl_t)) = hbl0_a
  hbl_t

def pages.ask.peel2(+k_req: U32, +cnt: U32, +t: Nat, +xs_r: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc1: U32, +kc1: U32,
  hbl_t: Bl.Block(Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, Cd.Out{cnt, t, xs_r})), n, m, pc1, kc1)) ->
  Bl.Block(xs_r, n, m, U32.add(pc1, 4), U32.add(kc1, 2)):
  (_, (_, hbl_r)) = hbl_t
  hbl_r

# LAW: Pages.ask(b, req, k_req, r) either OOMs (when grown < k_req) or reaches r at pc+8 (when grown >= k_req)
def boot.pages.ask(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +k_req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32, r: Cd.Out,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  +hm: {Md.Plain(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +eold: {U32.div(szb, 16384) == old : U32},
  +hszb: {W.Size(m, b) == Some{szb} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  +q2_le: {U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), 16384)) == True{} : Bool},
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), +nz: Ov.Yes(U32.is_ne(fp, 0)),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), 1), 2n))),
  hbl: Bl.Block(Out.xs(Lk.Pages.ask(b, req, k_req, r)), n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Bool.pick(Data, U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), k_req),
    BootOom.of(8n, c, qs, most),
    AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, r, Sp.Streams{gs, xs, qs}, most)):
  match r hstop hbl:
    case Cd.Out{+cnt, +t, +xs_r} hstop0 hbl0:
      +r0 : Cd.Out = Cd.Out{cnt, t, xs_r}
      +rest1 = Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, r0))
      +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==})
      +ekc6 : {U32.add(U32.add(kc, 4), 2) == U32.add(kc, 6) : U32} =
        Gr.eq([], [kc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{2}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{6}}, {==})
      with.dup.block(Bool.pick(Data, U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), k_req),
          BootOom.of(8n, c, qs, most),
          AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, r0, Sp.Streams{gs, xs, qs}, most)),
        Out.xs(Lk.Pages.ask(b, req, k_req, r0)), n, m, pc, kc, hbl0, hbl0_a => hbl0_b =>
          with.dup.block(Bool.pick(Data, U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), k_req),
              BootOom.of(8n, c, qs, most),
              AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, r0, Sp.Streams{gs, xs, qs}, most)),
            rest1, n, m, U32.add(pc, 4), U32.add(kc, 4), pages.ask.peel1(b, req, k_req, cnt, t, xs_r, n, m, pc, kc, hbl0_a), hbl_t_a => hbl_t_b =>
              hbl_r : Bl.Block(xs_r, n, m, U32.add(pc, 8), U32.add(kc, 6)) =
                (%epc8 : Bl.Block(xs_r, n, m, _, U32.add(kc, 6));
                 %ekc6 : Bl.Block(xs_r, n, m, U32.add(U32.add(pc, 4), 4), _);
                 pages.ask.peel2(k_req, cnt, t, xs_r, n, m, U32.add(pc, 4), U32.add(kc, 4), hbl_t_a))
              boot.pages.ask.grown(c, n, m, pc, kc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), k_req, sz0, sz1, sz2, r0, Sp.Streams{gs, xs, qs}, most, hq,
                nz, hstop0, hbl_t_b, hbl_r,
                boot.grow(c, n, m, pc, kc, fp, alt, sp, two, acc, b, req, old, szb, sz0, sz1, sz2, rest1, gs, xs, qs, most, hm,
                  hb, eold, hszb, hsz0, hsz1, hsz2, q2_le, hcalm, r5, nz, hbl0_b, hat))))

# Reg.put(i, Const(lo, hi)) and Reg.put(i, Reg.answer())
def reg.const.ins(+two: U32, +i: U32, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{i}}, rest}, n, m, pc, kc)) ->
  S.Ins(two, m, pc, fp, 58, 0, i, Re.Number(n, lo), Re.Hi.of(n, lo, hi), De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0), U32.sub(kc, pc)):
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.const{lo, hi}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 2))
  +w0 = De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0)
  +ei = num.k(n, i)
  +hc2 : De.Code([w0, at, 0, i], m, pc) = (%ei : De.Code([w0, at, 0, _], m, pc); code.link4(n, w0, at, 0, Cd.Word32.k{i}, m, pc, hc))
  +hx = Bl.const.arg(two, lo, Re.Hi.word(n, lo, hi), Nil{}, n, m, at, 0, pc, fp, kc, Bl.u32.sub.cancel(pc, kc), hk)
  +hy = Bl.any.arg(two, w0, at, 0, i, m, 0, pc, fp, hc2)
  %ei : S.Ins(two, m, pc, fp, 58, 0, _, Re.Number(n, lo), Re.Hi.of(n, lo, hi), w0, at)
  De.instr(two, m, pc, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{i}, Nil{}, n, O.Mode.const{}, O.Mode.const{}, Re.Number(n, lo), Re.Hi.of(n, lo, hi), w0, at, {==}, {==}, {==}, hc, hx, hy)

def reg.ans.ins(+two: U32, +i: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +ans: U32,
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{i}}, rest}, n, m, pc, kc)) ->
  An.step_Ins(two, m, pc, fp, 58, 0, i, ans, 0, De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0), 2):
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Lk.Reg.answer(), at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  +w0 = De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0)
  +ei = num.k(n, i)
  +hc2 : De.Code([w0, 2, 0, i], m, pc) = (%ei : De.Code([w0, 2, 0, _], m, pc); code.link4(n, w0, 2, 0, Cd.Word32.k{i}, m, pc, hc))
  +hx : An.operand_Arg(two, O.Mode.reg{}, 2, 0, pc, fp, m, ans, 0) = ({==}, (r4c, r5))
  +hy = Bl.any.arg(two, w0, 2, 0, i, m, 0, pc, fp, hc2)
  %ei : An.step_Ins(two, m, pc, fp, 58, 0, _, ans, 0, w0, 2)
  Dec.decode_instr(two, m, pc, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{i}, Nil{}, n, O.Mode.reg{}, O.Mode.const{}, ans, 0, w0, 2, {==}, {==}, {==}, hc, hx, hy)

def can.ctl.slot(+m: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +g: Lo.Big(m),
  +hlt: {U32.is_lt(U32.add(St.At(k), 1), 127) == True{} : Bool},
  +hlt0: {U32.is_lt(St.At(k), 127) == True{} : Bool}) -> W.Can.two(m, 0, St.At(k), lo, hi):
  W.puts.can(m, 0, St.At(k), lo, hi, Lo.big.in(m, St.At(k), g, hlt0), Lo.big.in(m, U32.add(St.At(k), 1), g, hlt))

def ctl.slot.lt0(+i: Nat, +hi_hi: Li.Le(i, Nms.n19())) -> {U32.is_lt(St.At(i), 127) == True{} : Bool}:
  +h39 : {U32.is_lt(St.At(i), 39) == True{} : Bool} =
    (%Equal.sym(U32, St.At(i), Gr.U(Nat.double(i)), St.at.u(i)) : {U32.is_lt(_, 39) == True{} : Bool};
     Nu.lt.yes(Nat.double(i), Nms.n39(), Nu.small(Nms.n31(), Nat.double(i), {==}, N.fits.le(Nms.n31(), Nat.double(i), Nms.n38(),
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(_, Nms.n38());
        Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}, Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{Nms.n38()}, (hi_hi, (hi_hi, Unit{})), {==})), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, Nms.n39());
        Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}, Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n39()}, (hi_hi, (hi_hi, Unit{})), {==}))))
  Q.lt.trans(St.At(i), 39, 127, h39, {==})

def ctl.slot.lt1(+i: Nat, +hi_hi: Li.Le(i, Nms.n19())) -> {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool}:
  +h40 : {U32.is_lt(U32.add(St.At(i), 1), 40) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(St.At(i), 1), Gr.U(1n+Nat.double(i)), St.at.next.u(i)) : {U32.is_lt(_, 40) == True{} : Bool};
     Nu.lt.yes(1n+Nat.double(i), Nms.n40(), Nu.small(Nms.n31(), 1n+Nat.double(i), {==}, N.fits.le(Nms.n31(), 1n+Nat.double(i), Nms.n39(),
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, Nms.n39());
        Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}, Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n39()}, (hi_hi, (hi_hi, Unit{})), {==})), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(2n+_, Nms.n40());
        Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}, Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.k{Nms.n40()}, (hi_hi, (hi_hi, Unit{})), {==}))))
  Q.lt.trans(U32.add(St.At(i), 1), 40, 127, h40, {==})

# a register of the start may be written
def slot.puts(+two: U32, +i: Nat, +lo: Li.Le(8n, i), +hi: Li.Le(i, Nms.n19())) -> My.Yes(Am.Puts(two, St.At(i))):
  Ms.answer.low(two, i,
    Ms.pages.low(i, Li.le([i], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{8n}, Li.E.v{0n}, (lo, Unit{}), {==}),
      Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}, (hi, Unit{}), {==})),
    Li.le([i], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n19()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}, (hi, Unit{}), {==}))

# a register that the program may write: it is not a word that the machine itself keeps, and it is in the first page
def Slot.good(+two: U32, +i: Nat) -> Data:
  K.P2({N.fits(Nms.n31(), i) == True{} : Bool}, K.P2(My.Yes(Am.Puts(two, St.At(i))),
    K.P2({U32.is_lt(St.At(i), 127) == True{} : Bool}, {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool})))

# a turn of the start reads what most turns read
def arg.start(o: O.Mode, +two: U32, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, x: O.Arg(o, two, a, e, pc, fp, m, l, h)) -> Be.operand_Arg(o, two, a, e, pc, fp, m, l, h):
  match o:
    case O.Mode.local{}:
      x
    case O.Mode.const{}:
      x
    case O.Mode.cell{_}:
      x
    case O.Mode.reg{}:
      x

def ins.start(+two: U32, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, h: S.Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Be.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (f, (g, (x, y)))))))) = h
  (c, (a, (b, (p, (q, (f, (g, (arg.start(p, two, a, e, pc, fp, m, xl, xh, x), arg.start(q, two, b, e, pc, fp, m, yl, yh, y)))))))))

# a word that most turns may write, a turn of the start may write
def start.word(+two: U32, +i: U32, h: My.Yes(My.Writes(two, i))) -> My.Yes(Mst.Writes(two, i)):
  Ls.under(Bool.not(Ls.Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53], i)), Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i)), Ls.Under(two, i), +g => Mw.no.more(U32.is_eq(1, i), Ls.Among([34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53], i), Ls.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i), g,
    +f => Mw.shorter([46, 47, 48, 49, 2, 6, 7, 8, 9, 10], [52, 53], i, Mst.not.next(U32.is_eq(34, i), Ls.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53], i), f))), h)

def start.puts(+two: U32, +i: U32, +h: My.Yes(My.Puts(two, i))) -> My.Yes(Mst.Puts(two, i)):
  K.and.i(Mst.Writes(two, i), Mst.Writes(two, U32.add(i, 1)), start.word(two, i, K.and.l(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)), start.word(two, U32.add(i, 1), K.and.r(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)))

# the same for a turn that reads no answer: it may be the word that says how many lanes wait (the register 18)
def Slot.free(+two: U32, +i: Nat) -> Data:
  K.P2({N.fits(Nms.n31(), i) == True{} : Bool}, K.P2(My.Yes(Mst.Puts(two, St.At(i))),
    K.P2({U32.is_lt(St.At(i), 127) == True{} : Bool}, {U32.is_lt(U32.add(St.At(i), 1), 127) == True{} : Bool})))

def slot.free.low(+two: U32, +i: Nat, +hi_lo: Li.Le(8n, i), +hi_hi: Li.Le(1n+i, 17n)) -> Slot.free(two, i):
  +hi = Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}], Li.E.v{0n}, Li.E.k{Nms.n19()}, (hi_hi, Unit{}), {==})
  (N.fits.le(Nms.n31(), i, Nms.n19(), hi, {==}), (start.puts(two, St.At(i), Ms.puts.low(two, i, Ms.loads.first(i, hi_lo, hi_hi), Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}, (hi_hi, Unit{}), {==}))),
    (ctl.slot.lt0(i, hi), ctl.slot.lt1(i, hi))))

def slot.good.low(+two: U32, +i: Nat, +hi_lo: Li.Le(8n, i), +hi_hi: Li.Le(i, Nms.n19())) -> Slot.good(two, i):
  (N.fits.le(Nms.n31(), i, Nms.n19(), hi_hi, {==}), (slot.puts(two, i, hi_lo, hi_hi), (ctl.slot.lt0(i, hi_hi), ctl.slot.lt1(i, hi_hi))))

def boot.reg.const.can(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +ws: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ans: U32, +i: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hi_lo: Li.Le(6n, i), +good: Slot.free(two, i),
  +hk1: L.Le(k1, 1n), +lw: Lo.Lows(ws, m, m2), hcalm2: Aw.Calm(m2, two), r4c2: Ov.Reads(m2, 0, 4, ans), r5_2: Ov.Reads(m2, 0, 5, 0),
  hup: Aw.Up(Sure.Steps(k1, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hcan: W.Can.two(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi)),
  go: @+k: Nat -> @+m2a: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws0: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws0, m, m2a) -> W.Put(m2a, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (+hfi, (+gp, _)) = good
  (+m3, +hp) = hcan
  +hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, Bl.same3.low(ws, m, m2, lw), hbl)
  +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0)
  +y2 = U32.sub(kc, pc)
  +hins = ins.start(two, m2, pc, fp, 58, 0, U32.from_nat(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), y1, y2, reg.const.ins(two, U32.from_nat(i), lo, hi, rest, n, m2, pc, kc, fp, hbl2))
  hturn = Be.does_none(58, two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), y1, y2, m2,
    False{}, U32.add(pc, 4), fp, alt, sp, acc, U32.from_nat(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), fp, m3,
    hins, Be.changes_set(two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), y1, y2, m2, m3, hp, gp), ({==}, {==}))
  +hat3 = Aw.going.start(Sure.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m2, U32.add(pc, 4), fp, alt, sp, acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, hturn)
  +s3_all = Bf.trans(3, m3, m2, m,
    Bl.same3.put(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3, hp, {==}), Bl.same3.low(ws, m, m2, lw))
  +hne2 = K.lt.ne(2n, i, K.le.lt(2n, i, Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hi_lo, Unit{}), {==})))
  +r4c3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 4), Me.Read(m2, 0, 4), Some{ans},
    W.puts.other(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3, 0, 4, hp,
      St.apart.at.ll(0, i, 2n, hfi, {==}, hne2), St.apart.at.hl(0, i, 2n, hfi, {==})), r4c2)
  +r5_3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 5), Me.Read(m2, 0, 5), Some{0},
    W.puts.other(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3, 0, 5, hp,
      St.apart.at.lh(0, i, 2n, hfi, {==}), St.apart.at.hh(0, i, 2n, hfi, {==}, hne2)), r5_2)
  go(1n+k1)(m2)(m3)(ws)(hk1)(lw)(hp)(s3_all)(St.calm.put.ctl(m2, i, Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3, two, hp, hfi, hi_lo, hcalm2))(r4c3)(r5_3)(
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k1, c, most), Sure.Step(Sure.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
      Sp.At(_, m3, U32.add(pc, 4), fp, alt, sp, two, acc, io);
    hat3)

def calm.big(+m: Mm.Buffers, +two: U32, h: Aw.Calm(m, two)) -> Lo.Big(m):
  (g, _) = h
  g

def boot.reg.const.woke(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32,
  +hi_lo: Li.Le(6n, i), +good: Slot.free(two, i),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  wk: Hs.Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (_, (_, (+gl0, +gl1))) = good
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (+hcalm2, (r4c2, (r5_2, hup))))))))))) = wk
  +g2 = calm.big(m2, two, hcalm2)
  boot.reg.const.can(R, c, n, m, m2, ws, k1, pc, kc, fp, alt, sp, two, acc, left, b, ans, i, lo, hi, rest, ts, io, most,
    hi_lo, good, hk1, lw, hcalm2, r4c2, r5_2, hup, hbl,
    can.ctl.slot(m2, i, Re.Number(n, lo), Re.Hi.of(n, lo, hi), g2, gl1, gl0), go)

def boot.reg.const.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32,
  +hi_lo: Li.Le(6n, i), +good: Slot.free(two, i),
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), Re.Number(n, lo), Re.Hi.of(n, lo, hi), m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  boot.reg.const.woke(R, c, n, m, pc, kc, fp, alt, sp, two, acc, ans, i, lo, hi, rest, io, most, hi_lo, good, hbl,
    Hs.wake45(c, m, pc, fp, alt, sp, two, acc, ans, io, most, hcalm, r4c, r5, nz, hat), go)

def boot.reg.ans.can(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +ws: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ans: U32, +i: Nat, +rest: List<&2, Cd.Instr>,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hi_lo: Li.Le(6n, i), +good: Slot.good(two, i),
  +hk1: L.Le(k1, 1n), +lw: Lo.Lows(ws, m, m2), hcalm2: Aw.Calm(m2, two), +r4c2: Ov.Reads(m2, 0, 4, ans), +r5_2: Ov.Reads(m2, 0, 5, 0),
  hup: Aw.Up(Sure.Steps(k1, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hcan: W.Can.two(m2, 0, St.At(i), ans, 0),
  go: @+k: Nat -> @+m2a: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws0: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws0, m, m2a) -> W.Put(m2a, 0, St.At(i), ans, 0, m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (+hfi, (+gp, _)) = good
  (+m3, +hp) = hcan
  +hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, Bl.same3.low(ws, m, m2, lw), hbl)
  +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0)
  +hins = reg.ans.ins(two, U32.from_nat(i), rest, n, m2, pc, kc, fp, ans, r4c2, r5_2, hbl2)
  hturn = An.does_none(58, two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), ans, 0, y1, 2, m2,
    False{}, U32.add(pc, 4), fp, alt, sp, acc, U32.from_nat(i), ans, 0, fp, m3,
    hins, An.changes_set(two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), ans, 0, y1, 2, m2, m3, hp, gp), ({==}, {==}))
  +hat3 = Aw.going.begins(Sure.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m2, U32.add(pc, 4), fp, alt, sp, acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hup, hturn)
  +s3_all = Bf.trans(3, m3, m2, m,
    Bl.same3.put(m2, 0, St.At(i), ans, 0, m3, hp, {==}), Bl.same3.low(ws, m, m2, lw))
  +hne2 = K.lt.ne(2n, i, K.le.lt(2n, i, Li.le([i], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hi_lo, Unit{}), {==})))
  +r4c3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 4), Me.Read(m2, 0, 4), Some{ans},
    W.puts.other(m2, 0, St.At(i), ans, 0, m3, 0, 4, hp,
      St.apart.at.ll(0, i, 2n, hfi, {==}, hne2), St.apart.at.hl(0, i, 2n, hfi, {==})), r4c2)
  +r5_3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 5), Me.Read(m2, 0, 5), Some{0},
    W.puts.other(m2, 0, St.At(i), ans, 0, m3, 0, 5, hp,
      St.apart.at.lh(0, i, 2n, hfi, {==}), St.apart.at.hh(0, i, 2n, hfi, {==}, hne2)), r5_2)
  go(1n+k1)(m2)(m3)(ws)(hk1)(lw)(hp)(s3_all)(St.calm.put.ctl(m2, i, ans, 0, m3, two, hp, hfi, hi_lo, hcalm2))(r4c3)(r5_3)(
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k1, c, most), Sure.Step(Sure.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
      Sp.At(_, m3, U32.add(pc, 4), fp, alt, sp, two, acc, io);
    hat3)

def boot.reg.ans.woke(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hi_lo: Li.Le(6n, i), +good: Slot.good(two, i),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  wk: Hs.Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), ans, 0, m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (_, (_, (+gl0, +gl1))) = good
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (+hcalm2, (r4c2, (r5_2, hup))))))))))) = wk
  +g2 = calm.big(m2, two, hcalm2)
  boot.reg.ans.can(R, c, n, m, m2, ws, k1, pc, kc, fp, alt, sp, two, acc, left, b, ans, i, rest, ts, io, most, hq,
    hi_lo, good, hk1, lw, hcalm2, r4c2, r5_2, hup, hbl,
    can.ctl.slot(m2, i, ans, 0, g2, gl1, gl0), go)

def boot.reg.ans.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hi_lo: Li.Le(6n, i), +good: Slot.good(two, i),
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), ans, 0, m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  boot.reg.ans.woke(R, c, n, m, pc, kc, fp, alt, sp, two, acc, ans, i, rest, io, most, hq, hi_lo, good, hbl,
    Hs.wake45(c, m, pc, fp, alt, sp, two, acc, ans, io, most, hcalm, r4c, r5, nz, hat), go)

# Regs.fill loop: tail-recursive accumulator establishing St.Words(ws, n, m_end, 0, 8n)
# -------------------------------------------------------------------------------------

def wd.ok.is(+w: Nt.Wd, +n: Re.Nums, +wl: Cd.Word32, +wh: Cd.Word32,
  +er: {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}, hok: Re.Ok(n, w)) ->
  Re.Is(n, w, Re.Number(n, wl), Re.Hi.of(n, wl, wh)):
  Hd.whole.is(n, w, Re.Number(n, wl), Re.Hi.of(n, wl, wh), (hok,
    ((%Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : {Re.Number(n, wl) == Re.Lo(n, _) : U32}; {==}),
     (%Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : {Re.Hi.of(n, wl, wh) == Re.Hi(n, _) : U32}; {==}))))

def reg.wd.put.of(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +i: Nat, +w: Nt.Wd, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32,
  +hi_lo: Li.Le(8n, i), +hi_hi: Li.Le(1n+i, Nms.n16()),
  hok: Re.Ok(n, w),
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  hwc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>,
  hw4: Sigma<&2, &2, U32, ans => Ov.Reads(m, 0, 4, ans)>,
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+lo: U32 -> @+hi: U32 ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), lo, hi, m3) -> Re.Is(n, w, lo, hi) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 5, 0) ->
    Bl.Block(rest, n, m3, U32.add(pc, 4), U32.add(kc, 2)) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (+wl, (+wh, +er)) = hwc
  (+ans, r4c) = hw4
  +hbl_c : Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{wl, wh}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc) =
    (%er : Bl.Block(Con{Cd.Instr{Ma.Op.set{}, _, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc); hbl)
  +hbl_rest = K.p2.snd(De.Code(De.Link.words(Re.Pool(n, Cd.Ref.const{wl, wh}, Re.Pool(n, Cd.Ref.any{}, Nil{})), n, Nil{}), m, kc),
    Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, 2)),
    K.p2.snd(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.const{wl, wh}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 2)), Ma.Op.number(Ma.Op.set{}), 0, Cd.Word32.k{U32.from_nat(i)}, Nil{}), n, Nil{}), m, pc),
      K.P2(De.Code(De.Link.words(Re.Pool(n, Cd.Ref.const{wl, wh}, Re.Pool(n, Cd.Ref.any{}, Nil{})), n, Nil{}), m, kc),
        Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, 2))), hbl_c))
  +hi6 = Li.le([i], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hi_lo, Unit{}), {==})
  +hi17 = Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}, (hi_hi, Unit{}), {==})
  +hre = wd.ok.is(w, n, wl, wh, er, hok)
  boot.reg.const.cps(R, c, n, m, pc, kc, fp, alt, sp, two, acc, ans, i, wl, wh, rest, io, most,
    hi6, slot.free.low(two, i, hi_lo, hi17), hcalm, r4c, r5, nz, hbl_c, hat,
    +k => +m2 => +m3 => +ws => hk => lw => hp => +s3 => hcalm3 => _ => r5_3 => hat3 =>
      go(k)(m2)(m3)(ws)(Re.Number(n, wl))(Re.Hi.of(n, wl, wh))(hk)(lw)(hp)(hre)(s3)(hcalm3)(r5_3)(Bl.block.same3(rest, n, m, m3, U32.add(pc, 4), U32.add(kc, 2), s3, hbl_rest))(hat3))

def reg.wd.put.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +i: Nat, +w: Nt.Wd, +rest: List<&2, Cd.Instr>, +io: Sp.Streams, +most: U32,
  +hi_lo: Li.Le(8n, i), +hi_hi: Li.Le(1n+i, Nms.n16()),
  hok: Re.Ok(n, w),
  +hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+lo: U32 -> @+hi: U32 ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), lo, hi, m3) -> Re.Is(n, w, lo, hi) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 5, 0) ->
    Bl.Block(rest, n, m3, U32.add(pc, 4), U32.add(kc, 2)) ->
    Sp.At(Sure.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, io) -> R) -> R:
  (g0, _) = hcalm
  reg.wd.put.of(R, c, n, m, pc, kc, fp, alt, sp, two, acc, i, w, rest, io, most, hi_lo, hi_hi, hok, hcalm, r5, nz, hbl, hat,
    Bl.wd.ref.is_const(w), Aw.word(m, 4, g0, {==}), go)

def snoc.len(xs: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nv.Wds.length(Nt.Wds.snoc(xs, w)) == 1n+Nv.Wds.length(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(Nt.Wds.snoc(rest, w)), 1n+Nv.Wds.length(rest), snoc.len(rest, w))

def app.snoc(xs: List<&2, Nt.Wd>, +w: Nt.Wd, +ys: List<&2, Nt.Wd>) ->
  {List.append(&2, Nt.Wd, Nt.Wds.snoc(xs, w), ys) == List.append(&2, Nt.Wd, xs, Con{w, ys}) : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, zs => Con{v, zs},
        List.append(&2, Nt.Wd, Nt.Wds.snoc(rest, w), ys), List.append(&2, Nt.Wd, rest, Con{w, ys}), app.snoc(rest, w, ys))

def two.u32(+k: Nat) -> {U32.shln(U32.from_nat(k), 1n) == Gr.U(Nat.double(k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.shln(_, 1n) == Gr.U(Nat.double(k)) : U32}
  Nu.left(1n, k)

def two.succ(+k: Nat) -> {U32.shln(U32.from_nat(1n+k), 1n) == U32.add(2, U32.shln(U32.from_nat(k), 1n)) : U32}:
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 1n), Gr.U(Nat.double(1n+k)), two.u32(1n+k)) : {_ == U32.add(2, U32.shln(U32.from_nat(k), 1n)) : U32}
  %Equal.sym(U32, U32.shln(U32.from_nat(k), 1n), Gr.U(Nat.double(k)), two.u32(k)) : {Gr.U(2n+Nat.double(k)) == U32.add(2, _) : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.k{2}, Gr.G.n{Li.E.v{0n}}}, {==})

def out.xs.reg.put(+i: U32, +x: Cd.Ref, r: Cd.Out) ->
  {Out.xs(Cd.Reg.put(i, x, r)) == Con{Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}}, Out.xs(r)} : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.count.reg.put(+i: U32, +x: Cd.Ref, r: Cd.Out) ->
  {Cd.Out.count(Cd.Reg.put(i, x, r)) == U32.inc(Cd.Out.count(r)) : U32}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def u32.inc.add1(+x: U32) -> {U32.inc(x) == U32.add(x, 1) : U32}:
  +nx = U32.to_nat(x)
  Equal.trans(U32, U32.inc(x), U32.from_nat(1n+nx), U32.add(x, 1),
    (%U321.back(x) : {U32.inc(_) == U32.from_nat(1n+nx) : U32}; u32.inc.from(nx)),
    (%Equal.sym(U32, U32.from_nat(1n+nx), Gr.U(1n+nx), N.u32.from(1n+nx)) : {_ == U32.add(x, 1) : U32};
     %Equal.sym(U32, x, Gr.U(nx), Nu.of(x)) : {Gr.U(1n+nx) == U32.add(_, 1) : U32};
     Gr.eq([nx], [], Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, {==})))

def regs.fill.count(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out) ->
  {Cd.Out.count(Lk.Regs.fill(ws, i, r)) == U32.add(U32.from_nat(Nv.Wds.length(ws)), Cd.Out.count(r)) : U32}:
  match ws:
    case Nil{}:
      Equal.sym(U32, U32.add(0, Cd.Out.count(r)), Cd.Out.count(r), Gr.eq([], [Cd.Out.count(r)], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==}))
    case Con{w, +rest}:
      Equal.trans(U32, Cd.Out.count(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))),
        U32.inc(Cd.Out.count(Lk.Regs.fill(rest, U32.inc(i), r))),
        U32.add(U32.from_nat(1n+Nv.Wds.length(rest)), Cd.Out.count(r)),
        out.count.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r)),
        Equal.trans(U32, U32.inc(Cd.Out.count(Lk.Regs.fill(rest, U32.inc(i), r))),
          U32.inc(U32.add(U32.from_nat(Nv.Wds.length(rest)), Cd.Out.count(r))),
          U32.add(U32.from_nat(1n+Nv.Wds.length(rest)), Cd.Out.count(r)),
          Equal.cong(U32, U32, x => U32.inc(x), Cd.Out.count(Lk.Regs.fill(rest, U32.inc(i), r)),
            U32.add(U32.from_nat(Nv.Wds.length(rest)), Cd.Out.count(r)), regs.fill.count(rest, U32.inc(i), r)),
          Equal.trans(U32, U32.inc(U32.add(U32.from_nat(Nv.Wds.length(rest)), Cd.Out.count(r))),
            U32.add(U32.add(U32.from_nat(Nv.Wds.length(rest)), Cd.Out.count(r)), 1),
            U32.add(U32.from_nat(1n+Nv.Wds.length(rest)), Cd.Out.count(r)),
            u32.inc.add1(U32.add(U32.from_nat(Nv.Wds.length(rest)), Cd.Out.count(r))),
            (%Equal.sym(U32, U32.from_nat(Nv.Wds.length(rest)), Gr.U(Nv.Wds.length(rest)), N.u32.from(Nv.Wds.length(rest))) :
              {U32.add(U32.add(_, Cd.Out.count(r)), 1) == U32.add(U32.from_nat(1n+Nv.Wds.length(rest)), Cd.Out.count(r)) : U32};
             %Equal.sym(U32, U32.from_nat(1n+Nv.Wds.length(rest)), Gr.U(1n+Nv.Wds.length(rest)), N.u32.from(1n+Nv.Wds.length(rest))) :
              {U32.add(U32.add(Gr.U(Nv.Wds.length(rest)), Cd.Out.count(r)), 1) == U32.add(_, Cd.Out.count(r)) : U32};
             Gr.eq([Nv.Wds.length(rest)], [Cd.Out.count(r)],
               Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.v{0n}}, Gr.G.k{1}},
               Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.v{0n}}, {==})))))

def regs.fill.len(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out) ->
  {List.length(&2, Cd.Instr, Out.xs(Lk.Regs.fill(ws, i, r))) == Nat.add(Nv.Wds.length(ws), List.length(&2, Cd.Instr, Out.xs(r))) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{w, +rest}:
      Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r)))),
        1n+List.length(&2, Cd.Instr, Out.xs(Lk.Regs.fill(rest, U32.inc(i), r))),
        1n+Nat.add(Nv.Wds.length(rest), List.length(&2, Cd.Instr, Out.xs(r))),
        Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs),
          Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))),
          Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{i}}, Out.xs(Lk.Regs.fill(rest, U32.inc(i), r))},
          out.xs.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))),
        Equal.cong(Nat, Nat, k => 1n+k,
          List.length(&2, Cd.Instr, Out.xs(Lk.Regs.fill(rest, U32.inc(i), r))),
          Nat.add(Nv.Wds.length(rest), List.length(&2, Cd.Instr, Out.xs(r))),
          regs.fill.len(rest, U32.inc(i), r)))

def regs.fill.drop(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out, +k: Nat) ->
  {List.drop(&2, Cd.Instr, Out.xs(Lk.Regs.fill(ws, i, r)), Nat.add(Nv.Wds.length(ws), k)) == List.drop(&2, Cd.Instr, Out.xs(r), k) : List<&2, Cd.Instr>}:
  match ws:
    case Nil{}:
      {==}
    case Con{w, +rest}:
      Equal.trans(List<&2, Cd.Instr>,
        List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))), 1n+Nat.add(Nv.Wds.length(rest), k)),
        List.drop(&2, Cd.Instr, Out.xs(Lk.Regs.fill(rest, U32.inc(i), r)), Nat.add(Nv.Wds.length(rest), k)),
        List.drop(&2, Cd.Instr, Out.xs(r), k),
        Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 1n+Nat.add(Nv.Wds.length(rest), k)),
          Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))),
          Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{i}}, Out.xs(Lk.Regs.fill(rest, U32.inc(i), r))},
          out.xs.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))),
        regs.fill.drop(rest, U32.inc(i), r, k))

def regs.fill.cps(-R: Type, todo: List<&2, Nt.Wd>, +done: List<&2, Nt.Wd>, +r: Cd.Out, +top: Nat, +pg1: Nat, +pg2: Nat,
  +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hi_end: Li.Le(Nat.add(Nat.add(Nv.Wds.length(done), 8n), Nv.Wds.length(todo)), Nms.n16()),
  hok: AllOk(todo, n),
  hdone: St.Words(done, n, m, 0, 8n),
  hcalm: Aw.Calm(m, two), hroom: Fr.Room(m, top), hcnt1: St.Counts(True{}, m, 1, Nms.n16(), pg1), hcnt2: St.Counts(True{}, m, 2, Nms.n18(), pg2),
  r5: Ov.Reads(m, 0, 5, 0), +nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Out.xs(Lk.Regs.fill(todo, U32.from_nat(Nat.add(Nv.Wds.length(done), 8n)), r)), n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  go: @+k: Nat -> @+m_end: Mm.Buffers -> L.Le(k, Nat.double(Nv.Wds.length(todo))) ->
    Bl.Same3(m, m_end) -> Bf.SameBuf2(m, m_end) ->
    {W.Size(m_end, 1) == W.Size(m, 1) : Maybe<&2, U32>} ->
    {W.Size(m_end, 2) == W.Size(m, 2) : Maybe<&2, U32>} ->
    Aw.Calm(m_end, two) -> Fr.Room(m_end, top) ->
    St.Words(List.append(&2, Nt.Wd, done, todo), n, m_end, 0, 8n) ->
    St.Counts(True{}, m_end, 1, Nms.n16(), pg1) -> St.Counts(True{}, m_end, 2, Nms.n18(), pg2) -> Ov.Reads(m_end, 0, 5, 0) ->
    Bl.Block(Out.xs(r), n, m_end, U32.add(pc, U32.shln(U32.from_nat(Nv.Wds.length(todo)), 2n)), U32.add(kc, U32.shln(U32.from_nat(Nv.Wds.length(todo)), 1n))) ->
    Sp.At(Sure.Steps(k, c, most), m_end, U32.add(pc, U32.shln(U32.from_nat(Nv.Wds.length(todo)), 2n)), fp, alt, sp, two, acc, io) -> R) -> R:
  match todo hi_end hok hbl go:
    case Nil{} _ _ hbl0 g0:
      +ep = Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc))
      +ek = Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc))
      g0(0n)(m)({==})({==})(({==}, {==}))({==})({==})(hcalm)(hroom)(
        %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, done, Nil{}), done, K.app.nil(Nt.Wd, done)) : St.Words(_, n, m, 0, 8n); hdone
      )(hcnt1)(hcnt2)(r5)(
        %ep : Bl.Block(Out.xs(r), n, m, _, U32.add(kc, 0)); %ek : Bl.Block(Out.xs(r), n, m, pc, _); hbl0
      )(
        %ep : Sp.At(c, m, _, fp, alt, sp, two, acc, io); hat
      )
    case Con{+w, +rest} +hi_e Tuple{hw_ok, hok_r} hbl0 g0:
      +i = Nat.add(Nv.Wds.length(done), 8n)
      +hi_lo = Li.le([Nv.Wds.length(done)], [], Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==})
      +hi16 = Li.le([i, Nv.Wds.length(rest)],
        [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n16()}}],
        Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}, (hi_e, Unit{}), {==})
      +hi18 = Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n18()}, (hi16, Unit{}), {==})
      +hfi : {N.fits(Nms.n31(), i) == True{} : Bool} = N.fits.le(Nms.n31(), i, Nms.n16(), Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hi16, Unit{}), {==}), {==})
      +hbl0_un = {(%out.xs.reg.put(U32.from_nat(i), Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(U32.from_nat(i)), r)) : Bl.Block(_, n, m, pc, kc); hbl0) :
        Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Out.xs(Lk.Regs.fill(rest, U32.inc(U32.from_nat(i)), r))}, n, m, pc, kc)}
      reg.wd.put.cps(R, c, n, m, pc, kc, fp, alt, sp, two, acc, i, w, Out.xs(Lk.Regs.fill(rest, U32.inc(U32.from_nat(i)), r)),
        io, most, hi_lo, hi16, hw_ok, hcalm, r5, nz, hbl0_un, hat,
        +k1 => +m2 => +m3 => +lws => +lo => +hi => hk1 => +lw => +hp => hre => +s3_1 => hcalm3 => r5_3 => hbl_r0 => hat3 =>
          +s2_1 = Bf.same2.trans(m, m2, m3, Bf.same2.low(lws, m, m2, lw), Bf.same2.put(m2, 0, St.At(i), lo, hi, m3, hp, {==}))
          +esz1_1 = Equal.trans(Maybe<&2, U32>, W.Size(m3, 1), W.Size(m2, 1), W.Size(m, 1),
            W.puts.size(m2, 0, St.At(i), lo, hi, m3, 1, hp), Lo.size(lws, m, m2, 1, lw))
          +esz2_1 = Equal.trans(Maybe<&2, U32>, W.Size(m3, 2), W.Size(m2, 2), W.Size(m, 2),
            W.puts.size(m2, 0, St.At(i), lo, hi, m3, 2, hp), Lo.size(lws, m, m2, 2, lw))
          +hroom3 = Fr.room.put(m2, 0, {==}, St.At(i), lo, hi, m3, top, hp, Fr.room.low(lws, m, m2, top, lw, hroom))
          +hcnt1_3 = Wr.counts.put.below(True{}, m2, i, lo, hi, m3, 1, Nms.n16(), pg1, hp, hfi, {==}, hi16, St.counts.low(True{}, lws, m, m2, 1, Nms.n16(), pg1, lw, {==}, {==}, hcnt1))
          +hcnt2_3 = Wr.counts.put.below(True{}, m2, i, lo, hi, m3, 2, Nms.n18(), pg2, hp, hfi, {==}, hi18, St.counts.low(True{}, lws, m, m2, 2, Nms.n18(), pg2, lw, {==}, {==}, hcnt2))
          +hdone2 = St.words.low.ctl(done, lws, n, m, m2, 8n, lw, {==}, hfi, hdone)
          +hdone3 : St.Words(Nt.Wds.snoc(done, w), n, m3, 0, 8n) =
            St.words.put.snoc(done, m2, 0, lo, hi, m3, n, w, 8n, hp, hfi, hre, hdone2)
          +elen_snoc : {Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n) == 1n+i : Nat} =
            Equal.cong(Nat, Nat, x => Nat.add(x, 8n), Nv.Wds.length(Nt.Wds.snoc(done, w)), 1n+Nv.Wds.length(done), snoc.len(done, w))
          +einc_u32 : {U32.inc(U32.from_nat(i)) == U32.from_nat(Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n)) : U32} =
            Equal.trans(U32, U32.inc(U32.from_nat(i)), U32.from_nat(1n+i), U32.from_nat(Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n)),
              u32.inc.from(i), Equal.cong(Nat, U32, x => U32.from_nat(x), 1n+i, Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n), Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n), 1n+i, elen_snoc)))
          +hrest_e : Li.Le(Nat.add(Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n), Nv.Wds.length(rest)), Nms.n16()) =
            (%Equal.sym(Nat, Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n), 1n+i, elen_snoc) : Li.Le(Nat.add(_, Nv.Wds.length(rest)), Nms.n16());
             %K.add.succ(i, Nv.Wds.length(rest)) : Li.Le(_, Nms.n16()); hi_e)
          +hbl_r1 : Bl.Block(Out.xs(Lk.Regs.fill(rest, U32.from_nat(Nat.add(Nv.Wds.length(Nt.Wds.snoc(done, w)), 8n)), r)), n, m3, U32.add(pc, 4), U32.add(kc, 2)) =
            (%einc_u32 : Bl.Block(Out.xs(Lk.Regs.fill(rest, _, r)), n, m3, U32.add(pc, 4), U32.add(kc, 2)); hbl_r0)
          regs.fill.cps(R, rest, Nt.Wds.snoc(done, w), r, top, pg1, pg2, Sure.Steps(k1, c, most), n, m3, U32.add(pc, 4), U32.add(kc, 2), fp, alt, sp, two, acc,
            io, most, hrest_e, hok_r, hdone3, hcalm3, hroom3, hcnt1_3, hcnt2_3, r5_3, nz, hbl_r1, hat3,
            +k2 => +m_end => hk2 => +s3_2 => s2_2 => esz1_2 => esz2_2 => hcalm_e => hroom_e => hwords_e => hcnt1_e => hcnt2_e => r5_e => hbl_e => hat_e =>
              +efour : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nv.Wds.length(rest)), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 2n)) : U32} =
                (%Equal.sym(U32, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 2n), U32.add(4, U32.shln(U32.from_nat(Nv.Wds.length(rest)), 2n)), La.four.succ(Nv.Wds.length(rest))) :
                  {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nv.Wds.length(rest)), 2n)) == U32.add(pc, _) : U32};
                 Gr.eq([], [pc, U32.shln(U32.from_nat(Nv.Wds.length(rest)), 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
              +etwo : {U32.add(U32.add(kc, 2), U32.shln(U32.from_nat(Nv.Wds.length(rest)), 1n)) == U32.add(kc, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 1n)) : U32} =
                (%Equal.sym(U32, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 1n), U32.add(2, U32.shln(U32.from_nat(Nv.Wds.length(rest)), 1n)), two.succ(Nv.Wds.length(rest))) :
                  {U32.add(U32.add(kc, 2), U32.shln(U32.from_nat(Nv.Wds.length(rest)), 1n)) == U32.add(kc, _) : U32};
                 Gr.eq([], [kc, U32.shln(U32.from_nat(Nv.Wds.length(rest)), 1n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{2}, Gr.G.v{1n}}}, {==}))
              g0(Nat.add(k1, k2))(m_end)(
                le.add(k1, 2n, k2, Nat.double(Nv.Wds.length(rest)), hk1, hk2)
              )(
                Bf.trans(3, m_end, m3, m, s3_2, s3_1)
              )(
                Bf.same2.trans(m, m3, m_end, s2_1, s2_2)
              )(
                Equal.trans(Maybe<&2, U32>, W.Size(m_end, 1), W.Size(m3, 1), W.Size(m, 1), esz1_2, esz1_1)
              )(
                Equal.trans(Maybe<&2, U32>, W.Size(m_end, 2), W.Size(m3, 2), W.Size(m, 2), esz2_2, esz2_1)
              )(hcalm_e)(hroom_e)(
                %app.snoc(done, w, rest) : St.Words(_, n, m_end, 0, 8n); hwords_e
              )(hcnt1_e)(hcnt2_e)(r5_e)(
                %efour : Bl.Block(Out.xs(r), n, m_end, _, U32.add(kc, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 1n)));
                %etwo : Bl.Block(Out.xs(r), n, m_end, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nv.Wds.length(rest)), 2n)), _); hbl_e
              )(
                %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                  Sp.At(_, m_end, U32.add(pc, U32.shln(U32.from_nat(1n+Nv.Wds.length(rest)), 2n)), fp, alt, sp, two, acc, io);
                %efour : Sp.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m_end, _, fp, alt, sp, two, acc, io);
                hat_e)))

# Jump to Fn.turn() and establish Sp.Inv for Boot.state
# -----------------------------------------------------

def Boot.state.of(regs: List<&2, Nt.Wd>, max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Nt.State{Nil{}, regs, Rt.Start.pages(~Tune.layout()), max, oks}

def BootDone.at(+bound: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, -gs_fin: List<&2, Maybe<&2, Nat>>) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(Bf.SameBuf2(m, m_fin),
          K.P2(SizeMost(m_fin, 1, most),
            K.P2(SizeMost(m_fin, 2, most),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2(Sp.Inv(n, top, two, Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, m_fin),
                  Aw.At(Sure.Steps(k, c, most), m_fin, U32.add(at_turn, 1),
                    U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs_fin, xs, qs))))))))>>

def boot.done.weaken(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +gs_fin: List<&2, Maybe<&2, Nat>>,
  hle: L.Le(b1, b2), h: BootDone.at(b1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin)) ->
  BootDone.at(b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin):
  (+k, (+m_fin, (hk, rest))) = h
  (k, (m_fin, (K.le.trans(k, b1, b2, hk, hle), rest)))

def fn.number.eq(n: Re.Nums, +f: Nt.Fn, +at_f: U32, hpl: Re.Place.at(n, f, at_f)) ->
  {Re.Number(n, Cd.Word32.fn{f}) == at_f : U32}:
  match n hpl:
    case Re.Nums{+ps, _, +ms} +hpl0:
      %Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{at_f}, hpl0) : {Lk.Found(_) == at_f : U32}
      {==}

# where the turn begins, in a program that has a host
def Turned(+n: Re.Nums, +at_turn: U32) -> Data:
  K.P2(Re.Place.at(n, Lk.Fn.turn(), at_turn), {Re.Nums.has_host(n) == True{} : Bool})


def jump.turn.ins(+two: U32, +at_turn: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}, rest}, n, m, pc, kc)) ->
  S.Ins(two, m, pc, fp, 62, 0, at_turn, De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0), 0, De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0), 0):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)
  +w3 = Re.Number(n, Cd.Word32.fn{Lk.Fn.turn()})
  +et = fn.number.eq(n, Lk.Fn.turn(), at_turn, hpl)
  +hc2 : De.Code([w0, 0, 0, w3], m, pc) = code.link4(n, w0, 0, 0, Cd.Word32.fn{Lk.Fn.turn()}, m, pc, hc)
  +hxy = Bl.any.arg(two, w0, 0, 0, w3, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %et : S.Ins(two, m, pc, fp, 62, 0, _, w0, 0, w0, 0)
  De.instr(two, m, pc, fp, Ma.Op.jump{}, Cd.Ref.mode(Cd.Ref.any{}, at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.fn{Lk.Fn.turn()}, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

def boot.jump.turn.woke(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +io: Sp.Streams, +most: U32,
  +hpl0: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hroom: Fr.Room(m, top), hregs: St.Words(regs, n, m, 0, 8n),
  hcnt1: St.Counts(True{}, m, 1, Nms.n16(), Rt.Start.pages(~Tune.layout())), hcnt2: St.Counts(True{}, m, 2, Nms.n18(), 1n),
  hsm1: SizeMost(m, 1, most), hsm2: SizeMost(m, 2, most),
  hbl: Bl.Block(Out.xs(Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))), n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, io, most)) ->
  BootDone.at(2n, regs, n, top, two, at_turn, max, oks, c, m, Sp.inputs(io), Sp.replies(io), most, Sp.grants(io)):
  (+hpl, +hw) = hpl0
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (hcalm2, (r5_2, hup)))))))))) = wk
  +fp0 : U32 = 64
  +alt0 : U32 = U32.from_nat(Fr.Alt(0n, top, False{}))
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s2 = Bf.same2.low(ws, m, m2, lw)
  +hsm1_2 = size.most.same(m, m2, 1, most, Lo.size(ws, m, m2, 1, lw), hsm1)
  +hsm2_2 = size.most.same(m, m2, 2, most, Lo.size(ws, m, m2, 2, lw), hsm2)
  hbl2 = Bl.block.same3(Out.xs(Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))), n, m, m2, pc, kc, s3, hbl)
  +x1 = De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)
  +hins = jump.turn.ins(two, at_turn, [Stop5Instr()], n, m2, pc, kc, fp0, hpl, hbl2)
  hturn = D.none(62, two, pc, fp0, alt0, 0, 4294967295, 0, at_turn, x1, 0, x1, 0, m2,
    False{}, U32.add(at_turn, 1), alt0, fp0, 0, 4294967295, 0, x1, 0, alt0, m2,
    hins, Ch.jump(two, pc, fp0, alt0, 0, 4294967295, 0, at_turn, x1, 0, x1, 0, m2), ({==}, {==}))
  +hat2 = Aw.going(Sure.Steps(k1, c, most), left, two, pc, fp0, alt0, 0, 4294967295, m2,
    U32.add(at_turn, 1), alt0, fp0, 0, 4294967295, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, hturn)
  +hroom2 = Fr.room.low(ws, m, m2, top, lw, hroom)
  +hf_regs : {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(regs), 8n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nv.Wds.length(regs), 8n, hlen) : {N.fits(Nms.n31(), Nat.add(_, 8n)) == True{} : Bool}; {==})
  +hregs2 = St.words.low.ctl(regs, ws, n, m, m2, 8n, lw, {==}, hf_regs, hregs)
  +hcnt1_2 = St.counts.low(True{}, ws, m, m2, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), lw, {==}, {==}, hcnt1)
  +hcnt2_2 = St.counts.low(True{}, ws, m, m2, 2, Nms.n18(), 1n, lw, {==}, {==}, hcnt2)
  +his2 : St.Is(n, Boot.state.of(regs, max, oks), m2) =
    (hregs2, (Unit{}, ((%Equal.sym(Bool, Re.Nums.has_host(n), True{}, hw) : St.Counts(_, m2, 1, Nms.n16(), Rt.Start.pages(~Tune.layout())); hcnt1_2), (Unit{},
      (%Equal.sym(Bool, Re.Nums.has_host(n), True{}, hw) : St.Counts(_, m2, 2, Nms.n18(), 1n); hcnt2_2)))))
  +hinv2 : Sp.Inv(n, top, two, Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, m2) =
    (hcalm2, (hroom2, (his2, (Unit{}, Unit{}))))
  (1n+k1, (m2, (hk1, (s3, (s2, (hsm1_2, (hsm2_2, (r5_2, (hinv2,
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k1, c, most), Sure.Step(Sure.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
      Sp.At(_, m2, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, io);
    hat2)))))))))

# LAW: Jump(Fn.turn()) from Boot.out swaps fp/alt and establishes Sp.Inv for Boot.state.of(regs, ...)
def boot.jump.turn(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hcalm: Aw.Calm(m, two), hroom: Fr.Room(m, top),
  hregs: St.Words(regs, n, m, 0, 8n),
  hcnt1: St.Counts(True{}, m, 1, Nms.n16(), Rt.Start.pages(~Tune.layout())),
  hcnt2: St.Counts(True{}, m, 2, Nms.n18(), 1n),
  hsm1: SizeMost(m, 1, most), hsm2: SizeMost(m, 2, most),
  r5: Ov.Reads(m, 0, 5, 0),
  hbl: Bl.Block(Out.xs(Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))), n, m, pc, kc),
  hat: Aw.At(c, m, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs, xs, qs)) ->
  BootDone.at(2n, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs):
  boot.jump.turn.woke(regs, c, n, m, pc, kc, top, two, at_turn, max, oks, Sp.Streams{gs, xs, qs}, most, hpl, hlen, hroom, hregs, hcnt1, hcnt2, hsm1, hsm2, hbl,
    Hs.wake5(c, m, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs, xs, qs, most, hcalm, r5, {==}, hat))

# Extracting StopAt from a Boot.out block
# ---------------------------------------

def block.step.cps(-R: Type, i: Cd.Instr, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl: Bl.Block(Con{i, rest}, n, m, pc, kc),
  go: @+kc2: U32 -> Bl.Block(rest, n, m, U32.add(pc, 4), kc2) -> R) -> R:
  match i hbl go:
    case Cd.Instr{_, +x, +y, _, _} Tuple{_, Tuple{_, hr}} g0:
      g0(U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))))))(hr)

def block.drop.cps(-R: Type, k: Nat, xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl: Bl.Block(xs, n, m, pc, kc),
  go: @+kc2: U32 -> Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2) -> R) -> R:
  match k xs hbl go:
    case 0n Nil{} h0 g0:
      g0(kc)(%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Bl.Block(Nil{}, n, m, _, kc); h0)
    case 0n Con{+i, +rest} h0 g0:
      g0(kc)(%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Bl.Block(Con{i, rest}, n, m, _, kc); h0)
    case 1n+_ Nil{} _ g0:
      g0(kc)(Unit{})
    case 1n++p Con{+i, +rest} h0 g0:
      block.step.cps(R, i, rest, n, m, pc, kc, h0, +kc1 => h1 =>
        block.drop.cps(R, p, rest, n, m, U32.add(pc, 4), kc1, h1, +kc2 => h2 =>
          +efour : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(p), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+p), 2n)) : U32} =
            (%Equal.sym(U32, U32.shln(U32.from_nat(1n+p), 2n), U32.add(4, U32.shln(U32.from_nat(p), 2n)), La.four.succ(p)) :
              {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(p), 2n)) == U32.add(pc, _) : U32};
             Gr.eq([], [pc, U32.shln(U32.from_nat(p), 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
          g0(kc2)(%efour : Bl.Block(List.drop(&2, Cd.Instr, rest, p), n, m, _, kc2); h2)))

def block.drop(+k: Nat, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl: Bl.Block(xs, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>:
  block.drop.cps(Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>,
    k, xs, n, m, pc, kc, hbl, +kc2 => h2 => (kc2, h2))

# Named sub-blocks of Boot.out.of(regs, ...)
def Boot.o1.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  Lk.Regs.fill(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))

def Boot.r2.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))

def Boot.r1.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))))

def Boot.o2.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  Lk.Pages.ask(1, pages, pages, Boot.r1.of(regs))

def boot.o2.eq(+regs: List<&2, Nt.Wd>) ->
  {Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages(~Tune.layout())), U32.from_nat(Rt.Start.pages(~Tune.layout())),
     Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages(~Tune.layout())), 0), Cd.Reg.put(17, Lk.Reg.answer(),
       Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
         Lk.Regs.fill(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))
   == Boot.o2.of(regs) : Cd.Out}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +o1 = Lk.Regs.fill(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))
  +e1 : {o1 == Boot.o1.of(regs) : Cd.Out} = {==}
  +r2_raw = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o1))
  +e_r2 : {r2_raw == Boot.r2.of(regs) : Cd.Out} =
    Equal.cong(Cd.Out, Cd.Out, x => Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), x)), o1, Boot.o1.of(regs), e1)
  +r1_raw = Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), Lk.Pages.ask(2, 1, 1, r2_raw)))
  +e_r1 : {r1_raw == Boot.r1.of(regs) : Cd.Out} =
    Equal.cong(Cd.Out, Cd.Out, x => Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), Lk.Pages.ask(2, 1, 1, x))), r2_raw, Boot.r2.of(regs), e_r2)
  Equal.cong(Cd.Out, Cd.Out, x => Lk.Pages.ask(1, pages, pages, x), r1_raw, Boot.r1.of(regs), e_r1)

def boot.out.of.eq(+regs: List<&2, Nt.Wd>, +n: U32) ->
  {Lk.Boot.out.of(regs, n) == Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Boot.o2.of(regs)), Boot.o2.of(regs)) : Cd.Out}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +o1 = Lk.Regs.fill(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))
  +o2 = Lk.Pages.ask(1, pages, pages, Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(),
    Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o1))))))
  Equal.cong(Cd.Out, Cd.Out, x => Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, x), x), o2, Boot.o2.of(regs), boot.o2.eq(regs))

def out.xs.pages.ask(+b: U32, +req: U32, +k_req: U32, r: Cd.Out) ->
  {Out.xs(Lk.Pages.ask(b, req, k_req, r)) ==
   Con{Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}},
     Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), 1), 2n)}},
       Out.xs(r)}} : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.count.pages.ask(+b: U32, +req: U32, +k_req: U32, r: Cd.Out) ->
  {Cd.Out.count(Lk.Pages.ask(b, req, k_req, r)) == U32.inc(U32.inc(Cd.Out.count(r))) : U32}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def boot.o1.count(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.o1.of(regs)) == 10 : U32}:
  Equal.trans(U32, Cd.Out.count(Boot.o1.of(regs)), U32.add(U32.from_nat(Nv.Wds.length(regs)), 2), 10,
    regs.fill.count(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))),
    (%Equal.sym(Nat, Nv.Wds.length(regs), 8n, hlen) : {U32.add(U32.from_nat(_), 2) == 10 : U32}; {==}))

def boot.r2.count(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.r2.of(regs)) == 12 : U32}:
  +e1 = out.count.reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))
  +e2 = out.count.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))
  +e3 = boot.o1.count(regs, hlen)
  Equal.trans(U32, Cd.Out.count(Boot.r2.of(regs)), U32.inc(Cd.Out.count(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))), 12, e1,
    Equal.trans(U32, U32.inc(Cd.Out.count(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))), U32.inc(U32.inc(Cd.Out.count(Boot.o1.of(regs)))), 12,
      Equal.cong(U32, U32, x => U32.inc(x), Cd.Out.count(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))), U32.inc(Cd.Out.count(Boot.o1.of(regs))), e2),
      Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), Cd.Out.count(Boot.o1.of(regs)), 10, e3)))

def boot.r1.count(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.r1.of(regs)) == 16 : U32}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  +e1 = out.count.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2))
  +e2 = out.count.reg.put(17, Lk.Reg.answer(), ask2)
  +e3 = out.count.pages.ask(2, 1, 1, Boot.r2.of(regs))
  +e4 = boot.r2.count(regs, hlen)
  Equal.trans(U32, Cd.Out.count(Boot.r1.of(regs)), U32.inc(Cd.Out.count(Cd.Reg.put(17, Lk.Reg.answer(), ask2))), 16, e1,
    Equal.trans(U32, U32.inc(Cd.Out.count(Cd.Reg.put(17, Lk.Reg.answer(), ask2))), U32.inc(U32.inc(Cd.Out.count(ask2))), 16,
      Equal.cong(U32, U32, x => U32.inc(x), Cd.Out.count(Cd.Reg.put(17, Lk.Reg.answer(), ask2)), U32.inc(Cd.Out.count(ask2)), e2),
      Equal.trans(U32, U32.inc(U32.inc(Cd.Out.count(ask2))), U32.inc(U32.inc(U32.inc(U32.inc(Cd.Out.count(Boot.r2.of(regs)))))), 16,
        Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), Cd.Out.count(ask2), U32.inc(U32.inc(Cd.Out.count(Boot.r2.of(regs)))), e3),
        Equal.cong(U32, U32, x => U32.inc(U32.inc(U32.inc(U32.inc(x)))), Cd.Out.count(Boot.r2.of(regs)), 12, e4))))

def boot.o2.count(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.o2.of(regs)) == 18 : U32}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  Equal.trans(U32, Cd.Out.count(Boot.o2.of(regs)), U32.inc(U32.inc(Cd.Out.count(Boot.r1.of(regs)))), 18,
    out.count.pages.ask(1, pages, pages, Boot.r1.of(regs)),
    Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), Cd.Out.count(Boot.r1.of(regs)), 16, boot.r1.count(regs, hlen)))

def boot.o1.drop9(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)), 9n) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  %hlen : {List.drop(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)), Nat.add(_, 1n)) == [Stop5Instr()] : List<&2, Cd.Instr>}
  regs.fill.drop(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())), 1n)

def boot.r2.drop11(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Boot.r2.of(regs)), 11n) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  +e1 = out.xs.reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))
  +e2 = out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))
  Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Boot.r2.of(regs)), 11n),
    List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))), 10n), [Stop5Instr()],
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 11n), Out.xs(Boot.r2.of(regs)),
      Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}}, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))}, e1),
    Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))), 10n),
      List.drop(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)), 9n), [Stop5Instr()],
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 10n),
        Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))),
        Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))}, e2),
      boot.o1.drop9(regs, hlen)))

def boot.r1.drop15(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Boot.r1.of(regs)), 15n) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  +e1 = out.xs.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2))
  +e2 = out.xs.reg.put(17, Lk.Reg.answer(), ask2)
  +e3 = out.xs.pages.ask(2, 1, 1, Boot.r2.of(regs))
  Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Boot.r1.of(regs)), 15n),
    List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2)), 14n), [Stop5Instr()],
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 15n), Out.xs(Boot.r1.of(regs)),
      Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2))}, e1),
    Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2)), 14n),
      List.drop(&2, Cd.Instr, Out.xs(ask2), 13n), [Stop5Instr()],
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 14n),
        Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2)),
        Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(ask2)}, e2),
      Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(ask2), 13n),
        List.drop(&2, Cd.Instr, Out.xs(Boot.r2.of(regs)), 11n), [Stop5Instr()],
        Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, 13n), Out.xs(ask2),
          Con{Cd.Instr{Ma.Op.host{}, Cd.Const(2, 0), Cd.Const(1, 0), 0, Cd.Word32.k{4}},
            Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(1, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r2.of(regs))), 1), 2n)}},
              Out.xs(Boot.r2.of(regs))}}, e3),
        boot.r2.drop11(regs, hlen))))

def boot.o2.drop17(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)), Nms.n17()) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +e1 = out.xs.pages.ask(1, pages, pages, Boot.r1.of(regs))
  Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)), Nms.n17()),
    List.drop(&2, Cd.Instr, Out.xs(Boot.r1.of(regs)), 15n), [Stop5Instr()],
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, Nms.n17()), Out.xs(Boot.o2.of(regs)),
      Con{Cd.Instr{Ma.Op.host{}, Cd.Const(1, 0), Cd.Const(pages, 0), 0, Cd.Word32.k{4}},
        Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(pages, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n)}},
          Out.xs(Boot.r1.of(regs))}}, e1),
    boot.r1.drop15(regs, hlen))

def boot.ask0.drop19(+regs: List<&2, Nt.Wd>, +req0: U32, +fp_u: U32, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), Nms.n19()) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  +e1 = out.xs.pages.ask(0, req0, fp_u, Boot.o2.of(regs))
  Equal.trans(List<&2, Cd.Instr>, List.drop(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), Nms.n19()),
    List.drop(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)), Nms.n17()), [Stop5Instr()],
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => List.drop(&2, Cd.Instr, xs, Nms.n19()), Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))),
      Con{Cd.Instr{Ma.Op.host{}, Cd.Const(0, 0), Cd.Const(req0, 0), 0, Cd.Word32.k{4}},
        Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(fp_u, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.o2.of(regs))), 1), 2n)}},
          Out.xs(Boot.o2.of(regs))}}, e1),
    boot.o2.drop17(regs, hlen))

def boot.o2.len(+regs: List<&2, Nt.Wd>, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))) == Nms.n18() : Nat}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  +lo1 : {List.length(&2, Cd.Instr, Out.xs(Boot.o1.of(regs))) == 10n : Nat} =
    Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Boot.o1.of(regs))), Nat.add(Nv.Wds.length(regs), 2n), 10n,
      regs.fill.len(regs, 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))),
      (%Equal.sym(Nat, Nv.Wds.length(regs), 8n, hlen) : {Nat.add(_, 2n) == 10n : Nat}; {==}))
  +lr2 : {List.length(&2, Cd.Instr, Out.xs(Boot.r2.of(regs))) == 12n : Nat} =
    Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Boot.r2.of(regs))),
      1n+List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))), 12n,
      Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs), Out.xs(Boot.r2.of(regs)),
        Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}}, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))},
        out.xs.reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))),
      Equal.trans(Nat, 1n+List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))),
        2n+List.length(&2, Cd.Instr, Out.xs(Boot.o1.of(regs))), 12n,
        Equal.cong(List<&2, Cd.Instr>, Nat, xs => 1n+List.length(&2, Cd.Instr, xs),
          Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))),
          Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))},
          out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))),
        Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Instr, Out.xs(Boot.o1.of(regs))), 10n, lo1)))
  +lask2 : {List.length(&2, Cd.Instr, Out.xs(ask2)) == 14n : Nat} =
    Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(ask2)), 2n+List.length(&2, Cd.Instr, Out.xs(Boot.r2.of(regs))), 14n,
      Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs), Out.xs(ask2),
        Con{Cd.Instr{Ma.Op.host{}, Cd.Const(2, 0), Cd.Const(1, 0), 0, Cd.Word32.k{4}},
          Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(1, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r2.of(regs))), 1), 2n)}},
            Out.xs(Boot.r2.of(regs))}},
        out.xs.pages.ask(2, 1, 1, Boot.r2.of(regs))),
      Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Instr, Out.xs(Boot.r2.of(regs))), 12n, lr2))
  +lr1 : {List.length(&2, Cd.Instr, Out.xs(Boot.r1.of(regs))) == Nms.n16() : Nat} =
    Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Boot.r1.of(regs))),
      1n+List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2))), Nms.n16(),
      Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs), Out.xs(Boot.r1.of(regs)),
        Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2))},
        out.xs.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2))),
      Equal.trans(Nat, 1n+List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2))),
        2n+List.length(&2, Cd.Instr, Out.xs(ask2)), Nms.n16(),
        Equal.cong(List<&2, Cd.Instr>, Nat, xs => 1n+List.length(&2, Cd.Instr, xs),
          Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2)),
          Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(ask2)},
          out.xs.reg.put(17, Lk.Reg.answer(), ask2)),
        Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Instr, Out.xs(ask2)), 14n, lask2)))
  Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))), 2n+List.length(&2, Cd.Instr, Out.xs(Boot.r1.of(regs))), Nms.n18(),
    Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs), Out.xs(Boot.o2.of(regs)),
      Con{Cd.Instr{Ma.Op.host{}, Cd.Const(1, 0), Cd.Const(pages, 0), 0, Cd.Word32.k{4}},
        Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(pages, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n)}},
          Out.xs(Boot.r1.of(regs))}},
      out.xs.pages.ask(1, pages, pages, Boot.r1.of(regs))),
    Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Instr, Out.xs(Boot.r1.of(regs))), Nms.n16(), lr1))

def boot.r2.xs(+regs: List<&2, Nt.Wd>) ->
  {Out.xs(Boot.r2.of(regs)) ==
   Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}},
     Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))}} : List<&2, Cd.Instr>}:
  Equal.trans(List<&2, Cd.Instr>, Out.xs(Boot.r2.of(regs)),
    Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}}, Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)))},
    Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}},
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))}},
    out.xs.reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))),
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}}, xs},
      Out.xs(Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))),
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))},
      out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))))

def boot.r1.xs(+regs: List<&2, Nt.Wd>) ->
  {Out.xs(Boot.r1.of(regs)) ==
   Con{Cd.Instr{Ma.Op.set{}, Cd.Const(U32.from_nat(Rt.Start.pages(~Tune.layout())), 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
     Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)))}} : List<&2, Cd.Instr>}:
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  Equal.trans(List<&2, Cd.Instr>, Out.xs(Boot.r1.of(regs)),
    Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2))},
    Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(ask2)}},
    out.xs.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2)),
    Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, xs => Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, xs},
      Out.xs(Cd.Reg.put(17, Lk.Reg.answer(), ask2)),
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(ask2)},
      out.xs.reg.put(17, Lk.Reg.answer(), ask2)))

# Building St.Counts after Reg.put(i, Const(p, 0)) + Reg.put(1+i, Reg.answer()) (CPS)
def boot.counts.pair.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +i: Nat, +p: Nat, +q_u: U32, +sz0: U32, +sz1: U32, +sz2: U32, +rest: List<&2, Cd.Instr>,
  +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hi_lo8: Li.Le(8n, i), +hi_hi: Li.Le(1n+i, Nms.n19()),
  +free: Slot.free(two, i),
  +hle_pq: {U32.is_le(U32.from_nat(p), q_u) == True{} : Bool},
  +hp_fit: {N.fits(Nms.n32(), p) == True{} : Bool},
  +hq_lt: {U32.is_lt(q_u, 65536) == True{} : Bool},
  +hszb: {W.Size(m, b) == Some{U32.mul(q_u, 16384)} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, q_u), r5: Ov.Reads(m, 0, 5, 0), +nz: Ov.Yes(U32.is_ne(fp, 0)),
  +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(U32.from_nat(p), 0), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}},
    Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n+i)}}, rest}}, n, m, pc, kc),
  hat: Sp.At(c, m, pc, fp, alt, sp, two, acc, io),
  go: @+k: Nat -> @+m_fin: Mm.Buffers -> @+m1a: Mm.Buffers -> @+m1b: Mm.Buffers -> @+ws1: List<&2, Lo.Low> ->
    @+m2a: Mm.Buffers -> @+ws2: List<&2, Lo.Low> ->
    L.Le(k, 4n) ->
    Lo.Lows(ws1, m, m1a) -> W.Put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b) ->
    Lo.Lows(ws2, m1b, m2a) -> W.Put(m2a, 0, St.At(1n+i), q_u, 0, m_fin) ->
    Bl.Same3(m, m_fin) -> Bf.SameBuf2(m, m_fin) -> Aw.Calm(m_fin, two) -> Ov.Reads(m_fin, 0, 5, 0) ->
    {W.Size(m_fin, 0) == Some{sz0} : Maybe<&2, U32>} ->
    {W.Size(m_fin, 1) == Some{sz1} : Maybe<&2, U32>} ->
    {W.Size(m_fin, 2) == Some{sz2} : Maybe<&2, U32>} ->
    St.Counts(True{}, m_fin, b, i, p) ->
    Bl.Block(rest, n, m_fin, U32.add(pc, 8), U32.add(kc, 2)) ->
    Sp.At(Sure.Steps(k, c, most), m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, io) -> R) -> R:
  (_, (_, (+hc1, (+hk1, hbl_r0)))) = hbl
  +hi_lo = Li.le([i], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hi_lo8, Unit{}), {==})
  +hi19 = Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n19()}}], Li.E.v{0n}, Li.E.k{Nms.n19()}, (hi_hi, Unit{}), {==})
  +hfi : {N.fits(Nms.n31(), i) == True{} : Bool} = N.fits.le(Nms.n31(), i, Nms.n19(), hi19, {==})
  +hfi1 : {N.fits(Nms.n31(), 1n+i) == True{} : Bool} = N.fits.le(Nms.n31(), 1n+i, Nms.n19(), hi_hi, {==})
  +rest1 : List<&2, Cd.Instr> = Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n+i)}}, rest}
  +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==})
  +ekc2 : {U32.add(U32.add(kc, 2), 0) == U32.add(kc, 2) : U32} = H.u32.add.zero(U32.add(kc, 2))
  +ep_n = num.k(n, U32.from_nat(p))
  +e0_n = num.k(n, 0)
  boot.reg.const.cps(R, c, n, m, pc, kc, fp, alt, sp, two, acc, q_u, i, Cd.Word32.k{U32.from_nat(p)}, Cd.Word32.k{0}, rest1, io, most,
    hi_lo, free, hcalm, r4c, r5, nz, hbl, hat,
    +k1 => +m1a => +m1b => +ws1 => hle1 => +lw1 => +hp1_0 => +s3_1 => hcalm1 => r4c1 => r5_1 => hat1 =>
      +hp1 : W.Put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b) =
        (%ep_n : W.Put(m1a, 0, St.At(i), _, 0, m1b); %e0_n : W.Put(m1a, 0, St.At(i), Re.Number(n, Cd.Word32.k{U32.from_nat(p)}), _, m1b); hp1_0)
      +hbl_r1b = Bl.block.same3(rest1, n, m, m1b, U32.add(pc, 4), U32.add(kc, 2), s3_1, (hc1, (hk1, hbl_r0)))
      boot.reg.ans.cps(R, Sure.Steps(k1, c, most), n, m1b, U32.add(pc, 4), U32.add(kc, 2), fp, alt, sp, two, acc, q_u, 1n+i, rest, io, most, hq,
        K.le.succ(6n, i, hi_lo), slot.good.low(two, 1n+i, K.le.succ(8n, i, hi_lo8), hi_hi), hcalm1, r4c1, r5_1, nz, hbl_r1b, hat1,
        +k2 => +m2a => +m_fin => +ws2 => hle2 => +lw2 => +hp2 => +s3_2 => hcalm2 => _ => r5_2 => hat2 =>
          +s3_all = Bf.trans(3, m_fin, m1b, m, s3_2, s3_1)
          +s2_1 = Bf.same2.trans(m, m1a, m1b, Bf.same2.low(ws1, m, m1a, lw1), Bf.same2.put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, hp1, {==}))
          +s2_2 = Bf.same2.trans(m1b, m2a, m_fin, Bf.same2.low(ws2, m1b, m2a, lw2), Bf.same2.put(m2a, 0, St.At(1n+i), q_u, 0, m_fin, hp2, {==}))
          +s2_all = Bf.same2.trans(m, m1b, m_fin, s2_1, s2_2)
          +hhp_1b : W.Holds(m1b, 0, St.At(i), U32.from_nat(p), 0) = W.puts.there(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, St.at.ne.next(i, hfi), hp1)
          +hhp_2a = St.holds.low(ws2, m1b, m2a, 0, St.At(i), U32.from_nat(p), 0, lw2, St.at.far.lo(i, hfi, hi_lo), St.at.far.hi(i, hfi, hi_lo), hhp_1b)
          +hne_ii1 = K.lt.ne(i, 1n+i, K.le.lt(i, 1n+i, K.le.refl(1n+i)))
          +hhp_fin = St.holds.put.other(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 0, St.At(i), U32.from_nat(p), 0, hp2,
            St.apart.at.ll(0, 1n+i, i, hfi1, hfi, hne_ii1), St.apart.at.hl(0, 1n+i, i, hfi1, hfi),
            St.apart.at.lh(0, 1n+i, i, hfi1, hfi), St.apart.at.hh(0, 1n+i, i, hfi1, hfi, hne_ii1), hhp_2a)
          +hhq_fin : W.Holds(m_fin, 0, St.At(1n+i), q_u, 0) = W.puts.there(m2a, 0, St.At(1n+i), q_u, 0, m_fin, St.at.ne.next(1n+i, hfi1), hp2)
          +hsz0_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 0), W.Size(m2a, 0), Some{sz0}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 0, hp2),
            Equal.trans(Maybe<&2, U32>, W.Size(m2a, 0), W.Size(m1b, 0), Some{sz0}, Lo.size(ws2, m1b, m2a, 0, lw2),
              Equal.trans(Maybe<&2, U32>, W.Size(m1b, 0), W.Size(m1a, 0), Some{sz0}, W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 0, hp1),
                Equal.trans(Maybe<&2, U32>, W.Size(m1a, 0), W.Size(m, 0), Some{sz0}, Lo.size(ws1, m, m1a, 0, lw1), hsz0))))
          +hsz1_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m2a, 1), Some{sz1}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 1, hp2),
            Equal.trans(Maybe<&2, U32>, W.Size(m2a, 1), W.Size(m1b, 1), Some{sz1}, Lo.size(ws2, m1b, m2a, 1, lw2),
              Equal.trans(Maybe<&2, U32>, W.Size(m1b, 1), W.Size(m1a, 1), Some{sz1}, W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 1, hp1),
                Equal.trans(Maybe<&2, U32>, W.Size(m1a, 1), W.Size(m, 1), Some{sz1}, Lo.size(ws1, m, m1a, 1, lw1), hsz1))))
          +hsz2_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m2a, 2), Some{sz2}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 2, hp2),
            Equal.trans(Maybe<&2, U32>, W.Size(m2a, 2), W.Size(m1b, 2), Some{sz2}, Lo.size(ws2, m1b, m2a, 2, lw2),
              Equal.trans(Maybe<&2, U32>, W.Size(m1b, 2), W.Size(m1a, 2), Some{sz2}, W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 2, hp1),
                Equal.trans(Maybe<&2, U32>, W.Size(m1a, 2), W.Size(m, 2), Some{sz2}, Lo.size(ws1, m, m1a, 2, lw1), hsz2))))
          +hszb_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, b), W.Size(m2a, b), Some{U32.mul(q_u, 16384)}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, b, hp2),
            Equal.trans(Maybe<&2, U32>, W.Size(m2a, b), W.Size(m1b, b), Some{U32.mul(q_u, 16384)}, Lo.size(ws2, m1b, m2a, b, lw2),
              Equal.trans(Maybe<&2, U32>, W.Size(m1b, b), W.Size(m1a, b), Some{U32.mul(q_u, 16384)}, W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, b, hp1),
                Equal.trans(Maybe<&2, U32>, W.Size(m1a, b), W.Size(m, b), Some{U32.mul(q_u, 16384)}, Lo.size(ws1, m, m1a, b, lw1), hszb))))
          +qn = U32.to_nat(q_u)
          +eq_back = U321.back(q_u)
          +hle_nat : {Nat.is_le(p, qn) == True{} : Bool} =
            (%U321.to.from(p, hp_fit) : {Nat.is_le(_, qn) == True{} : Bool}; Q.le.nat(U32.from_nat(p), q_u, hle_pq))
          +hlt_nat : {Nat.is_lt(qn, Nms.n65536()) == True{} : Bool} =
            (%K.most.number() : {Nat.is_lt(qn, _) == True{} : Bool}; Q.lt.nat(q_u, 65536, hq_lt))
          +hcnt : St.Counts(True{}, m_fin, b, i, p) =
            (qn, (hle_nat, (hlt_nat,
              ((%Equal.sym(U32, U32.from_nat(qn), q_u, eq_back) : {W.Size(m_fin, b) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hszb_f),
               (hhp_fin, (%Equal.sym(U32, U32.from_nat(qn), q_u, eq_back) : W.Holds(m_fin, 0, St.At(1n+i), _, 0); hhq_fin))))))
          +hbl_fin : Bl.Block(rest, n, m_fin, U32.add(pc, 8), U32.add(kc, 2)) =
            Bl.block.same3(rest, n, m, m_fin, U32.add(pc, 8), U32.add(kc, 2), s3_all,
              (%epc8 : Bl.Block(rest, n, m, _, U32.add(kc, 2)); %ekc2 : Bl.Block(rest, n, m, U32.add(U32.add(pc, 4), 4), _); hbl_r0))
          go(Nat.add(k1, k2))(m_fin)(m1a)(m1b)(ws1)(m2a)(ws2)(le.add(k1, 2n, k2, 2n, hle1, hle2))(lw1)(hp1)(lw2)(hp2)(s3_all)(s2_all)(hcalm2)(r5_2)(hsz0_f)(hsz1_f)(hsz2_f)(hcnt)(hbl_fin)(
            %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
              Sp.At(_, m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, io);
            %epc8 : Sp.At(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m_fin, _, fp, alt, sp, two, acc, io);
            hat2)))

# Tail of Boot.o2.of(regs) from AskOk(buffer 2) -> BootDone.at(27n, regs, ...) (shared by boot.run and boot.ok)
# -------------------------------------------------------------------------------------------------------------

def boot.done.chain(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +c1: Md.Cfg, +k_pre: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +gs_fin: List<&2, Maybe<&2, Nat>>,
  hk1: L.Le(k_pre, b1), +ec1: {Sure.Steps(k_pre, c, most) == c1 : Md.Cfg}, +s3_pre: Bl.Same3(m0, m1), +s2_pre: Bf.SameBuf2(m0, m1),
  hdone: BootDone.at(b2, regs, n, top, two, at_turn, max, oks, c1, m1, xs, qs, most, gs_fin)) ->
  BootDone.at(Nat.add(b1, b2), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most, gs_fin):
  (+k2, (+m_f, (hk2, (s3_2, (s2_2, (hsm1_f, (hsm2_f, (r5_f, (hinv_f, hat_f))))))))) = hdone
  +ec_all : {Sure.Steps(Nat.add(k_pre, k2), c, most) == Sure.Steps(k2, c1, most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k_pre, k2), c, most), Sure.Steps(k2, Sure.Steps(k_pre, c, most), most), Sure.Steps(k2, c1, most),
      Hs.steps.add(k_pre, k2, c, most), Equal.cong(Md.Cfg, Md.Cfg, cfg => Sure.Steps(k2, cfg, most), Sure.Steps(k_pre, c, most), c1, ec1))
  (Nat.add(k_pre, k2), (m_f,
    (le.add(k_pre, b1, k2, b2, hk1, hk2),
     (Bf.trans(3, m_f, m1, m0, s3_2, s3_pre),
      (Bf.same2.trans(m0, m1, m_f, s2_pre, s2_2),
       (hsm1_f, (hsm2_f, (r5_f, (hinv_f,
         %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k_pre, k2), c, most), Sure.Steps(k2, c1, most), ec_all) :
           Aw.At(_, m_f, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs_fin, xs, qs);
         hat_f)))))))))

def boot.after.ask2.ok(+regs: List<&2, Nt.Wd>, +c1: Md.Cfg, +n: Re.Nums, +m1: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +q2_u: U32, +sz0: U32, +sz1: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq2_le_most: {U32.is_le(q2_u, most) == True{} : Bool},
  +hnlt2: {U32.is_lt(q2_u, 1) == False{} : Bool},
  hroom1: Fr.Room(m1, top), hcnt1_1: St.Counts(True{}, m1, 1, Nms.n16(), Rt.Start.pages(~Tune.layout())), hsm1: SizeMost(m1, 1, most),
  hask2: AskOk(c1, n, m1, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 2, q2_u, sz0, sz1, 0, Boot.r2.of(regs), io, most)) ->
  BootDone.at(Nms.n27(), regs, n, top, two, at_turn, max, oks, c1, m1, Sp.inputs(io), Sp.replies(io), most, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))):
  (+k2, (+m2, (hk2, (+s3_2, (+s2_2, (hcalm2, (r4c2, (r5_2, (+hsz0_2, (+hsz1_2, (+hsz2_2, (+hbr2, (hbl_r2_0, hat2))))))))))))) = hask2
  +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
  +hsz0_2a : {W.Size(m2, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_2
  +hsz1_2a : {W.Size(m2, 1) == Some{sz1} : Maybe<&2, U32>} = hsz1_2
  +hsz2_2a : {W.Size(m2, 2) == Some{U32.mul(q2_u, 16384)} : Maybe<&2, U32>} = hsz2_2
  +hq2_lt = Q.le.lt.trans(q2_u, most, 65536, hq2_le_most, hmost_lt)
  +hle_1q2 = Oi.u32.lt_not_le(q2_u, 1, hnlt2)
  +hroom2 = Fr.room.move(m1, m2, top, size.grow.other(m1, m2, 2, 0, q2_u, {==}, hbr2), read.grow.other(m1, m2, 2, q2_u, {==}, hbr2), hroom1)
  +hcnt1_2 = counts.grow.other(True{}, m1, m2, 2, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), q2_u, {==}, {==}, {==}, {==}, hbr2, hcnt1_1)
  +hsm1_2 = size.most.same(m1, m2, 1, most, size.grow.other(m1, m2, 2, 1, q2_u, {==}, hbr2), hsm1)
  hbl_r2 = {(%boot.r2.xs(regs) : Bl.Block(_, n, m2, U32.add(pc, 8), U32.add(kc, 6)); hbl_r2_0) :
    Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}},
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}, Out.xs(Boot.o1.of(regs))}}, n, m2, U32.add(pc, 8), U32.add(kc, 6))}
  +hi_end : Li.Le(Nat.add(8n, Nv.Wds.length(regs)), Nms.n16()) =
    (%Equal.sym(Nat, Nv.Wds.length(regs), 8n, hlen) : Li.Le(Nat.add(8n, _), Nms.n16()); {==})
  boot.counts.pair.cps(BootDone.at(Nms.n27(), regs, n, top, two, at_turn, max, oks, c1, m1, Sp.inputs(io), Sp.replies(io), most, gs2),
    Sure.Steps(k2, c1, most), n, m2, U32.add(pc, 8), U32.add(kc, 6), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
    2, Nms.n18(), 1n, q2_u, sz0, sz1, U32.mul(q2_u, 16384), Out.xs(Boot.o1.of(regs)), Sp.Streams{gs2, Sp.inputs(io), Sp.replies(io)}, most, hq,
    {==}, {==}, ({==}, ({==}, ({==}, {==}))), hle_1q2, {==}, hq2_lt, hsz2_2a, hsz0_2a, hsz1_2a, hsz2_2a, hcalm2, r4c2, r5_2, {==}, hbl_r2, hat2,
    +k3 => +m3 => +m3a => +m3b => +ws3a => +m3c => +ws3b => hk3 => +lw3a => +hp3a => +lw3b => +hp3b => +s3_3 => +s2_3 => hcalm3 => r5_3 => _ => hsz1_3 => hsz2_3 => hcnt2_3 => hbl_o1 => hat3 =>
      +hroom3 = Fr.room.put(m3c, 0, {==}, St.At(Nms.n19()), q2_u, 0, m3, top, hp3b,
        Fr.room.low(ws3b, m3b, m3c, top, lw3b,
          Fr.room.put(m3a, 0, {==}, St.At(Nms.n18()), 1, 0, m3b, top, hp3a, Fr.room.low(ws3a, m2, m3a, top, lw3a, hroom2))))
      +hcnt1_3 = St.counts.put.ctl(True{}, m3c, Nms.n19(), q2_u, 0, m3, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), hp3b, {==}, {==},
        St.counts.low(True{}, ws3b, m3b, m3c, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), lw3b, {==}, {==},
          St.counts.put.ctl(True{}, m3a, Nms.n18(), 1, 0, m3b, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), hp3a, {==}, {==},
            St.counts.low(True{}, ws3a, m2, m3a, 1, Nms.n16(), Rt.Start.pages(~Tune.layout()), lw3a, {==}, {==}, hcnt1_2))))
      +hsm1_3 = size.most.same(m2, m3, 1, most, Equal.trans(Maybe<&2, U32>, W.Size(m3, 1), Some{sz1}, W.Size(m2, 1), hsz1_3, Equal.sym(Maybe<&2, U32>, W.Size(m2, 1), Some{sz1}, hsz1_2a)), hsm1_2)
      +hsm2_3 : SizeMost(m3, 2, most) = (q2_u, (hsz2_3, hq2_le_most))
      regs.fill.cps(BootDone.at(Nms.n27(), regs, n, top, two, at_turn, max, oks, c1, m1, Sp.inputs(io), Sp.replies(io), most, gs2),
        regs, Nil{}, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())),
        top, Rt.Start.pages(~Tune.layout()), 1n, Sure.Steps(k3, Sure.Steps(k2, c1, most), most), n, m3,
        U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
        Sp.Streams{gs2, Sp.inputs(io), Sp.replies(io)}, most, hi_end, hok, Unit{}, hcalm3, hroom3, hcnt1_3, hcnt2_3, r5_3, {==}, hbl_o1, hat3,
        +k4 => +m4 => hk4_0 => +s3_4 => +s2_4 => esz1_4 => esz2_4 => hcalm4 => hroom4 => hregs4 => hcnt1_4 => hcnt2_4 => r5_4 => hbl_jmp => hat4 =>
          +hk4 : L.Le(k4, Nms.n16()) = (%hlen : L.Le(k4, Nat.double(_)); hk4_0)
          +k23 = Nat.add(k2, k3)
          +hk234 : L.Le(Nat.add(k23, k4), Nms.n25()) = le.add(k23, 9n, k4, Nms.n16(), le.add(k2, 5n, k3, 4n, hk2, hk3), hk4)
          +ec234 : {Sure.Steps(Nat.add(k23, k4), c1, most) == Sure.Steps(k4, Sure.Steps(k3, Sure.Steps(k2, c1, most), most), most) : Md.Cfg} =
            Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k23, k4), c1, most), Sure.Steps(k4, Sure.Steps(k23, c1, most), most),
              Sure.Steps(k4, Sure.Steps(k3, Sure.Steps(k2, c1, most), most), most),
              Hs.steps.add(k23, k4, c1, most),
              Equal.cong(Md.Cfg, Md.Cfg, cfg => Sure.Steps(k4, cfg, most), Sure.Steps(k23, c1, most), Sure.Steps(k3, Sure.Steps(k2, c1, most), most), Hs.steps.add(k2, k3, c1, most)))
          +s3_14 = Bf.trans(3, m4, m3, m1, s3_4,
            Bf.trans(3, m3, m2, m1, s3_3, s3_2))
          +s2_14 = Bf.same2.trans(m1, m2, m4, s2_2, Bf.same2.trans(m2, m3, m4, s2_3, s2_4))
          +hsm1_4 = size.most.same(m3, m4, 1, most, esz1_4, hsm1_3)
          +hsm2_4 = size.most.same(m3, m4, 2, most, esz2_4, hsm2_3)
          boot.done.chain(Nms.n25(), 2n, regs, n, top, two, at_turn, max, oks, c1, Sure.Steps(k4, Sure.Steps(k3, Sure.Steps(k2, c1, most), most), most), Nat.add(k23, k4), m1, m4, Sp.inputs(io), Sp.replies(io), most, gs2, hk234, ec234, s3_14, s2_14,
            boot.jump.turn(regs, Sure.Steps(k4, Sure.Steps(k3, Sure.Steps(k2, c1, most), most), most), n, m4,
              U32.add(U32.add(U32.add(pc, 8), 8), U32.shln(U32.from_nat(Nv.Wds.length(regs)), 2n)),
              U32.add(U32.add(U32.add(kc, 6), 2), U32.shln(U32.from_nat(Nv.Wds.length(regs)), 1n)),
              top, two, at_turn, max, oks, gs2, Sp.inputs(io), Sp.replies(io), most, hpl, hlen, hcalm4, hroom4, hregs4, hcnt1_4, hcnt2_4, hsm1_4, hsm2_4, r5_4, hbl_jmp, hat4))))

# Full Boot.o2.of(regs) execution (either OOM or reaches Fn.turn() with Sp.Inv)
# -----------------------------------------------------------------------------

def BootEither.at(+b_oom: Nat, +b_done: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, BootOom.of(b_oom, c, qs, most), Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs_fin => BootDone.at(b_done, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin)>>

def BootEither.of(regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  BootEither.at(Nms.n48(), Nms.n48(), regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)

def boot.either.weaken(+bo1: Nat, +bo2: Nat, +bd1: Nat, +bd2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ho: L.Le(bo1, bo2), hd: L.Le(bd1, bd2),
  res: BootEither.at(bo1, bd1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)) ->
  BootEither.at(bo2, bd2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most):
  match res:
    case Inl{hoom}:
      Inl{boot.oom.weaken(bo1, bo2, c, qs, most, ho, hoom)}
    case Inr{Tuple{+gs_f, hdone}}:
      Inr{(gs_f, boot.done.weaken(bd1, bd2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_f, hd, hdone))}

def boot.o2.after2(lt2: Bool, +b_pre: Nat, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +c1: Md.Cfg, +k_pre: Nat, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +pc: U32, +kc: U32, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +q2_u: U32, +sz0: U32, +sz1: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  hk_pre: L.Le(k_pre, b_pre), +ec1: {Sure.Steps(k_pre, c, most) == c1 : Md.Cfg},
  +s3_pre: Bl.Same3(m0, m1), +s2_pre: Bf.SameBuf2(m0, m1),
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq2_le_most: {U32.is_le(q2_u, most) == True{} : Bool},
  +elt2: {U32.is_lt(q2_u, 1) == lt2 : Bool},
  hroom1: Fr.Room(m1, top), hcnt1_1: St.Counts(True{}, m1, 1, Nms.n16(), Rt.Start.pages(~Tune.layout())), hsm1: SizeMost(m1, 1, most),
  hask2: Bool.pick(Data, lt2, BootOom.of(8n, c1, Sp.replies(io), most),
    AskOk(c1, n, m1, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 2, q2_u, sz0, sz1, 0, Boot.r2.of(regs), io, most))) ->
  BootEither.at(Nat.add(b_pre, 8n), Nat.add(b_pre, Nms.n27()), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  match lt2 elt2 hask2:
    case True{} _ Tuple{+ko, Tuple{hko, eco}}:
      Inl{(Nat.add(k_pre, ko), (le.add(k_pre, b_pre, ko, 8n, hk_pre, hko),
        Hs.stop.after(k_pre, ko, c, Oc.Outcome.out_of_memory{}, Sp.replies(io), most, (%Equal.sym(Md.Cfg, Sure.Steps(k_pre, c, most), c1, ec1) : Hs.Stop(_, ko, Oc.Outcome.out_of_memory{}, Sp.replies(io), most); eco))))}
    case False{} elt2f hask2_ok:
      Inr{(Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)),
        boot.done.chain(b_pre, Nms.n27(), regs, n, top, two, at_turn, max, oks, c, c1, k_pre, m0, m1, Sp.inputs(io), Sp.replies(io), most, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), hk_pre, ec1, s3_pre, s2_pre,
          boot.after.ask2.ok(regs, c1, n, m1, pc, kc, top, two, at_turn, max, oks, q2_u, sz0, sz1, io, most, hq, hpl, hlen, hok, hmost_lt, hq2_le_most, elt2f, hroom1, hcnt1_1, hsm1, hask2_ok)))}

def boot.o2.after1(lt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +q1_u: U32, +sz0: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq1_le_most: {U32.is_le(q1_u, most) == True{} : Bool},
  +elt1: {U32.is_lt(q1_u, U32.from_nat(Rt.Start.pages(~Tune.layout()))) == lt1 : Bool},
  hroom0: Fr.Room(m0, top),
  hstop: StopAt(n, m0, U32.add(pc, 68)),
  hask1: Bool.pick(Data, lt1, BootOom.of(8n, c, Sp.replies(io), most),
    AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), io, most))) ->
  BootEither.at(Nms.n17(), Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  match lt1 elt1 hask1:
    case True{} _ hoom:
      Inl{boot.oom.weaken(8n, Nms.n17(), c, Sp.replies(io), most, {==}, hoom)}
    case False{} elt1f Tuple{+k1, Tuple{+m1, Tuple{hk1, Tuple{+s3_1, Tuple{+s2_1, Tuple{hcalm1, Tuple{r4c1, Tuple{r5_1, Tuple{+hsz0_1, Tuple{+hsz1_1, Tuple{+hsz2_1, Tuple{+hbr1, Tuple{hbl_r1_0, hat1}}}}}}}}}}}}}:
      +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
      +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
      +hsz0_1a : {W.Size(m1, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_1
      +hsz1_1a : {W.Size(m1, 1) == Some{U32.mul(q1_u, 16384)} : Maybe<&2, U32>} = hsz1_1
      +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
      +hq1_lt = Q.le.lt.trans(q1_u, most, 65536, hq1_le_most, hmost_lt)
      +hle_pq1 = Oi.u32.lt_not_le(q1_u, pages, elt1f)
      +hroom1 = Fr.room.move(m0, m1, top, size.grow.other(m0, m1, 1, 0, q1_u, {==}, hbr1), read.grow.other(m0, m1, 1, q1_u, {==}, hbr1), hroom0)
      +fp33 : {N.fits(Nms.n32(), Rt.Start.pages(~Tune.layout())) == True{} : Bool} = start.pages.fits()
      hbl_r1 = {(%boot.r1.xs(regs) : Bl.Block(_, n, m1, U32.add(pc, 8), U32.add(kc, 6)); hbl_r1_0) :
        Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
          Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)))}}, n, m1, U32.add(pc, 8), U32.add(kc, 6))}
      boot.counts.pair.cps(BootEither.at(Nms.n17(), Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most),
        Sure.Steps(k1, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
        1, Nms.n16(), Rt.Start.pages(~Tune.layout()), q1_u, sz0, U32.mul(q1_u, 16384), 0, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))), Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most, hq,
        {==}, {==}, ({==}, ({==}, ({==}, {==}))), hle_pq1, fp33, hq1_lt, hsz1_1a, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r4c1, r5_1, {==}, hbl_r1, hat1,
        +k2 => +m2 => +m2a => +m2b => +ws2a => +m2c => +ws2b => hk2 => +lw2a => +hp2a => +lw2b => +hp2b => +s3_2 => +s2_2 => hcalm2 => r5_2 => hsz0_2 => +hsz1_2 => +hsz2_2 => hcnt1_2 => hbl_ask2 => hat2 =>
          +hroom2 = Fr.room.put(m2c, 0, {==}, St.At(Nms.n17()), q1_u, 0, m2, top, hp2b,
            Fr.room.low(ws2b, m2b, m2c, top, lw2b,
              Fr.room.put(m2a, 0, {==}, St.At(Nms.n16()), pages, 0, m2b, top, hp2a, Fr.room.low(ws2a, m1, m2a, top, lw2a, hroom1))))
          +s3_02 = Bf.trans(3, m2, m1, m0, s3_2, s3_1)
          +s2_02 = Bf.same2.trans(m0, m1, m2, s2_1, s2_2)
          +hsm1_2 : SizeMost(m2, 1, most) = (q1_u, (hsz1_2, hq1_le_most))
          +q2_u = Sv.Spirv.grown(Sv.Spirv.answer(gs1), 0, 1, most)
          +h0_le_most : {U32.is_le(0, most) == True{} : Bool} = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
          +hq2_le_most = grown.le.most(Sv.Spirv.answer(gs1), 0, 1, most, h0_le_most)
          +hq2_le_sz : {U32.is_le(0, U32.mul(q2_u, 16384)) == True{} : Bool} = u32.le.of.nat(0, U32.mul(q2_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q2_u, 16384))))
          +estp2 : {U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48) == U32.add(pc, 68) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{8}}, Gr.G.k{4}}, Gr.G.k{48}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
          +hstop2 : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r2.of(regs))), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(Boot.r2.of(regs)), 12, boot.r2.count(regs, hlen)) : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48), U32.add(pc, 68), estp2) : StopAt(n, m2, _);
             stop.same3(n, m0, m2, U32.add(pc, 68), s3_02, hstop))
          +hask2 = boot.pages.ask(Sure.Steps(k2, Sure.Steps(k1, c, most), most), n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2),
            64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 2, 1, 1, 0, 0, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs),
            gs1, Sp.inputs(io), Sp.replies(io), most, hq, hmost_lt, {==}, {==}, hsz2_2, hsz0_2, hsz1_2, hsz2_2, hq2_le_sz, hcalm2, r5_2, {==}, hstop2, hbl_ask2, hat2)
          boot.o2.after2(U32.is_lt(q2_u, 1), 9n, regs, c, Sure.Steps(k2, Sure.Steps(k1, c, most), most), Nat.add(k1, k2), n, m0, m2,
            U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), top, two, at_turn, max, oks, q2_u, sz0, U32.mul(q1_u, 16384),
            Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most, hq, le.add(k1, 5n, k2, 4n, hk1, hk2), Hs.steps.add(k1, k2, c, most), s3_02, s2_02, hpl, hlen, hok, hmost_lt, hq2_le_most, {==}, hroom2, hcnt1_2, hsm1_2, hask2))

# LAW: execute Boot.o2.of(regs) from any state with Fr.Room and buffers 1, 2 empty
def boot.o2(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0), hroom0: Fr.Room(m0, top),
  hbl: Bl.Block(Out.xs(Boot.o2.of(regs)), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs0, xs, qs)) ->
  BootEither.at(Nms.n17(), Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +q1_u = Sv.Spirv.grown(Sv.Spirv.answer(gs0), 0, pages, most)
  +h0_le_most : {U32.is_le(0, most) == True{} : Bool} = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
  +hq1_le_most = grown.le.most(Sv.Spirv.answer(gs0), 0, pages, most, h0_le_most)
  +hq1_le_sz : {U32.is_le(0, U32.mul(q1_u, 16384)) == True{} : Bool} = u32.le.of.nat(0, U32.mul(q1_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q1_u, 16384))))
  with.dup.block(BootEither.at(Nms.n17(), Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
    Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl, hbl_a => hbl_b =>
      +hstop : StopAt(n, m0, U32.add(pc, 68)) =
        (%boot.o2.drop17(regs, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 68), kc2)>;
         block.drop(Nms.n17(), Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl_a))
      +estp1 : {U32.add(U32.add(pc, 4), 64) == U32.add(pc, 68) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{64}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
      +hstop1 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n))) =
        (%Equal.sym(U32, Cd.Out.count(Boot.r1.of(regs)), 16, boot.r1.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
         %Equal.sym(U32, U32.add(U32.add(pc, 4), 64), U32.add(pc, 68), estp1) : StopAt(n, m0, _); hstop)
      +hask1 = boot.pages.ask(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
        1, pages, pages, 0, 0, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most, hq, hmost_lt, {==}, {==}, hsz1, hsz0, hsz1, hsz2, hq1_le_sz, hcalm, r5, {==}, hstop1, hbl_b, hat)
      boot.o2.after1(U32.is_lt(q1_u, pages), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, q1_u, sz0, Sp.Streams{gs0, xs, qs}, most, hq,
        hpl, hlen, hok, hmost_lt, hq1_le_most, {==}, hroom0, hstop, hask1))

# Full Boot.out.of(regs, ...) execution (handles optional buffer-0 grow when 1 < Frames.pages(top))
# -------------------------------------------------------------------------------------------------

def boot.either.chain(+b0: Nat, +bo: Nat, +bd: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +k0: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hk0: L.Le(k0, b0), +s3_0: Bl.Same3(m0, m1), +s2_0: Bf.SameBuf2(m0, m1),
  res: BootEither.at(bo, bd, regs, n, top, two, at_turn, max, oks, Sure.Steps(k0, c, most), m1, xs, qs, most)) ->
  BootEither.at(Nat.add(b0, bo), Nat.add(b0, bd), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match res:
    case Inl{Tuple{+k2, Tuple{hk2, ec2}}}:
      Inl{(Nat.add(k0, k2), (le.add(k0, b0, k2, bo, hk0, hk2),
        Hs.stop.after(k0, k2, c, Oc.Outcome.out_of_memory{}, qs, most, ec2)))}
    case Inr{Tuple{+gs_f, hdone}}:
      Inr{(gs_f, boot.done.chain(b0, bd, regs, n, top, two, at_turn, max, oks, c, Sure.Steps(k0, c, most), k0, m0, m1, xs, qs, most, gs_f, hk0, {==}, s3_0, s2_0, hdone))}

def boot.run.after0(lt0: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +fp_u: U32, +q0_u: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq0_lt: {U32.is_lt(q0_u, 65536) == True{} : Bool},
  +hfp_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u))),
  +elt0: {U32.is_lt(q0_u, fp_u) == lt0 : Bool},
  hask0: Bool.pick(Data, lt0, BootOom.of(8n, c, Sp.replies(io), most),
    AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), io, most))) ->
  BootEither.at(Nms.n22(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  match lt0 elt0 hask0:
    case True{} _ hoom:
      Inl{boot.oom.weaken(8n, Nms.n22(), c, Sp.replies(io), most, {==}, hoom)}
    case False{} elt0f Tuple{+k0, Tuple{+m1, Tuple{hk0, Tuple{+s3_0, Tuple{+s2_0, Tuple{+hcalm1, Tuple{_, Tuple{r5_1, Tuple{+hsz0_1, Tuple{+hsz1_1, Tuple{+hsz2_1, Tuple{_, Tuple{hbl_o2, hat1}}}}}}}}}}}}}:
      +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
      +hsz0_1a : {W.Size(m1, 0) == Some{U32.mul(q0_u, 16384)} : Maybe<&2, U32>} = hsz0_1
      +hsz1_1a : {W.Size(m1, 1) == Some{0} : Maybe<&2, U32>} = hsz1_1
      +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
      +q0n = U32.to_nat(q0_u)
      +fq0 : {N.fits(Nms.n16(), q0n) == True{} : Bool} = u32.lt_most.fits16(q0_u, hq0_lt)
      +hle_fp_q0 : Li.Le(U32.to_nat(fp_u), q0n) = Q.le.nat(fp_u, q0_u, Oi.u32.lt_not_le(q0_u, fp_u, elt0f))
      +hle_end : Li.Le(Fr.Frame.end(top), Q.times2(13n, q0n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, q0n), hfp_end,
          (%Fr.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, q0n));
           %Fr.mul.times2(13n, q0n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Fr.mul.le.l(U32.to_nat(fp_u), q0n, Q.times2(13n, 1n), hle_fp_q0)))
      +hroom1 : Fr.Room(m1, top) =
        Fr.room.pages(m1, top, q0n, (%Equal.sym(U32, U32.from_nat(q0n), q0_u, U321.back(q0_u)) : {W.Size(m1, 0) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz0_1a), fq0, hle_end, calm.frames(m1, top, two, e2, hcalm1))
      boot.either.chain(5n, Nms.n17(), Nms.n36(), regs, n, top, two, at_turn, max, oks, c, k0, m0, m1, Sp.inputs(io), Sp.replies(io), most, hk0, s3_0, s2_0,
        boot.o2(regs, Sure.Steps(k0, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), top, two, at_turn, max, oks, U32.mul(q0_u, 16384),
          gs1, Sp.inputs(io), Sp.replies(io), most, hq, hpl, hlen, hok, hmost_lt, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r5_1, hroom1, hbl_o2, hat1))

def boot.run.branch(gt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  +hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  +egt1: {U32.is_lt(1, Lk.Frames.pages(U32.from_nat(top))) == gt1 : Bool},
  hbl: Bl.Block(Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(Lk.Frames.pages(U32.from_nat(top)), 1), Lk.Frames.pages(U32.from_nat(top)), Boot.o2.of(regs)), Boot.o2.of(regs))), n, m0, pc, kc),
  hat: Sp.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, io)) ->
  BootEither.at(Nms.n22(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  match gt1 egt1 hbl:
    case False{} egt1f hbl_o2:
      +fp_u = Lk.Frames.pages(U32.from_nat(top))
      +hfp_end = frames.pages.end(top, htop)
      +hfp_le1 : Li.Le(U32.to_nat(fp_u), 1n) = Q.le.nat(fp_u, 1, Oi.u32.lt_not_le(1, fp_u, egt1f))
      +hend1 : Li.Le(Fr.Frame.end(top), Q.times2(13n, 1n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, 1n), hfp_end,
          (%Fr.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, 1n));
           %Fr.mul.times2(13n, 1n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Fr.mul.le.l(U32.to_nat(fp_u), 1n, Q.times2(13n, 1n), hfp_le1)))
      +hroom0 : Fr.Room(m0, top) = Fr.room.pages(m0, top, 1n, hsz0, {==}, hend1, calm.frames(m0, top, two, e2, hcalm))
      boot.either.weaken(Nms.n17(), Nms.n22(), Nms.n36(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most, {==}, {==},
        boot.o2(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, 16384, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hpl, hlen, hok, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, hroom0, hbl_o2, hat))
    case True{} _ hbl_ask0:
      +fp_u = Lk.Frames.pages(U32.from_nat(top))
      +hfp_end = frames.pages.end(top, htop)
      +req0 = U32.sub(fp_u, 1)
      +q0_u = Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), 1, req0, most)
      +hgl = grown.ge.lt(Sv.Spirv.answer(Sp.grants(io)), 1, req0, most, {==}, hmost_lt)
      +h1_le_q0 = K.p2.fst({U32.is_le(1, q0_u) == True{} : Bool}, {U32.is_lt(q0_u, 65536) == True{} : Bool}, hgl)
      +hq0_lt = K.p2.snd({U32.is_le(1, q0_u) == True{} : Bool}, {U32.is_lt(q0_u, 65536) == True{} : Bool}, hgl)
      +hsz_le : {U32.is_le(16384, U32.mul(q0_u, 16384)) == True{} : Bool} =
        u32.mul.page.le(1, q0_u, h1_le_q0, hq0_lt)
      with.dup.block(BootEither.at(Nms.n22(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most),
        Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0, hbl_ask0_a => hbl_ask0_b =>
          +hstop0_raw : StopAt(n, m0, U32.add(pc, 76)) =
            (%boot.ask0.drop19(regs, req0, fp_u, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 76), kc2)>;
             block.drop(Nms.n19(), Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0_a))
          +estp0 : {U32.add(U32.add(pc, 4), 72) == U32.add(pc, 76) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{72}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{76}}, {==})
          +hstop0 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.o2.of(regs))), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(Boot.o2.of(regs)), 18, boot.o2.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, U32.add(U32.add(pc, 4), 72), U32.add(pc, 76), estp0) : StopAt(n, m0, _); hstop0_raw)
          +hask0 = boot.pages.ask(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
            0, req0, fp_u, 1, 16384, 16384, 0, 0, Boot.o2.of(regs), Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hmost_lt, {==}, {==}, hsz0, hsz0, hsz1, hsz2, hsz_le, hcalm, r5, {==}, hstop0, hbl_ask0_b, hat)
          boot.run.after0(U32.is_lt(q0_u, fp_u), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, fp_u, q0_u, io, most, hq,
            e2, hpl, hlen, hok, hmost_lt, hq0_lt, hfp_end, {==}, hask0))

# LAW: Boot.out.of(regs, Frames.pages(top)) either OOMs (Outcome.out_of_memory) or reaches Fn.turn() with Sp.Inv
def boot.run(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  +hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  hbl: Bl.Block(Out.xs(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs0, xs, qs)) ->
  BootEither.at(Nms.n22(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  boot.run.branch(U32.is_lt(1, Lk.Frames.pages(U32.from_nat(top))), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, Sp.Streams{gs0, xs, qs}, most, hq,
    e2, hpl, hlen, hok, htop, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, {==},
    (%boot.out.of.eq(regs, Lk.Frames.pages(U32.from_nat(top))) : Bl.Block(Out.xs(_), n, m0, pc, kc); hbl), hat)

# Non-OOM theorem: when grows are granted and most covers frames_pages, Rt.Start.pages(), and 1
# ---------------------------------------------------------------------------------------------

def BootGranted.at(+bound: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs_fin =>
    K.P2({Sv.Spirv.grants(gs_fin) == True{} : Bool}, BootDone.at(bound, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin))>

def BootGranted.of(regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  BootGranted.at(Nms.n48(), regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)

def boot.granted.weaken(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hle: L.Le(b1, b2), res: BootGranted.at(b1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)) ->
  BootGranted.at(b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most):
  (+gs_f, (hgr_f, hdone)) = res
  (gs_f, (hgr_f, boot.done.weaken(b1, b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_f, hle, hdone)))

def boot.o2.ok.after1(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32,
  +q1_u: U32, +g2k: Nat, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +eg2: {Sv.Spirv.answer(Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))) == Some{g2k} : Maybe<&2, Nat>},
  +hgrants2: {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)))) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq1_le_most: {U32.is_le(q1_u, most) == True{} : Bool},
  +hnlt1: {U32.is_lt(q1_u, U32.from_nat(Rt.Start.pages(~Tune.layout()))) == False{} : Bool},
  hroom0: Fr.Room(m0, top), hstop: StopAt(n, m0, U32.add(pc, 68)),
  hask1: AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), io, most)) ->
  BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  (+k1, (+m1, (hk1, (+s3_1, (+s2_1, (hcalm1, (r4c1, (r5_1, (+hsz0_1, (+hsz1_1, (+hsz2_1, (+hbr1, (hbl_r1_0, hat1))))))))))))) = hask1
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
  +gs2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs1)
  +hsz0_1a : {W.Size(m1, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_1
  +hsz1_1a : {W.Size(m1, 1) == Some{U32.mul(q1_u, 16384)} : Maybe<&2, U32>} = hsz1_1
  +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
  +hq1_lt = Q.le.lt.trans(q1_u, most, 65536, hq1_le_most, hmost_lt)
  +hle_pq1 = Oi.u32.lt_not_le(q1_u, pages, hnlt1)
  +hroom1 = Fr.room.move(m0, m1, top, size.grow.other(m0, m1, 1, 0, q1_u, {==}, hbr1), read.grow.other(m0, m1, 1, q1_u, {==}, hbr1), hroom0)
  +fp33 : {N.fits(Nms.n32(), Rt.Start.pages(~Tune.layout())) == True{} : Bool} = start.pages.fits()
  hbl_r1 = {(%boot.r1.xs(regs) : Bl.Block(_, n, m1, U32.add(pc, 8), U32.add(kc, 6)); hbl_r1_0) :
    Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)))}}, n, m1, U32.add(pc, 8), U32.add(kc, 6))}
  boot.counts.pair.cps(BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most),
    Sure.Steps(k1, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
    1, Nms.n16(), Rt.Start.pages(~Tune.layout()), q1_u, sz0, U32.mul(q1_u, 16384), 0, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))), Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most, hq,
    {==}, {==}, ({==}, ({==}, ({==}, {==}))), hle_pq1, fp33, hq1_lt, hsz1_1a, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r4c1, r5_1, {==}, hbl_r1, hat1,
    +k2 => +m2 => +m2a => +m2b => +ws2a => +m2c => +ws2b => hk2 => +lw2a => +hp2a => +lw2b => +hp2b => +s3_2 => +s2_2 => hcalm2 => r5_2 => hsz0_2 => +hsz1_2 => +hsz2_2 => hcnt1_2 => hbl_ask2 => hat2 =>
      +hroom2 = Fr.room.put(m2c, 0, {==}, St.At(Nms.n17()), q1_u, 0, m2, top, hp2b,
        Fr.room.low(ws2b, m2b, m2c, top, lw2b,
          Fr.room.put(m2a, 0, {==}, St.At(Nms.n16()), pages, 0, m2b, top, hp2a, Fr.room.low(ws2a, m1, m2a, top, lw2a, hroom1))))
      +s3_02 = Bf.trans(3, m2, m1, m0, s3_2, s3_1)
      +s2_02 = Bf.same2.trans(m0, m1, m2, s2_1, s2_2)
      +hsm1_2 : SizeMost(m2, 1, most) = (q1_u, (hsz1_2, hq1_le_most))
      +h0_le_most : {U32.is_le(0, most) == True{} : Bool} = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
      +q2_u = Sv.Spirv.grown(Sv.Spirv.answer(gs1), 0, 1, most)
      +hq2_le_most = grown.le.most(Sv.Spirv.answer(gs1), 0, 1, most, h0_le_most)
      +hq2_le_sz : {U32.is_le(0, U32.mul(q2_u, 16384)) == True{} : Bool} = u32.le.of.nat(0, U32.mul(q2_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q2_u, 16384))))
      +hnlt2 : {U32.is_lt(q2_u, 1) == False{} : Bool} =
        (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs1), Some{g2k}, eg2) : {U32.is_lt(Sv.Spirv.grown(_, 0, 1, most), 1) == False{} : Bool};
         grown.ok(g2k, 0, 1, most, h0_le_most, Q.le.nat(1, most, hmost_1)))
      +estp2 : {U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48) == U32.add(pc, 68) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{8}}, Gr.G.k{4}}, Gr.G.k{48}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
      +hstop2 : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r2.of(regs))), 1), 2n))) =
        (%Equal.sym(U32, Cd.Out.count(Boot.r2.of(regs)), 12, boot.r2.count(regs, hlen)) : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
         %Equal.sym(U32, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48), U32.add(pc, 68), estp2) : StopAt(n, m2, _);
         stop.same3(n, m0, m2, U32.add(pc, 68), s3_02, hstop))
      +c2 = Sure.Steps(k2, Sure.Steps(k1, c, most), most)
      +hask2 : AskOk(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 2, q2_u, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most) =
        (%hnlt2 : Bool.pick(Data, _, BootOom.of(8n, c2, Sp.replies(io), most), AskOk(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 2, q2_u, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most));
         boot.pages.ask(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
           2, 1, 1, 0, 0, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), gs1, Sp.inputs(io), Sp.replies(io), most, hq, hmost_lt, {==}, {==}, hsz2_2, hsz0_2, hsz1_2, hsz2_2, hq2_le_sz, hcalm2, r5_2, {==}, hstop2, hbl_ask2, hat2))
      (gs2, (hgrants2,
        boot.done.chain(9n, Nms.n27(), regs, n, top, two, at_turn, max, oks, c, c2, Nat.add(k1, k2), m0, m2, Sp.inputs(io), Sp.replies(io), most, gs2, le.add(k1, 5n, k2, 4n, hk1, hk2), Hs.steps.add(k1, k2, c, most), s3_02, s2_02,
          boot.after.ask2.ok(regs, c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), top, two, at_turn, max, oks, q2_u, sz0, U32.mul(q1_u, 16384),
            Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most, hq, hpl, hlen, hok, hmost_lt, hq2_le_most, hnlt2, hroom2, hcnt1_2, hsm1_2, hask2)))))

def boot.o2.ok(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hgrants: {Sv.Spirv.grants(Sp.grants(io)) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0), hroom0: Fr.Room(m0, top),
  hbl: Bl.Block(Out.xs(Boot.o2.of(regs)), n, m0, pc, kc),
  hat: Sp.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, io)) ->
  BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  +pages = U32.from_nat(Rt.Start.pages(~Tune.layout()))
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
  with.dup.block(BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most),
    Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl, hbl_a => hbl_b =>
      grants.split.cps(BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most), Sp.grants(io), hgrants, +g1k => +eg1 => +hgrants1 =>
        grants.split.cps(BootGranted.at(Nms.n36(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most), gs1, hgrants1, +g2k => +eg2 => +hgrants2 =>
          +h0_le_most : {U32.is_le(0, most) == True{} : Bool} = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
          +q1_u = Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), 0, pages, most)
          +hq1_le_most = grown.le.most(Sv.Spirv.answer(Sp.grants(io)), 0, pages, most, h0_le_most)
          +hq1_le_sz : {U32.is_le(0, U32.mul(q1_u, 16384)) == True{} : Bool} = u32.le.of.nat(0, U32.mul(q1_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q1_u, 16384))))
          +e0p : {U32.add(0, pages) == pages : U32} = Gr.eq([], [pages], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==})
          +hnlt1 : {U32.is_lt(q1_u, pages) == False{} : Bool} =
            (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(Sp.grants(io)), Some{g1k}, eg1) : {U32.is_lt(Sv.Spirv.grown(_, 0, pages, most), pages) == False{} : Bool};
             %e0p : {U32.is_lt(Sv.Spirv.grown(Some{g1k}, 0, pages, most), _) == False{} : Bool};
             grown.ok(g1k, 0, pages, most, h0_le_most, Q.le.nat(pages, most, hmost_33)))
          +hstop : StopAt(n, m0, U32.add(pc, 68)) =
            (%boot.o2.drop17(regs, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 68), kc2)>;
             block.drop(Nms.n17(), Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl_a))
          +estp1 : {U32.add(U32.add(pc, 4), 64) == U32.add(pc, 68) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{64}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
          +hstop1 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(Boot.r1.of(regs)), 16, boot.r1.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, U32.add(U32.add(pc, 4), 64), U32.add(pc, 68), estp1) : StopAt(n, m0, _); hstop)
          +hask1 : AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), io, most) =
            (%hnlt1 : Bool.pick(Data, _, BootOom.of(8n, c, Sp.replies(io), most), AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), io, most));
             boot.pages.ask(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
               1, pages, pages, 0, 0, sz0, 0, 0, Boot.r1.of(regs), Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hmost_lt, {==}, {==}, hsz1, hsz0, hsz1, hsz2, hq1_le_sz, hcalm, r5, {==}, hstop1, hbl_b, hat))
          boot.o2.ok.after1(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, sz0, q1_u, g2k, io, most, hq,
            hpl, hlen, hok, eg2, hgrants2, hmost_1, hmost_lt, hq1_le_most, hnlt1, hroom0, hstop, hask1))))

def boot.granted.chain(+b0: Nat, +bd: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +k0: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hk0: L.Le(k0, b0), +s3_0: Bl.Same3(m0, m1), +s2_0: Bf.SameBuf2(m0, m1),
  res: BootGranted.at(bd, regs, n, top, two, at_turn, max, oks, Sure.Steps(k0, c, most), m1, xs, qs, most)) ->
  BootGranted.at(Nat.add(b0, bd), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  (+gs_f, (hgr_f, hdone)) = res
  (gs_f, (hgr_f, boot.done.chain(b0, bd, regs, n, top, two, at_turn, max, oks, c, Sure.Steps(k0, c, most), k0, m0, m1, xs, qs, most, gs_f, hk0, {==}, s3_0, s2_0, hdone)))

def boot.ok.after0(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +fp_u: U32, +q0_u: U32, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hgrants1: {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hq0_lt: {U32.is_lt(q0_u, 65536) == True{} : Bool},
  +hnlt0: {U32.is_lt(q0_u, fp_u) == False{} : Bool},
  +hfp_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u))),
  hask0: AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), io, most)) ->
  BootGranted.at(Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  (+k0, (+m1, (hk0, (+s3_0, (+s2_0, (+hcalm1, (_, (r5_1, (+hsz0_1, (+hsz1_1, (+hsz2_1, (_, (hbl_o2, hat1))))))))))))) = hask0
  +gs1 = Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io))
  +hsz0_1a : {W.Size(m1, 0) == Some{U32.mul(q0_u, 16384)} : Maybe<&2, U32>} = hsz0_1
  +hsz1_1a : {W.Size(m1, 1) == Some{0} : Maybe<&2, U32>} = hsz1_1
  +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
  +q0n = U32.to_nat(q0_u)
  +fq0 : {N.fits(Nms.n16(), q0n) == True{} : Bool} = u32.lt_most.fits16(q0_u, hq0_lt)
  +hle_fp_q0 : Li.Le(U32.to_nat(fp_u), q0n) = Q.le.nat(fp_u, q0_u, Oi.u32.lt_not_le(q0_u, fp_u, hnlt0))
  +hle_end : Li.Le(Fr.Frame.end(top), Q.times2(13n, q0n)) =
    K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, q0n), hfp_end,
      (%Fr.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, q0n));
       %Fr.mul.times2(13n, q0n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
       Fr.mul.le.l(U32.to_nat(fp_u), q0n, Q.times2(13n, 1n), hle_fp_q0)))
  +hroom1 : Fr.Room(m1, top) =
    Fr.room.pages(m1, top, q0n, (%Equal.sym(U32, U32.from_nat(q0n), q0_u, U321.back(q0_u)) : {W.Size(m1, 0) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz0_1a), fq0, hle_end, calm.frames(m1, top, two, e2, hcalm1))
  boot.granted.chain(5n, Nms.n36(), regs, n, top, two, at_turn, max, oks, c, k0, m0, m1, Sp.inputs(io), Sp.replies(io), most, hk0, s3_0, s2_0,
    boot.o2.ok(regs, Sure.Steps(k0, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), top, two, at_turn, max, oks, U32.mul(q0_u, 16384),
      Sp.Streams{gs1, Sp.inputs(io), Sp.replies(io)}, most, hq, hpl, hlen, hok, hgrants1, hmost_33, hmost_1, hmost_lt, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r5_1, hroom1, hbl_o2, hat1))

def boot.ok.branch(gt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +io: Sp.Streams, +most: U32, +hq: {Sure.is.none(Sp.replies(io)) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hgrants: {Sv.Spirv.grants(Sp.grants(io)) == True{} : Bool},
  +hmost_fp: {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  +hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  +egt1: {U32.is_lt(1, Lk.Frames.pages(U32.from_nat(top))) == gt1 : Bool},
  hbl: Bl.Block(Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(Lk.Frames.pages(U32.from_nat(top)), 1), Lk.Frames.pages(U32.from_nat(top)), Boot.o2.of(regs)), Boot.o2.of(regs))), n, m0, pc, kc),
  hat: Sp.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, io)) ->
  BootGranted.at(Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most):
  match gt1 egt1 hbl:
    case False{} egt1f hbl_o2:
      +fp_u = Lk.Frames.pages(U32.from_nat(top))
      +hfp_end = frames.pages.end(top, htop)
      +hfp_le1 : Li.Le(U32.to_nat(fp_u), 1n) = Q.le.nat(fp_u, 1, Oi.u32.lt_not_le(1, fp_u, egt1f))
      +hend1 : Li.Le(Fr.Frame.end(top), Q.times2(13n, 1n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, 1n), hfp_end,
          (%Fr.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, 1n));
           %Fr.mul.times2(13n, 1n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Fr.mul.le.l(U32.to_nat(fp_u), 1n, Q.times2(13n, 1n), hfp_le1)))
      +hroom0 : Fr.Room(m0, top) = Fr.room.pages(m0, top, 1n, hsz0, {==}, hend1, calm.frames(m0, top, two, e2, hcalm))
      boot.granted.weaken(Nms.n36(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most, {==},
        boot.o2.ok(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, 16384, io, most, hq,
          hpl, hlen, hok, hgrants, hmost_33, hmost_1, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, hroom0, hbl_o2, hat))
    case True{} egt1t hbl_ask0:
      +fp_u = Lk.Frames.pages(U32.from_nat(top))
      +hfp_end = frames.pages.end(top, htop)
      +req0 = U32.sub(fp_u, 1)
      +h1_le_fp : {U32.is_le(1, fp_u) == True{} : Bool} =
        u32.le.of.nat(1, fp_u, Li.le([U32.to_nat(fp_u)], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (K.lt.le(1n, U32.to_nat(fp_u), Q.lt.nat(1, fp_u, egt1t)), Unit{}), {==}))
      with.dup.block(BootGranted.at(Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most),
        Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0, hbl_ask0_a => hbl_ask0_b =>
          grants.split.cps(BootGranted.at(Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, Sp.inputs(io), Sp.replies(io), most), Sp.grants(io), hgrants, +g0k => +eg0 => +hgrants1 =>
            +q0_u = Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), 1, req0, most)
            +h1_le_q0 = grown.ge.old(Sv.Spirv.answer(Sp.grants(io)), 1, req0, most, hmost_1)
            +hq0_le_most = grown.le.most(Sv.Spirv.answer(Sp.grants(io)), 1, req0, most, hmost_1)
            +hq0_lt = Q.le.lt.trans(q0_u, most, 65536, hq0_le_most, hmost_lt)
            +hsz_le : {U32.is_le(16384, U32.mul(q0_u, 16384)) == True{} : Bool} = u32.mul.page.le(1, q0_u, h1_le_q0, hq0_lt)
            +e_sum_nat : {Nat.add(1n, U32.to_nat(req0)) == U32.to_nat(fp_u) : Nat} =
              (%Equal.sym(Nat, U32.to_nat(req0), Nat.sub(U32.to_nat(fp_u), 1n), Wp.u32.sub.to_nat(fp_u, 1, h1_le_fp)) : {Nat.add(1n, _) == U32.to_nat(fp_u) : Nat};
               K.le.sub(1n, U32.to_nat(fp_u), Q.le.nat(1, fp_u, h1_le_fp)))
            +e_sum_u32 : {U32.add(1, req0) == fp_u : U32} =
              Gr.eq([], [fp_u], Gr.G.a{Gr.G.k{1}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, Gr.G.v{0n}, {==})
            +hnlt0 : {U32.is_lt(q0_u, fp_u) == False{} : Bool} =
              (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(Sp.grants(io)), Some{g0k}, eg0) : {U32.is_lt(Sv.Spirv.grown(_, 1, req0, most), fp_u) == False{} : Bool};
               %e_sum_u32 : {U32.is_lt(Sv.Spirv.grown(Some{g0k}, 1, req0, most), _) == False{} : Bool};
               grown.ok(g0k, 1, req0, most, hmost_1,
                 (%Equal.sym(Nat, Nat.add(1n, U32.to_nat(req0)), U32.to_nat(fp_u), e_sum_nat) : Li.Le(_, U32.to_nat(most));
                  Q.le.nat(fp_u, most, hmost_fp))))
            +hstop0_raw : StopAt(n, m0, U32.add(pc, 76)) =
              (%boot.ask0.drop19(regs, req0, fp_u, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 76), kc2)>;
               block.drop(Nms.n19(), Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0_a))
            +estp0 : {U32.add(U32.add(pc, 4), 72) == U32.add(pc, 76) : U32} =
              Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{72}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{76}}, {==})
            +hstop0 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.o2.of(regs))), 1), 2n))) =
              (%Equal.sym(U32, Cd.Out.count(Boot.o2.of(regs)), 18, boot.o2.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
               %Equal.sym(U32, U32.add(U32.add(pc, 4), 72), U32.add(pc, 76), estp0) : StopAt(n, m0, _); hstop0_raw)
            +hask0 : AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), io, most) =
              (%hnlt0 : Bool.pick(Data, _, BootOom.of(8n, c, Sp.replies(io), most), AskOk(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), io, most));
               boot.pages.ask(c, n, m0, pc, kc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295,
                 0, req0, fp_u, 1, 16384, 16384, 0, 0, Boot.o2.of(regs), Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hq, hmost_lt, {==}, {==}, hsz0, hsz0, hsz1, hsz2, hsz_le, hcalm, r5, {==}, hstop0, hbl_ask0_b, hat))
            boot.ok.after0(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, fp_u, q0_u, io, most, hq,
              e2, hpl, hlen, hok, hgrants1, hmost_33, hmost_1, hmost_lt, hq0_lt, hnlt0, hfp_end, hask0)))

# LAW: when grants(grows) == True and frames_pages, Rt.Start.pages(), 1 <= most < 65536,
# Boot.out.of(regs, ...) never OOMs and reaches Fn.turn() with Sp.Inv and control word 5 == 0
def boot.ok(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hq: {Sure.is.none(qs) == True{} : Bool},
  +e2: {two == U32.from_nat(Nat.double(top)) : U32},
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hgrants: {Sv.Spirv.grants(gs0) == True{} : Bool},
  +hmost_fp: {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  +hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  hbl: Bl.Block(Out.xs(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, gs0, xs, qs)) ->
  BootGranted.at(Nms.n41(), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  boot.ok.branch(U32.is_lt(1, Lk.Frames.pages(U32.from_nat(top))), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, Sp.Streams{gs0, xs, qs}, most, hq,
    e2, hpl, hlen, hok, htop, hgrants, hmost_fp, hmost_33, hmost_1, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, {==},
    (%boot.out.of.eq(regs, Lk.Frames.pages(U32.from_nat(top))) : Bl.Block(Out.xs(_), n, m0, pc, kc); hbl), hat)

# End-to-end startup from Md.Start(EntryCode(2*top, linked), ...) to Fn.turn()
# ----------------------------------------------------------------------------

def boot.out.count.if(gt1: Bool, +regs: List<&2, Nt.Wd>, +fp_u: U32, +hlen: {Nv.Wds.length(regs) == 8n : Nat}) ->
  {Cd.Out.count(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs))) ==
   U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs))))) : U32}:
  match gt1:
    case True{}:
      +req0 = U32.sub(fp_u, 1)
      +c_lhs : {Cd.Out.count(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))) == 20 : U32} =
        Equal.trans(U32, Cd.Out.count(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), U32.inc(U32.inc(Cd.Out.count(Boot.o2.of(regs)))), 20,
          out.count.pages.ask(0, req0, fp_u, Boot.o2.of(regs)),
          Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), Cd.Out.count(Boot.o2.of(regs)), 18, boot.o2.count(regs, hlen)))
      +l_rhs : {List.length(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs)))) == Nms.n20() : Nat} =
        Equal.trans(Nat, List.length(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs)))),
          2n+List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))), Nms.n20(),
          Equal.cong(List<&2, Cd.Instr>, Nat, xs => List.length(&2, Cd.Instr, xs), Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))),
            Con{Cd.Instr{Ma.Op.host{}, Cd.Const(0, 0), Cd.Const(req0, 0), 0, Cd.Word32.k{4}},
              Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(fp_u, 0), 0, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.o2.of(regs))), 1), 2n)}},
                Out.xs(Boot.o2.of(regs))}},
            out.xs.pages.ask(0, req0, fp_u, Boot.o2.of(regs))),
          Equal.cong(Nat, Nat, k => 2n+k, List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))), Nms.n18(), boot.o2.len(regs, hlen)))
      Equal.trans(U32, Cd.Out.count(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), 20,
        U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))))),
        c_lhs, Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))))), 20,
          Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs)))), Nms.n20(), l_rhs)))
    case False{}:
      Equal.trans(U32, Cd.Out.count(Boot.o2.of(regs)), 18, U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)))),
        boot.o2.count(regs, hlen),
        Equal.sym(U32, U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)))), 18,
          Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))), Nms.n18(), boot.o2.len(regs, hlen))))

def boot.out.block.of(o: Cd.Out, +n: Re.Nums, +m: Mm.Buffers,
  ecnt: {Cd.Out.count(o) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(o))) : U32},
  hc: De.Code(De.Link.words(Re.Body.here(n, La.Body.ws(Cd.Out.body(Re.Out.here(n, o), Lk.Fn.boot(), 0n))), n, Nil{}), m, 5)) ->
  Sigma<&2, &2, U32, kc => Bl.Block(Out.xs(o), n, m, 6, kc)>:
  match o ecnt hc:
    case Cd.Out{+cnt, +t, +xs} ecnt0 hc0:
      +r = La.out.body.block(cnt, t, xs, Lk.Fn.boot(), 0n, n, m, 5, ecnt0, hc0)
      (U32.add(6, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)),
       K.p2.snd(F.At(m, 3, 5, 0), Bl.Block(xs, n, m, 6, U32.add(6, U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))), r))

def start.boot.ok.cont(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +m_r: Mm.Buffers, +s3_e: Bl.Same3(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
  +s2_e: Bf.SameBuf2(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hgrants: {Sv.Spirv.grants(grows) == True{} : Bool},
  +hmost_fp: {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0_r: {W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1_r: {W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2_r: {W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
  hcalm_r: Aw.Calm(m_r, U32.mul(2, U32.from_nat(top))), r5_r: Ov.Reads(m_r, 0, 5, 0),
  hat6: Aw.At(Sure.Step(Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most),
    m_r, 6, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{}),
  hbl_pair: Sigma<&2, &2, U32, kc_b => Bl.Block(Out.xs(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), n, m_r, 6, kc_b)>) ->
  BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  (+kc_b, hbl_b) = hbl_pair
  +two = U32.mul(2, U32.from_nat(top))
  +c0 = Md.Start(EntryCode(two, linked), rounds, grows, ins)
  boot.granted.weaken(Nms.n42(), Nms.n48(), regs, n, top, two, at_turn, max, oks, c0, Sv.Spirv.first(EntryCode(two, linked)), ins, Nil{}, most, {==},
    boot.granted.chain(1n, Nms.n41(), regs, n, top, two, at_turn, max, oks, c0, 1n, Sv.Spirv.first(EntryCode(two, linked)), m_r, ins, Nil{}, most, {==}, s3_e, s2_e,
      boot.ok(regs, Sure.Step(c0, most), n, m_r, 6, kc_b, top, two, at_turn, max, oks, grows, ins, Nil{}, most, {==},
        two.double(top), hpl, hlen, hok, htop, hgrants, hmost_fp, hmost_33, hmost_1, hmost_lt, hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, hbl_b, hat6)))

def start.boot.ok.in(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hgrants: {Sv.Spirv.grants(grows) == True{} : Bool},
  +hmost_fp: {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(Re.Body.here(n, La.Body.ws(Cd.Out.body(Re.Out.here(n, Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), Lk.Fn.boot(), 0n))), n, Nil{}), m, 5),
  he: Sigma<&2, &2, Mm.Buffers, m_r =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
      K.P2(Bf.SameBuf2(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
        K.P2(Aw.Calm(m_r, U32.mul(2, U32.from_nat(top))),
          K.P2(Ov.Reads(m_r, 0, 5, 0),
            K.P2({W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, m_r, 5),
                    Aw.At(Sure.Step(Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most),
                      m_r, 6, 64, U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{})))))))))>) ->
  BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  (+m_r, (+s3_e, (+s2_e, (hcalm_r, (r5_r, (hsz0_r, (hsz1_r, (hsz2_r, (hlinked, hat6_0))))))))) = he
  +two = U32.mul(2, U32.from_nat(top))
  +c0 = Md.Start(EntryCode(two, linked), rounds, grows, ins)
  +fp_u = Lk.Frames.pages(U32.from_nat(top))
  +hat6 : Aw.At(Sure.Step(c0, most), m_r, 6, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, grows, ins, Nil{}) =
    (%alt.start.eq(top, htop) : Aw.At(Sure.Step(c0, most), m_r, 6, 64, _, 0, two, 4294967295, grows, ins, Nil{}); hat6_0)
  start.boot.ok.cont(regs, top, n, at_turn, max, oks, linked, rounds, grows, ins, most, m_r, s3_e, s2_e, hpl, hlen, hok, htop, hgrants, hmost_fp, hmost_33, hmost_1, hmost_lt,
    hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, hat6,
    boot.out.block.of(Lk.Boot.out.of(regs, fp_u), n, m_r,
      (%Equal.sym(Cd.Out, Lk.Boot.out.of(regs, fp_u), Bool.pick(Cd.Out, U32.is_lt(1, fp_u), Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs)), boot.out.of.eq(regs, fp_u)) :
        {Cd.Out.count(_) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(_))) : U32};
       boot.out.count.if(U32.is_lt(1, fp_u), regs, fp_u, hlen)), hboot_code(m_r)(hlinked)))

# LAW: From Md.Start on EntryCode(2*top, linked) where boot body for regs sits at pc = 5,
# when grants(grows) == True and frames_pages, Rt.Start.pages(), 1 <= most < 65536,
# the machine enters Boot.out.of(regs, ...) at pc = 6, never OOMs, and reaches Fn.turn() within 48 steps.
def start.boot.ok(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hgrants: {Sv.Spirv.grants(grows) == True{} : Bool},
  +hmost_fp: {U32.is_le(Lk.Frames.pages(U32.from_nat(top)), most) == True{} : Bool},
  +hmost_33: {U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), most) == True{} : Bool},
  +hmost_1: {U32.is_le(1, most) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: {Nat.is_le(List.length(&2, U32, EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.to_nat(lim)) == True{} : Bool},
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(Re.Body.here(n, La.Body.ws(Cd.Out.body(Re.Out.here(n, Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), Lk.Fn.boot(), 0n))), n, Nil{}), m, 5)) ->
  BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  start.boot.ok.in(regs, top, n, at_turn, max, oks, linked, rounds, grows, ins, most, hpl, hlen, hok, htop, hgrants, hmost_fp, hmost_33, hmost_1, hmost_lt, hboot_code,
    start.entry(U32.mul(2, U32.from_nat(top)), linked, rounds, grows, ins, most, lim, hl, hlim))

def start.boot.run.cont(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +m_r: Mm.Buffers, +s3_e: Bl.Same3(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
  +s2_e: Bf.SameBuf2(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +hsz0_r: {W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1_r: {W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2_r: {W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
  hcalm_r: Aw.Calm(m_r, U32.mul(2, U32.from_nat(top))), r5_r: Ov.Reads(m_r, 0, 5, 0),
  hat6: Aw.At(Sure.Step(Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most),
    m_r, 6, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{}),
  hbl_pair: Sigma<&2, &2, U32, kc_b => Bl.Block(Out.xs(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), n, m_r, 6, kc_b)>) ->
  BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  (+kc_b, hbl_b) = hbl_pair
  +two = U32.mul(2, U32.from_nat(top))
  +c0 = Md.Start(EntryCode(two, linked), rounds, grows, ins)
  boot.either.weaken(Nms.n23(), Nms.n48(), Nms.n42(), Nms.n48(), regs, n, top, two, at_turn, max, oks, c0, Sv.Spirv.first(EntryCode(two, linked)), ins, Nil{}, most, {==}, {==},
    boot.either.chain(1n, Nms.n22(), Nms.n41(), regs, n, top, two, at_turn, max, oks, c0, 1n, Sv.Spirv.first(EntryCode(two, linked)), m_r, ins, Nil{}, most, {==}, s3_e, s2_e,
      boot.run(regs, Sure.Step(c0, most), n, m_r, 6, kc_b, top, two, at_turn, max, oks, grows, ins, Nil{}, most, {==},
        two.double(top), hpl, hlen, hok, htop, hmost_lt, hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, hbl_b, hat6)))

def start.boot.run.in(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(Re.Body.here(n, La.Body.ws(Cd.Out.body(Re.Out.here(n, Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), Lk.Fn.boot(), 0n))), n, Nil{}), m, 5),
  he: Sigma<&2, &2, Mm.Buffers, m_r =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
      K.P2(Bf.SameBuf2(Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), m_r),
        K.P2(Aw.Calm(m_r, U32.mul(2, U32.from_nat(top))),
          K.P2(Ov.Reads(m_r, 0, 5, 0),
            K.P2({W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, m_r, 5),
                    Aw.At(Sure.Step(Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins), most),
                      m_r, 6, 64, U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{})))))))))>) ->
  BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  (+m_r, (+s3_e, (+s2_e, (hcalm_r, (r5_r, (hsz0_r, (hsz1_r, (hsz2_r, (hlinked, hat6_0))))))))) = he
  +two = U32.mul(2, U32.from_nat(top))
  +c0 = Md.Start(EntryCode(two, linked), rounds, grows, ins)
  +fp_u = Lk.Frames.pages(U32.from_nat(top))
  +hat6 : Aw.At(Sure.Step(c0, most), m_r, 6, 64, U32.from_nat(Fr.Alt(0n, top, False{})), 0, two, 4294967295, grows, ins, Nil{}) =
    (%alt.start.eq(top, htop) : Aw.At(Sure.Step(c0, most), m_r, 6, 64, _, 0, two, 4294967295, grows, ins, Nil{}); hat6_0)
  start.boot.run.cont(regs, top, n, at_turn, max, oks, linked, rounds, grows, ins, most, m_r, s3_e, s2_e, hpl, hlen, hok, htop, hmost_lt,
    hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, hat6,
    boot.out.block.of(Lk.Boot.out.of(regs, fp_u), n, m_r,
      (%Equal.sym(Cd.Out, Lk.Boot.out.of(regs, fp_u), Bool.pick(Cd.Out, U32.is_lt(1, fp_u), Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs)), boot.out.of.eq(regs, fp_u)) :
        {Cd.Out.count(_) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(_))) : U32};
       boot.out.count.if(U32.is_lt(1, fp_u), regs, fp_u, hlen)), hboot_code(m_r)(hlinked)))

# LAW: From Md.Start on EntryCode(2*top, linked) where boot body for regs sits at pc = 5,
# for any driver with most < 65536, within 48 steps the machine either OOMs or reaches Fn.turn() with Sp.Inv.
def start.boot.run(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +rounds: List<&2, Sv.Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Turned(n, at_turn),
  +hlen: {Nv.Wds.length(regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: {N.fits(Nms.n24(), top) == True{} : Bool},
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: {Nat.is_le(List.length(&2, U32, EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.to_nat(lim)) == True{} : Bool},
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(Re.Body.here(n, La.Body.ws(Cd.Out.body(Re.Out.here(n, Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top)))), Lk.Fn.boot(), 0n))), n, Nil{}), m, 5)) ->
  BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode(U32.mul(2, U32.from_nat(top)), linked), rounds, grows, ins),
    Sv.Spirv.first(EntryCode(U32.mul(2, U32.from_nat(top)), linked)), ins, Nil{}, most):
  start.boot.run.in(regs, top, n, at_turn, max, oks, linked, rounds, grows, ins, most, hpl, hlen, hok, htop, hmost_lt, hboot_code,
    start.entry(U32.mul(2, U32.from_nat(top)), linked, rounds, grows, ins, most, lim, hl, hlim))
