import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as Tp
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Select/proofs/start.bend as Ss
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
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./writes.bend as Wr
import ./layout.bend as La
import ./host_step.bend as Hs
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/f32.bend as Zf32
import ./prog_ok.bend as Sprog_o
import ../../Machine/proofs/floats/add.bend as Sadd
import ./exp.bend as Sexp
import ./control.bend as Scontro
import ./terms.bend as Te
import ../../../../Solver/Core/proofs/terms.bend as Te2
import ../../Machine/proofs/terms.bend as Te3
import ../../Build/proofs/terms.bend as Te4
import ../../../Runtime/proofs/terms.bend as Te5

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


def to_nat.of2(req: U32, ex: Nat) -> Nat:
  U32.to_nat(U32.add(req, U32.from_nat(ex)))

def tree.set(rest: List<&2, U32>, +k: Nat, t: Tr.Tree<Word(32n)>, w: Word(32n)) -> Tr.Tree<Word(32n)>:
  Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(32n), t, U32.from_nat(k), w))

def words.k(b: U32, n: Re.Nums) -> List<&2, U32>:
  De.Link.words([Cd.Word32.k{b}, Cd.Word32.k{0}], n, Nil{})

def from_nat.of2(top: Nat) -> U32:
  U32.from_nat(Fr.Alt(0n, top, False{}))

def least.le.r(a: Nat, b: Nat) -> Li.Le(Sv.Spirv.least(a, b), b):
  match a b:
    case 0n b0:
      K.le.add(0n, b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      least.le.r(p, q)

def u32.sub.to(+a: U32, +b: U32, +hle: K.Yes(U32.is_le(b, a))) ->
  {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +hnat = Q.le.nat(b, a, hle)
  +hd = Nat.sub(na, nb)
  +hfd : K.Yes(N.fits(32n, hd)) =
    N.fits.le(32n, hd, na,
      (%K.le.sub(nb, na, hnat) : Li.Le(hd, _);
       Li.le([nb, hd], [], Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==})), Dou.fits.u32(a))
  +es : {U32.sub(a, b) == Gr.U(hd) : U32} =
    (%Equal.sym(U32, a, Gr.U(na), Dv.U32.nat(a)) : {U32.sub(_, b) == Gr.U(hd) : U32};
     %Equal.sym(U32, b, Gr.U(nb), Dv.U32.nat(b)) : {U32.sub(Gr.U(na), _) == Gr.U(hd) : U32};
     %K.le.sub(nb, na, hnat) : {U32.sub(Gr.U(_), Gr.U(nb)) == Gr.U(hd) : U32};
     Gr.eq([nb, hd], [], Gr.G.s{Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}, Gr.G.n{Li.V{0n}}}, Gr.G.n{Li.V{1n}}, {==}))
  %Nu.to(hd, hfd) : {U32.to_nat(U32.sub(a, b)) == _ : Nat}
  %es : {U32.to_nat(U32.sub(a, b)) == U32.to_nat(_) : Nat}
  {==}

def u32.add.to(+a: U32, +b: U32, +hfit: K.Yes(N.fits(32n, Te2.add.of2(a, b)))) ->
  {U32.to_nat(U32.add(a, b)) == Te2.add.of2(a, b) : Nat}:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  -t1 = Gr.U(Nat.add(na, nb))
  +ea : {U32.add(a, b) == t1 : U32} =
    (%Equal.sym(U32, a, Gr.U(na), Dv.U32.nat(a)) : {U32.add(_, b) == t1 : U32};
     %Equal.sym(U32, b, Gr.U(nb), Dv.U32.nat(b)) : {U32.add(Gr.U(na), _) == t1 : U32};
     Equal.sym(U32, t1, U32.add(Gr.U(na), Gr.U(nb)), Gr.nat(na, nb)))
  %Nu.to(Nat.add(na, nb), hfit) : {U32.to_nat(U32.add(a, b)) == _ : Nat}
  %ea : {U32.to_nat(U32.add(a, b)) == U32.to_nat(_) : Nat}
  {==}

def u32.le.of.nat(+a: U32, +b: U32, h: Li.Le(U32.to_nat(a), U32.to_nat(b))) -> K.Yes(U32.is_le(a, b)):
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), Na.le.to(a, b)) : K.Yes(_)
  h

def u32.lt.false.le(+x: U32, +y: U32, h: K.No(U32.is_lt(x, y))) -> K.Yes(U32.is_le(y, x)):
  -t1 = Nat.is_lt(U32.to_nat(x), U32.to_nat(y))
  +hnf : K.No(t1) = Equal.trans(Bool, t1, U32.is_lt(x, y), False{}, Equal.sym(Bool, U32.is_lt(x, y), t1, Na.lt.to(x, y)), (%h : {U32.is_lt(x, y) == _ : Bool}; {==}))
  u32.le.of.nat(y, x, Sprog_o.nat.not.lt.le(U32.to_nat(x), U32.to_nat(y), hnf))

def u32.lt_most.fits16(+x: U32, h: K.Yes(U32.is_lt(x, 65536))) -> K.Yes(N.fits(16n, U32.to_nat(x))):
  Wr.lt.fits.of(16n, U32.to_nat(x),
    K.lt.le(U32.to_nat(x), Q.times2(16n, 1n),
      (%{(%Equal.sym(U32, 65536, O.Left(1, 16n), {==}) : {U32.to_nat(_) == Q.times2(16n, 1n) : Nat}; (+e : {O.Left(Gr.U(1n), 16n) == Gr.U(Q.times2(16n, 1n)) : U32} = Nu.left(16n, 1n); +fw : K.Yes(N.fits(Nat.add(16n, 1n), Q.times2(16n, 1n))) = Dou.fits.times2(16n, 1n, 1n, {==}); +f32 : K.Yes(N.fits(32n, Q.times2(16n, 1n))) = Nu.small(Nat.add(16n, 1n), Q.times2(16n, 1n), {==}, fw); %Equal.sym(U32, O.Left(Gr.U(1n), 16n), Gr.U(Q.times2(16n, 1n)), e) : {U32.to_nat(_) == Q.times2(16n, 1n) : Nat}; Nu.to(Q.times2(16n, 1n), f32))) : {U32.to_nat(65536) == Q.times2(16n, 1n) : Nat}} : K.Yes(Nat.is_lt(U32.to_nat(x), _)); Q.lt.nat(x, 65536, h))))

def u32.mul.page.le(+a: U32, +b: U32, +hle: K.Yes(U32.is_le(a, b)), +hb: K.Yes(U32.is_lt(b, 65536))) ->
  K.Yes(U32.is_le(U32.mul(a, 16384), U32.mul(b, 16384))):
  +na = U32.to_nat(a)
  -t1 = Gr.U(Q.times2(14n, na))
  +nb = U32.to_nat(b)
  -t2 = Gr.U(Q.times2(14n, nb))
  +hnab = Q.le.nat(a, b, hle)
  +hfb : K.Yes(N.fits(16n, nb)) = u32.lt_most.fits16(b, hb)
  +hfa : K.Yes(N.fits(16n, na)) = N.fits.le(16n, na, nb, hnab, hfb)
  +ea : {U32.mul(a, 16384) == t1 : U32} =
    (%U321.back(a) : {U32.mul(_, 16384) == t1 : U32}; Fr.u32.mul.page(na, hfa))
  +eb : {U32.mul(b, 16384) == t2 : U32} =
    (%U321.back(b) : {U32.mul(_, 16384) == t2 : U32}; Fr.u32.mul.page(nb, hfb))
  +f30b = Dou.fits.times2(14n, 16n, nb, hfb)
  +f30a = Dou.fits.times2(14n, 16n, na, hfa)
  +hle14 : Li.Le(Q.times2(14n, na), Q.times2(14n, nb)) =
    (%Dou.mul.times2(14n, na) : Li.Le(_, Q.times2(14n, nb));
     %Dou.mul.times2(14n, nb) : Li.Le(Nat.mul(na, Q.times2(14n, 1n)), _);
     Li.le.mul(na, nb, Q.times2(14n, 1n), hnab))
  +ecmp = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(t1, t2), Nat.cmp(Q.times2(14n, na), Q.times2(14n, nb)),
    Nu.cmp(Q.times2(14n, na), Q.times2(14n, nb), Nu.small(30n, Q.times2(14n, na), {==}, f30a), Nu.small(30n, Q.times2(14n, nb), {==}, f30b)))
  %Equal.sym(U32, U32.mul(a, 16384), t1, ea) : K.Yes(U32.is_le(_, U32.mul(b, 16384)))
  %Equal.sym(U32, U32.mul(b, 16384), t2, eb) : K.Yes(U32.is_le(t1, _))
  %hle14 : {U32.is_le(t1, t2) == _ : Bool}
  ecmp

# LAW: Spirv.grown always returns a value in [old, most] whenever old <= most
def grown.bounds(x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: K.Yes(U32.is_le(old, most))) ->
  K.P2(K.Yes(U32.is_le(old, Sv.Spirv.grown(x, old, req, most))),
    K.Yes(U32.is_le(Sv.Spirv.grown(x, old, req, most), most))):
  match x:
    case None{}:
      (U321.le.same(old), hold)
    case Some{+k}:
      -t1 = U32.add(old, U32.add(req, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), req))))))
      -t3 = Bool.pick(U32, U32.is_lt(U32.sub(most, old), req), old, t1)
      %Equal.sym(Bool, U32.is_le(old, most), True{}, hold) :
        K.P2(K.Yes(U32.is_le(old, Bool.pick(U32, _, t3, old))),
          K.Yes(U32.is_le(Bool.pick(U32, _, t3, old), most)))
      {\{True: _ => (U321.le.same(old), hold); \{False: ef => (+room = U32.sub(most, old); +hreq_room = u32.lt.false.le(room, req, ef); +er = u32.sub.to(most, old, hold); +ed = u32.sub.to(room, req, hreq_room); +ex = Sv.Spirv.least(k, U32.to_nat(U32.sub(room, req))); -t5 = Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex)); -t4 = U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex)))); -t2 = U32.to_nat(U32.from_nat(ex)); +hle_ex = least.le.r(k, U32.to_nat(U32.sub(room, req))); +hfit_ex = N.fits.le(32n, ex, U32.to_nat(U32.sub(room, req)), hle_ex, Dou.fits.u32(U32.sub(room, req))); +eex : {t2 == ex : Nat} = U321.to.from(ex, hfit_ex); +hsum1_le : Li.Le(Nat.add(U32.to_nat(req), ex), U32.to_nat(room)) = (%K.le.sub(U32.to_nat(req), U32.to_nat(room), Q.le.nat(req, room, hreq_room)) : Li.Le(Nat.add(U32.to_nat(req), ex), _); Li.le([U32.to_nat(req), ex, Nat.sub(U32.to_nat(room), U32.to_nat(req))], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{2n}}, ((%ed : Li.Le(ex, _); hle_ex), {==}))); +hfit1 : K.Yes(N.fits(32n, Nat.add(U32.to_nat(req), t2))) = (%Equal.sym(Nat, t2, ex, eex) : K.Yes(N.fits(32n, Nat.add(U32.to_nat(req), _))); N.fits.le(32n, Nat.add(U32.to_nat(req), ex), U32.to_nat(room), hsum1_le, Dou.fits.u32(room))); +es1 : {to_nat.of2(req, ex) == Nat.add(U32.to_nat(req), ex) : Nat} = Equal.trans(Nat, to_nat.of2(req, ex), Nat.add(U32.to_nat(req), t2), Nat.add(U32.to_nat(req), ex), u32.add.to(req, U32.from_nat(ex), hfit1), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(req), z), t2, ex, eex)); +hsum2_le : Li.Le(Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), U32.to_nat(most)) = (%Equal.sym(Nat, to_nat.of2(req, ex), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Nat.add(U32.to_nat(old), _), U32.to_nat(most)); %K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, hold)) : Li.Le(t5, _); %er : Li.Le(t5, Nat.add(U32.to_nat(old), _)); Li.le([U32.to_nat(old), Nat.add(U32.to_nat(req), ex), U32.to_nat(room)], [Li.F{Li.V{1n}, Li.V{2n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{0n}, Li.V{2n}}, (hsum1_le, {==}))); +hfit2 = N.fits.le(32n, Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), U32.to_nat(most), hsum2_le, Dou.fits.u32(most)); +es2 = u32.add.to(old, U32.add(req, U32.from_nat(ex)), hfit2); (u32.le.of.nat(old, U32.add(old, U32.add(req, U32.from_nat(ex))), (%Equal.sym(Nat, t4, Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), es2) : Li.Le(U32.to_nat(old), _); Li.le([U32.to_nat(old), to_nat.of2(req, ex)], [], Li.V{0n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}))), u32.le.of.nat(U32.add(old, U32.add(req, U32.from_nat(ex))), most, (%Equal.sym(Nat, t4, Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), es2) : Li.Le(_, U32.to_nat(most)); hsum2_le)))); \{}}} : @b2: Bool -> @+eb2: {U32.is_lt(U32.sub(most, old), req) == b2 : Bool} -> K.P2(K.Yes(U32.is_le(old, Bool.pick(U32, b2, old, t1))), K.Yes(U32.is_le(Bool.pick(U32, b2, old, t1), most)))}(U32.is_lt(U32.sub(most, old), req), {==})

def grown.ge.old(+x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: K.Yes(U32.is_le(old, most))) ->
  K.Yes(U32.is_le(old, Sv.Spirv.grown(x, old, req, most))):
  K.p2.fst(K.Yes(U32.is_le(old, Sv.Spirv.grown(x, old, req, most))),
    K.Yes(U32.is_le(Sv.Spirv.grown(x, old, req, most), most)),
    grown.bounds(x, old, req, most, hold))

def grown.le.most(+x: Maybe<&2, Nat>, +old: U32, +req: U32, +most: U32,
  +hold: K.Yes(U32.is_le(old, most))) ->
  K.Yes(U32.is_le(Sv.Spirv.grown(x, old, req, most), most)):
  K.p2.snd(K.Yes(U32.is_le(old, Sv.Spirv.grown(x, old, req, most))),
    K.Yes(U32.is_le(Sv.Spirv.grown(x, old, req, most), most)),
    grown.bounds(x, old, req, most, hold))

# LAW: when grants(gs) == True, Spirv.answer(gs) is Some and grants(rest(gs)) == True (CPS)
def grants.split.cps(-R: Type, gs: List<&2, Maybe<&2, Nat>>, h: K.Yes(Sv.Spirv.grants(gs)),
  go: @+k: Nat -> {Sv.Spirv.answer(gs) == Some{k} : Maybe<&2, Nat>} -> K.Yes(Sv.Spirv.grants(Te.rest.of2(gs))) -> R) -> R:
  match gs h go:
    case Nil{} _ g0:
      g0(0n)({==})({==})
    case Con{None{}, _} hf _:
      K.ff(R, hf)
    case Con{Some{+k}, _} ht g0:
      g0(k)({==})(ht)

# LAW: when answer is Some{k} and old + req <= most (without U32 overflow), grown >= old + req
def grown.ok(+k: Nat, +old: U32, +req: U32, +most: U32,
  +hold: K.Yes(U32.is_le(old, most)),
  +htot: Li.Le(Te2.add.of2(old, req), U32.to_nat(most))) ->
  K.No(U32.is_lt(Sv.Spirv.grown(Some{k}, old, req, most), U32.add(old, req))):
  +t2: Li.E = Li.P{Li.V{0n}, Li.V{1n}}
  +t1 = K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, hold))
  +room = U32.sub(most, old)
  +er = u32.sub.to(most, old, hold)
  +hsub = t1
  +hreq_room_nat : Li.Le(U32.to_nat(req), U32.to_nat(room)) =
    (%Equal.sym(Nat, U32.to_nat(room), Nat.sub(U32.to_nat(most), U32.to_nat(old)), er) : Li.Le(U32.to_nat(req), _);
     Li.le([U32.to_nat(old), U32.to_nat(req), Nat.sub(U32.to_nat(most), U32.to_nat(old))], [Li.F{t2, Li.P{Li.V{0n}, Li.V{2n}}}], Li.V{1n}, Li.V{2n}, ((%Equal.sym(Nat, Nat.add(U32.to_nat(old), Nat.sub(U32.to_nat(most), U32.to_nat(old))), U32.to_nat(most), hsub) : Li.Le(Te2.add.of2(old, req), _); htot), {==})))
  +hreq_room = u32.le.of.nat(req, room, hreq_room_nat)
  +hnlt : K.No(U32.is_lt(room, req)) = Q.le.not(req, room, hreq_room)
  +ed = u32.sub.to(room, req, hreq_room)
  +ex = Sv.Spirv.least(k, U32.to_nat(U32.sub(room, req)))
  -t4 = Nat.add(U32.to_nat(old), Nat.add(U32.to_nat(req), ex))
  -t3 = U32.to_nat(U32.add(old, U32.add(req, U32.from_nat(ex))))
  +hle_ex = least.le.r(k, U32.to_nat(U32.sub(room, req)))
  +hfit_ex = N.fits.le(32n, ex, U32.to_nat(U32.sub(room, req)), hle_ex, Dou.fits.u32(U32.sub(room, req)))
  +eex = U321.to.from(ex, hfit_ex)
  +hsum1_le : Li.Le(Nat.add(U32.to_nat(req), ex), U32.to_nat(room)) =
    (%K.le.sub(U32.to_nat(req), U32.to_nat(room), hreq_room_nat) : Li.Le(Nat.add(U32.to_nat(req), ex), _);
     Li.le([U32.to_nat(req), ex, Nat.sub(U32.to_nat(room), U32.to_nat(req))], [Li.F{Li.V{1n}, Li.V{2n}}], t2, Li.P{Li.V{0n}, Li.V{2n}}, ((%ed : Li.Le(ex, _); hle_ex), {==})))
  +hfit1 : K.Yes(N.fits(32n, Nat.add(U32.to_nat(req), U32.to_nat(U32.from_nat(ex))))) =
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(ex)), ex, eex) : K.Yes(N.fits(32n, Nat.add(U32.to_nat(req), _)));
     N.fits.le(32n, Nat.add(U32.to_nat(req), ex), U32.to_nat(room), hsum1_le, Dou.fits.u32(room)))
  +es1 : {to_nat.of2(req, ex) == Nat.add(U32.to_nat(req), ex) : Nat} =
    %eex : {to_nat.of2(req, ex) == Nat.add(U32.to_nat(req), _) : Nat}
    u32.add.to(req, U32.from_nat(ex), hfit1)
  +hsum2_le : Li.Le(Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), U32.to_nat(most)) =
    (%Equal.sym(Nat, to_nat.of2(req, ex), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Nat.add(U32.to_nat(old), _), U32.to_nat(most));
     %t1 : Li.Le(t4, _);
     %er : Li.Le(t4, Nat.add(U32.to_nat(old), _));
     Li.le([U32.to_nat(old), Nat.add(U32.to_nat(req), ex), U32.to_nat(room)], [Li.F{Li.V{1n}, Li.V{2n}}], t2, Li.P{Li.V{0n}, Li.V{2n}}, (hsum1_le, {==})))
  +hfit2 = N.fits.le(32n, Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), U32.to_nat(most), hsum2_le, Dou.fits.u32(most))
  +es2 = u32.add.to(old, U32.add(req, U32.from_nat(ex)), hfit2)
  +hfit_or = N.fits.le(32n, Te2.add.of2(old, req), U32.to_nat(most), htot, Dou.fits.u32(most))
  +esor = u32.add.to(old, req, hfit_or)
  +hle_res : K.Yes(U32.is_le(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex))))) =
    u32.le.of.nat(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex))),
      (%Equal.sym(Nat, U32.to_nat(U32.add(old, req)), Te2.add.of2(old, req), esor) : Li.Le(_, t3);
       %Equal.sym(Nat, t3, Nat.add(U32.to_nat(old), to_nat.of2(req, ex)), es2) : Li.Le(Te2.add.of2(old, req), _);
       %Equal.sym(Nat, to_nat.of2(req, ex), Nat.add(U32.to_nat(req), ex), es1) : Li.Le(Te2.add.of2(old, req), Nat.add(U32.to_nat(old), _));
       Li.le([U32.to_nat(old), U32.to_nat(req), ex], [], t2, Li.p.V(), {==})))
  %Equal.sym(Bool, U32.is_le(old, most), True{}, hold) :
    K.No(U32.is_lt(Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(room, req), old, U32.add(old, U32.add(req, U32.from_nat(ex)))), old), U32.add(old, req)))
  %Equal.sym(Bool, U32.is_lt(room, req), False{}, hnlt) : K.No(U32.is_lt(Bool.pick(U32, _, old, U32.add(old, U32.add(req, U32.from_nat(ex)))), U32.add(old, req)))
  Q.le.not(U32.add(old, req), U32.add(old, U32.add(req, U32.from_nat(ex))), hle_res)

def mul32.dbl(top: Nat) -> {Nat.mul(32n, top) == Nat.mul(16n, Nat.double(top)) : Nat}:
  match top:
    case 0n:
      {==}
    case 1n++p:
      -t2 = Nat.add(32n, Nat.mul(32n, p))
      -t1 = Nat.add(32n, Nat.mul(16n, Nat.double(p)))
      +e1 : {Nat.mul(16n, 2n+Nat.double(p)) == t1 : Nat} =
        (%Li.mul.flip(2n+Nat.double(p), 16n) : {_ == t1 : Nat};
         %Li.mul.flip(Nat.double(p), 16n) : {Nat.add(16n, Nat.add(16n, Nat.mul(Nat.double(p), 16n))) == Nat.add(32n, _) : Nat};
         {==})
      %Equal.sym(Nat, Nat.mul(16n, 2n+Nat.double(p)), t1, e1) : {Nat.mul(32n, 1n+p) == _ : Nat}
      +e2 : {Nat.mul(32n, 1n+p) == t2 : Nat} =
        (%Li.mul.flip(1n+p, 32n) : {_ == t2 : Nat};
         %Li.mul.flip(p, 32n) : {Nat.add(32n, Nat.mul(p, 32n)) == Nat.add(32n, _) : Nat}; {==})
      %Equal.sym(Nat, Nat.mul(32n, 1n+p), t2, e2) : {_ == t1 : Nat}
      %mul32.dbl(p) : {t2 == Nat.add(32n, _) : Nat}
      {==}

def shrn.comm(k: Nat, w: Word(32n)) -> {Word.shr(32n, Sd.Word.shr_by(32n, k, w)) == Sd.Word.shr_by(32n, 1n+k, w) : Word(32n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shrn.comm(p, Word.shr(32n, w))

def u32.shrn.eq(k: Nat, +x: U32) -> {U32.shrn(x, k) == O.Right(x, k) : U32}:
  match k:
    case 0n:
      match x:
        case U32{_}:
          {==}
    case 1n++p:
      %Equal.sym(U32, U32.shrn(x, p), O.Right(x, p), u32.shrn.eq(p, x)) : {U32.shr(_) == O.Right(x, 1n+p) : U32}
      {\{U32: +w => (%shrn.comm(p, w) : {U32{Word.shr(32n, Sd.Word.shr_by(32n, p, w))} == U32{_} : U32}; {==}); \{}} : @x2: U32 -> {U32.shr(O.Right(x2, p)) == O.Right(x2, 1n+p) : U32}}(x)

# LAW: when top fits in 24 bits, Frame.end(top) <= 8192 * Frames.pages(top)
def frames.pages.end(+top: Nat, +ht: K.Yes(N.fits(24n, top))) ->
  Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(Te.pages.of2(top)))):
  -t3 = U32.add(63, U32.mul(32, U32.from_nat(top)))
  -t2 = U32.to_nat(Te.pages.of2(top))
  +m32 = Nat.mul(32n, top)
  +em32 : {Nat.mul(top, 32n) == Q.times2(5n, top) : Nat} = Dou.mul.times2(5n, top)
  +f29m : K.Yes(N.fits(29n, m32)) =
    (%Li.mul.flip(top, 32n) : K.Yes(N.fits(29n, _));
     %Equal.sym(Nat, Nat.mul(top, 32n), Q.times2(5n, top), em32) : K.Yes(N.fits(29n, _));
     Dou.fits.times2(5n, 24n, top, ht))
  +k = Nat.add(63n, m32)
  -t5 = Gr.U(Q.halved(13n, k))
  -t4 = U32.shrn(Gr.U(k), 13n)
  -t1 = U32.from_nat(1n+Q.halved(13n, k))
  +hfk : K.Yes(N.fits(30n, k)) = Su.fits.sum(63n, m32, 29n, {==}, f29m)
  +f32k = Nu.small(30n, k, {==}, hfk)
  +ek_u32 : {t3 == Gr.U(k) : U32} =
    (%Equal.sym(U32, U32.mul(U32.from_nat(32n), U32.from_nat(top)), Gr.U(m32), Wr.u32.mul.nat(32n, top, {==})) :
      {U32.add(63, _) == Gr.U(k) : U32};
     Equal.sym(U32, Gr.U(k), U32.add(Gr.U(63n), Gr.U(m32)), Gr.nat(63n, m32)))
  +hsh : {t4 == t5 : U32} =
    %Nu.right(13n, k, f32k) : {t4 == _ : U32}
    u32.shrn.eq(13n, Gr.U(k))
  +hfp : {Te.pages.of2(top) == t1 : U32} =
    (%Equal.sym(U32, t3, Gr.U(k), ek_u32) : {U32.inc(U32.shrn(_, 13n)) == t1 : U32};
     %Equal.sym(U32, t4, t5, hsh) : {U32.inc(_) == t1 : U32};
     %Equal.sym(U32, t1, Gr.U(1n+Q.halved(13n, k)), N.u32.from(1n+Q.halved(13n, k))) : {U32.inc(t5) == _ : U32}; {==})
  +f30h : K.Yes(N.fits(30n, Q.halved(13n, k))) =
    N.fits.le(30n, Q.halved(13n, k), k, Dou.halved.le(13n, k), hfk)
  +f32h1 : K.Yes(N.fits(32n, 1n+Q.halved(13n, k))) =
    Nu.small(31n, 1n+Q.halved(13n, k), {==}, Su.fits.sum(1n, Q.halved(13n, k), 30n, {==}, f30h))
  +efp_nat : {t2 == 1n+Q.halved(13n, k) : Nat} =
    %U321.to.from(1n+Q.halved(13n, k), f32h1) : {t2 == _ : Nat}
    %hfp : {t2 == U32.to_nat(_) : Nat}
    {==}
  %Equal.sym(Nat, t2, 1n+Q.halved(13n, k), efp_nat) : Li.Le(Fr.Frame.end(top), Q.times2(13n, _))
  %mul32.dbl(top) : Li.Le(Nat.add(64n, _), Q.times2(13n, 1n+Q.halved(13n, k)))
  Sadd.halved.upper(13n, k)

# LAW: 64 + ((2 * top) >> 1) == Fr.Alt(0n, top, False{}) when top fits in 24 bits
def alt.start.eq(+top: Nat, +ht: K.Yes(N.fits(24n, top))) ->
  {U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)) == from_nat.of2(top) : U32}:
  -t2 = Gr.U(Nat.double(top))
  -t1 = U32.mul(2, U32.from_nat(top))
  +emul : {t1 == t2 : U32} =
    (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : {t1 == Gr.U(_) : U32};
     (%K.add.zero(top) : {U32.mul(U32.from_nat(2n), U32.from_nat(top)) == Gr.U(Nat.add(top, _)) : U32}; Wr.u32.mul.nat(2n, top, {==})))
  +f31t : K.Yes(N.fits(31n, top)) = N.fits.more(24n, 7n, top, ht)
  +er : {O.Right(t1, 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, t1, t2, emul) : {O.Right(_, 1n) == Gr.U(top) : U32};
     (%Dou.half.double(top) : {O.Right(t2, 1n) == Gr.U(_) : U32}; Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, f31t))))
  %Equal.sym(U32, O.Right(t1, 1n), Gr.U(top), er) : {U32.add(64, _) == U32.from_nat(Nat.add(64n, top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(64n, top)), Gr.U(Nat.add(64n, top)), N.u32.from(Nat.add(64n, top))) : {U32.add(64, Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(64n, top)), U32.add(Gr.U(64n), Gr.U(top)), Gr.nat(64n, top))

# Re.Ok for Rp.Start.regs() (zero unary blowup)
# ---------------------------------------------

def u32.fits.add(+a: U32, +b: U32, +hge: K.Yes(U32.is_ge(U32.add(a, b), b))) ->
  K.Yes(N.fits(32n, Te2.add.of2(a, b))):
  -t1 = Bool.not(N.fits(32n, Te2.add.of2(a, b)))
  +e1 : K.Yes(Bool.not(H.carry(a, b))) =
    %Su.over(a, b) : {_ == True{} : Bool}
    hge
  +e2 : {H.carry(a, b) == t1 : Bool} =
    (%U321.back(a) : {H.carry(_, b) == t1 : Bool};
     %U321.back(b) : {H.carry(U32.from_nat(U32.to_nat(a)), _) == t1 : Bool};
     Su.carry(U32.to_nat(a), U32.to_nat(b), Dou.fits.u32(a), Dou.fits.u32(b)))
  +e3 : K.Yes(Bool.not(t1)) =
    (%e2 : K.Yes(Bool.not(_)); e1)
  %Su.not.not(N.fits(32n, Te2.add.of2(a, b))) : {_ == True{} : Bool}
  e3

def adr.ok(+n: Re.Nums, +k: Nat, +h: K.Yes(N.fits(32n, k))) -> Re.Ok(n, Nt.Wd.adr{k}):
  (%Equal.sym(Bool, Nt.Nat.fits(k), N.fits(32n, k), Zlimits.fits.eq(k)) : {Nt.Op.fit(_, Nt.Wd.adr{k}) == Some{Nt.Wd.adr{k}} : Maybe<&2, Nt.Wd>};
   %Equal.sym(Bool, N.fits(32n, k), True{}, h) : {Nt.Op.fit(_, Nt.Wd.adr{k}) == Some{Nt.Wd.adr{k}} : Maybe<&2, Nt.Wd>};
   {==}, Unit{})

def word.fits(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), h: {Sd.Word.high(k, m, w) == Word.zero(m) : Word(m)}) ->
  K.Yes(N.fits(k, N.to(Nat.add(k, m), w))):
  +lo = Sd.Word.low(k, m, w)
  +ew : {w == Sd.Word.pad(k, m, lo) : Word(Nat.add(k, m))} =
    %Equal.sym(Word(Nat.add(k, m)), Sd.Word.pad(k, m, lo), Sd.Word.cat(k, m, lo, Word.zero(m)), Wd.pad.cat(k, m, lo)) : {w == _ : Word(Nat.add(k, m))}
    %Wd.cat.eta(k, m, w) : {_ == Sd.Word.cat(k, m, lo, Word.zero(m)) : Word(Nat.add(k, m))}
    %h : {Sd.Word.cat(k, m, lo, Sd.Word.high(k, m, w)) == Sd.Word.cat(k, m, lo, _) : Word(Nat.add(k, m))}
    {==}
  +et : {N.to(Nat.add(k, m), w) == N.to(k, lo) : Nat} =
    %N.to.pad(k, m, lo) : {N.to(Nat.add(k, m), w) == _ : Nat}
    %ew : {N.to(Nat.add(k, m), w) == N.to(Nat.add(k, m), _) : Nat}
    {==}
  %Equal.sym(Nat, N.to(Nat.add(k, m), w), N.to(k, lo), et) : K.Yes(N.fits(k, _))
  N.eq.fits(k, N.to(k, lo), (%Q.inc.to(k, lo) : {N.to(k, N.from(k, N.to(k, lo))) == N.to(k, _) : Nat}; {==}))

def u32.hi16(x: U32) -> Word(16n):
  match x:
    case U32{w}:
      Sd.Word.high(16n, 16n, w)

def u32.hi30(x: U32) -> Word(2n):
  match x:
    case U32{w}:
      Sd.Word.high(30n, 2n, w)

def AllOk(ws: List<&2, Nt.Wd>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(Re.Ok(n, w), AllOk(rest, n))

def start.pages.fits() -> K.Yes(N.fits(32n, Rt.Start.pages())):
  %Equal.sym(Nat, Rt.Start.pages(), U32.to_nat(33), {==}) : K.Yes(N.fits(32n, _))
  Dou.fits.u32(33)

def LayoutFits(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{+start, +nursery, _, slack, pages, _, _}:
      -t1 = U32.add(start, nursery)
      K.P2(K.Yes(U32.is_ge(t1, nursery)),
        K.P2(K.Yes(U32.is_ge(U32.add(slack, t1), t1)),
          {u32.hi16(pages) == Word.zero(16n) : Word(16n)}))

# LAW: every word in Rp.Start.regs() satisfies Re.Ok(n, w)
def start.regs.ok(+n: Re.Nums) -> AllOk(Rp.Start.regs(), n):
  %Equal.sym(List<&2, Nt.Wd>, Rp.Start.regs(), Gc.Regs.words(Gc.Start.regs(Rt.Layout.main())), Ss.regs.main()) : AllOk(_, n)
  {\{Rt.Layout: +start => +nursery => +spare => +slack => +pages => gr => inp => \{Tuple: h_old => \{Tuple: h_so => h_pg => (+x_ns = U32.to_nat(start); +x_old = Nat.add(x_ns, U32.to_nat(nursery)); +x_lim = Nat.sub(x_old, U32.to_nat(spare)); +x_so = Nat.add(U32.to_nat(slack), x_old); +x_pg = U32.to_nat(pages); +f_ns : K.Yes(N.fits(32n, x_ns)) = Dou.fits.u32(start); +f_old : K.Yes(N.fits(32n, x_old)) = u32.fits.add(start, nursery, h_old); +f_lim : K.Yes(N.fits(32n, x_lim)) = N.fits.le(32n, x_lim, x_old, A1.sub.le(x_old, U32.to_nat(spare)), f_old); +e_old : {U32.to_nat(U32.add(start, nursery)) == x_old : Nat} = u32.add.to(start, nursery, f_old); +f_so : K.Yes(N.fits(32n, x_so)) = (%e_old : K.Yes(N.fits(32n, Nat.add(U32.to_nat(slack), _))); u32.fits.add(slack, U32.add(start, nursery), h_so)); +f_pg16 : K.Yes(N.fits(16n, x_pg)) = {\{U32: w => h0 => word.fits(16n, 16n, w, h0); \{}} : @x2: U32 -> @h2: {u32.hi16(x2) == Word.zero(16n) : Word(16n)} -> K.Yes(N.fits(16n, U32.to_nat(x2)))}(pages, h_pg); +f_end : K.Yes(N.fits(32n, Te5.mul.of2(x_pg))) = (%Equal.sym(Nat, Nt.Page.words(), Q.times2(13n, 1n), {==}) : K.Yes(N.fits(32n, Nat.mul(x_pg, _))); Nu.small(29n, Q.mul.of2(x_pg), {==}, (%Equal.sym(Nat, Q.mul.of2(x_pg), Q.times2(13n, x_pg), Dou.mul.times2(13n, x_pg)) : K.Yes(N.fits(29n, _)); Dou.fits.times2(13n, 16n, x_pg, f_pg16)))); (adr.ok(n, x_ns, f_ns), (adr.ok(n, x_lim, f_lim), (adr.ok(n, x_old, f_old), (adr.ok(n, x_so, f_so), (adr.ok(n, x_old, f_old), (adr.ok(n, x_so, f_so), (adr.ok(n, Te5.mul.of2(x_pg), f_end), (({==}, Unit{}), Unit{}))))))))); \{}}; \{}}; \{}} : @y2: Rt.Layout -> @h3: LayoutFits(y2) -> AllOk(Gc.Regs.words(Gc.Start.regs(y2)), n)}(Rt.Layout.main(), ({==}, ({==}, {==})))

# Initial buffers (Sv.Spirv.first) and pc = 0 -> pc = 6
# -----------------------------------------------------

def first.read0(+code: List<&2, U32>, +i: U32, +hlt: K.Yes(U32.is_lt(i, 16384))) ->
  Ov.Reads(Sv.Spirv.first(code), 0, i, 0):
  -t2 = Me.Has(Sv.Spirv.buffer(16384, Nil{}), i)
  -t1 = Tr.Tree.get(Word(32n), Tr.Tree.none{}, i)
  +h30 : K.Yes(U32.is_lt(i, 1073741824)) = Q.lt.trans(i, 16384, 1073741824, hlt, {==})
  +hhas : K.Yes(t2) = K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, 16384), h30, hlt)
  %Equal.sym(Bool, t2, True{}, hhas) :
    {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), t1, Word.zero(32n))}}, None{}) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Word(32n)>, t1, None{}, Tp.none(Word(32n), i)) :
    {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{0} : Maybe<&2, U32>}
  {==}

def tree.get.below(ws: List<&2, U32>, +k: Nat, +j: Nat, +t: Tr.Tree<Word(32n)>,
  +hjk: Li.Le(1n+j, k), +hfit: K.Yes(N.fits(32n, Nat.add(k, List.length(&2, U32, ws))))) ->
  {Tr.Tree.get(Word(32n), Sv.Spirv.tree(ws, U32.from_nat(k), t), U32.from_nat(j)) == Tr.Tree.get(Word(32n), t, U32.from_nat(j)) : Maybe<&2, Word(32n)>}:
  match ws hfit:
    case Nil{} _:
      {==}
    case Con{U32{+w}, +rest} +hf0:
      +hfk = N.fits.le(32n, k, Nat.add(k, 1n+List.length(&2, U32, rest)),
        Li.le([k, List.length(&2, U32, rest)], [], Li.V{0n}, Li.p.P(), {==}), hf0)
      +hfj = N.fits.le(32n, j, k, Li.le([j, k], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hjk, {==})), hfk)
      +hne : K.No(Te.is_eq.of2(j, k)) =
        (%Equal.sym(U32, U32.from_nat(j), Gr.U(j), N.u32.from(j)) : K.No(U32.is_eq(_, U32.from_nat(k)));
         %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : K.No(U32.is_eq(Gr.U(j), _));
         (%K.lt.ne(j, k, K.le.lt(j, k, hjk)) : {U32.is_eq(Gr.U(j), Gr.U(k)) == _ : Bool}; Nu.eq(j, k, hfj, hfk)))
      +hf1 : K.Yes(N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest)))) =
        (%K.add.succ(k, List.length(&2, U32, rest)) : K.Yes(N.fits(32n, _)); hf0)
      %Tp.other(Word(32n), U32.from_nat(j), U32.from_nat(k), w, t, hne) : {Tr.Tree.get(Word(32n), tree.set(rest, k, t, w), U32.from_nat(j)) == _ : Maybe<&2, Word(32n)>}
      tree.get.below(rest, 1n+k, j, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.succ(1n+j, k, hjk), hf1)

def first.code.go(ws: List<&2, U32>, +k: Nat, +n: Nat, +t: Tr.Tree<Word(32n)>, +m: Mm.Buffers,
  +hat: {Mm.Buffers.at(m, 3) == Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(ws, U32.from_nat(k), t), Tr.Tree.none{}}} : Maybe<&2, Mm.Buffer>},
  +hle: Li.Le(Nat.add(k, List.length(&2, U32, ws)), n),
  +hfn30: K.Yes(N.fits(30n, n))) ->
  De.Code(ws, m, U32.from_nat(k)):
  match ws hat hle:
    case Nil{} _ _:
      Unit{}
    case Con{U32{+w}, +rest} +hat0 +hle0:
      -t3 = U32.from_nat(1n+k)
      -t2: Mm.Buffer = Mm.Buffer{U32.from_nat(n), tree.set(rest, k, t, w), Tr.Tree.none{}}
      -t1 = Tr.Tree.get(Word(32n), tree.set(rest, k, t, w), U32.from_nat(k))
      +hfn = Nu.small(30n, n, {==}, hfn30)
      +hkn : Li.Le(1n+k, n) =
        Li.le([k, List.length(&2, U32, rest), n], [Li.F{Li.p.P(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hle0, {==}))
      +hfk30 = N.fits.le(30n, k, n, Li.le([k, n], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hkn, {==})), hfn30)
      +hfk = Nu.small(30n, k, {==}, hfk30)
      +hfit_rest : K.Yes(N.fits(32n, Nat.add(1n+k, List.length(&2, U32, rest)))) =
        N.fits.le(32n, Nat.add(1n+k, List.length(&2, U32, rest)), n, (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn)
      +hget : {t1 == Some{w} : Maybe<&2, Word(32n)>} =
        %Tp.set(Word(32n), U32.from_nat(k), w, t) : {t1 == _ : Maybe<&2, Word(32n)>}
        tree.get.below(rest, 1n+k, k, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), K.le.refl(1n+k), hfit_rest)
      +hhas : K.Yes(Me.Has(t2, U32.from_nat(k))) =
        K.and.i(U32.is_lt(U32.from_nat(k), 1073741824), Te.is_lt.of2(k, n),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : K.Yes(U32.is_lt(_, 1073741824)); Fr.lt.pow30(k, hfk30)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : K.Yes(U32.is_lt(_, U32.from_nat(n)));
           %Equal.sym(U32, U32.from_nat(n), Gr.U(n), N.u32.from(n)) : K.Yes(U32.is_lt(Gr.U(k), _));
           Nu.lt.yes(k, n, hfk, hfn, hkn)))
      +hr0 : F.At(m, 3, U32.from_nat(k), U32{w}) =
        (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Some{t2}, hat0) :
          {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, U32.from_nat(k))) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Bool, Me.Has(t2, U32.from_nat(k)), True{}, hhas) :
          {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(32n), t1, Word.zero(32n))}}, None{}) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Maybe<&2, Word(32n)>, t1, Some{w}, hget) :
          {Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}} == Some{U32{w}} : Maybe<&2, U32>}; {==})
      +einc : {U32.add(U32.from_nat(k), 1) == t3 : U32} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == t3 : U32};
         %Equal.sym(U32, t3, Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32};
         Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{1}}, Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}, {==}))
      (hr0,
       %Equal.sym(U32, U32.add(U32.from_nat(k), 1), t3, einc) : De.Code(rest, m, _);
       first.code.go(rest, 1n+k, n, Tr.Tree.set(Word(32n), t, U32.from_nat(k), w), m, hat0,
         (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn30))

def Buf.words(buf: Mm.Buffer) -> Tr.Tree<Word(32n)>:
  match buf:
    case Mm.Buffer{_, ws, _}:
      ws

def BufWords(m: Mm.Buffers, b: U32) -> Maybe<&2, Tr.Tree<Word(32n)>>:
  Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), Mm.Buffers.at(m, b))

def SameBuf2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {BufWords(m2, 2) == BufWords(m, 2) : Maybe<&2, Tr.Tree<Word(32n)>>}

def SizeMost(+m: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Sigma<&2, &2, U32, q => K.P2({W.Size(m, b) == Some{U32.mul(q, 16384)} : Maybe<&2, U32>}, K.Yes(U32.is_le(q, most)))>

def same2.of.at(+m: Mm.Buffers, +m2: Mm.Buffers,
  e: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}) -> SameBuf2(m, m2):
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(32n)>>,
    mb => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), mb),
    Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e)

def same2.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameBuf2(m, m1), h2: SameBuf2(m1, m2)) -> SameBuf2(m, m2):
  %h1 : {BufWords(m2, 2) == _ : Maybe<&2, Tr.Tree<Word(32n)>>}
  h2

def same2.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: K.No(U32.is_eq(2, b))) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  -t1 = Mm.Buffers.at(m, 2)
  By.maybe(Mm.Buffer, Mm.Buffers.at(m, b), a => @w2: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> {Mm.Buffers.at(m2, 2) == t1 : Maybe<&2, Mm.Buffer>}, w2 => K.none.some(Mm.Buffers, {Mm.Buffers.at(m2, 2) == t1 : Maybe<&2, Mm.Buffer>}, m2, w2), +d => w2 => {\{Tuple: _ => em => (%em : {Mm.Buffers.at(_, 2) == t1 : Maybe<&2, Mm.Buffer>}; W.with.other(m, b, Te3.with_word.bits(d, j, v), 2, hne)); \{}} : @hm2: K.P2(K.Yes(Me.Has(d, j)), {W.Written(m, b, j, v, d) == m2 : Mm.Buffers}) -> {Mm.Buffers.at(m2, 2) == t1 : Maybe<&2, Mm.Buffer>}}(W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w2)))(w)

def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: K.No(U32.is_eq(2, b))) -> SameBuf2(m, m2):
  same2.of.at(m, m2, {\{Tuple: +c => \{Tuple: w1 => w2 => (%same2.write(m, b, j, l0, c, w1, hne) : {Mm.Buffers.at(m2, 2) == _ : Maybe<&2, Mm.Buffer>}; same2.write(c, b, U32.add(j, 1), h0, m2, w2, hne)); \{}}; \{}} : @f2: W.First(m, b, j, l0, h0, m2) -> {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}}(W.first(m, b, j, l0, h0, m2, p)))

def same2.low.at(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  match vs l:
    case Nil{} e:
      %e : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      %same2.write(m, 0, i, x, m1, w, {==}) : {Mm.Buffers.at(m2, 2) == _ : Maybe<&2, Mm.Buffer>}
      same2.low.at(rest, m1, m2, more)

def same2.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> SameBuf2(m, m2):
  same2.of.at(m, m2, same2.low.at(vs, m, m2, l))

def size.most.same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +most: U32,
  e: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}, h: SizeMost(m, b, most)) -> SizeMost(m2, b, most):
  (+q, (hsz, hle)) = h
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(q, 16384)}, e, hsz), hle))

def EntryCode(two: U32, linked: List<&2, U32>) -> List<&2, U32>:
  Con{Te.or.go(), Con{0, Con{0, Con{6, Con{two, linked}}}}}

def EntryCode.of2(top: Nat, linked: List<&2, U32>) -> List<&2, U32>:
  EntryCode(U32.mul(2, U32.from_nat(top)), linked)

def first.of2(top: Nat, linked: List<&2, U32>) -> Mm.Buffers:
  Sv.Spirv.first(EntryCode.of2(top, linked))


def start.entry.of(+two: U32, +linked: List<&2, U32>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +m_r: Mm.Buffers, +s3: Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), m_r),
  +lr: Lo.Lows(Ov.Given(Sv.Spirv.turn(turns)), Sv.Spirv.first(EntryCode(two, linked)), m_r),
  +emr: {m_r == Md.Ready(Sv.Spirv.first(EntryCode(two, linked)), Sv.Spirv.turn(turns)) : Mm.Buffers},
  hcr: De.Code(EntryCode(two, linked), m_r, 0)) ->
  Sigma<&2, &2, Mm.Buffers, mr =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), mr),
      K.P2(SameBuf2(Sv.Spirv.first(EntryCode(two, linked)), mr),
        K.P2(Aw.Calm(mr, two),
          K.P2(Ov.Reads(mr, 0, 5, 0),
            K.P2({W.Size(mr, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(mr, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(mr, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, mr, 5),
                    Aw.At(Md.Step(Md.Start(EntryCode(two, linked), turns, grows, ins), most),
                      mr, 6, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, grows, ins, Nil{})))))))))>:
  (+h0, (+h1, (h2, (h3, (+h4, hrest))))) = hcr
  +t8 = Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Te.Let.U())
  +t6 = Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))
  -t3 = Ov.Later(turns, grows, ins, Nil{})
  +t2 = O.Right(two, 1n)
  +code = EntryCode(two, linked)
  +t7 = Md.Start(code, turns, grows, ins)
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(turns)
  -t5 = Md.Ready(m0, t)
  -t4: T.Kept = T.Kept{1, U32.from_nat(t), 0, 64, U32.add(64, t2), 0, two, 4294967295, m_r}
  -t1: Me.St = Me.St{[1, U32.from_nat(t), 0, 0, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r}
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +hcalm : Aw.Calm(m_r, two) =
    (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Aw.Calm(_, two);
     Sp.calm.ready(m0, t, two, g0, first.read0(code, 1, {==}),
       (%emr : Ov.Reads(_, 3, 4, two); h4)))
  +r2 : Ov.Reads(m_r, 0, 2, U32.from_nat(t)) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 2, U32.from_nat(t)); Ov.turns(m0, t, g0))
  +r5 : Ov.Reads(m_r, 0, 5, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 5, 0); Ov.after(m0, t, 5, 0, g0, {==}, {==}, first.read0(code, 5, {==})))
  +r6 : Ov.Reads(m_r, 0, 6, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 6, 0); Ov.after(m0, t, 6, 0, g0, {==}, {==}, first.read0(code, 6, {==})))
  +r7 : Ov.Reads(m_r, 0, 7, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 7, 0); Ov.after(m0, t, 7, 0, g0, {==}, {==}, first.read0(code, 7, {==})))
  +r8 : Ov.Reads(m_r, 0, 8, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 8, 0); Ov.after(m0, t, 8, 0, g0, {==}, {==}, first.read0(code, 8, {==})))
  +r9 : Ov.Reads(m_r, 0, 9, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 9, 0); Ov.after(m0, t, 9, 0, g0, {==}, {==}, first.read0(code, 9, {==})))
  +r10 : Ov.Reads(m_r, 0, 10, 0) = (%Equal.sym(Mm.Buffers, m_r, t5, emr) : Ov.Reads(_, 0, 10, 0); Ov.after(m0, t, 10, 0, g0, {==}, {==}, first.read0(code, 10, {==})))
  +hload = R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Run(), Ma.K(1), Ma.Let(Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, t8), 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 1, {==}, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, t8, 0, 0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, U32.from_nat(t), r2, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Te.Let.U(), 0, 0, [1, U32.from_nat(t), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, two, h4, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Te.Let.Fp()), 0, 0, [1, U32.from_nat(t), 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, r7, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Te.Let.Fp(), 0, 0, [1, U32.from_nat(t), 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, r6, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, t6), Te.Let.Sp()), 0, 0, [1, U32.from_nat(t), 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 64, R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(7)}, Ma.K(64), [1, U32.from_nat(t), 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, 0, 64, {==}, r7, {==}), R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Alt(), Ma.Kept(8, t6), Te.Let.Sp(), 0, 0, [1, U32.from_nat(t), 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, U32.add(64, t2), R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(8)}, t6, [1, U32.from_nat(t), 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, 0, U32.add(64, t2), {==}, r8, R.bin(Sh.Bin.add{}, Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1), [1, U32.from_nat(t), 0, 0, 64, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 64, t2, U32.add(64, t2), {==}, Hr.half(two), {==})), R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()), 0, 0, [1, U32.from_nat(t), 0, 0, 64, U32.add(64, t2), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, r9, R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{t1} : R.End()}, Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End(), 0, 0, [1, U32.from_nat(t), 0, 0, 64, U32.add(64, t2), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 4294967295, R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(10)}, Ma.K(4294967295), [1, U32.from_nat(t), 0, 0, 64, U32.add(64, t2), 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m_r, 0, 0, 4294967295, {==}, r10, {==}), {==})))))))))
  +hlive : Lv.Live(t7, t4, 1n+t, t3) =
    (%emr : Lv.Live(Md.On(Md.Load(_), 1n+t, t3), t4, 1n+t, t3);
     %Equal.sym(Maybe<&2, Me.St>, Md.Load(m_r), Some{t1}, hload) :
      Lv.Live(Md.On(_, 1n+t, t3), t4, 1n+t, t3);
     (Lv.Other{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, {==}))
  +hup : Aw.Up(t7, m_r, U32.from_nat(t), 0, 64, U32.add(64, t2), 0, two, 4294967295, 1n+t, t3) =
    (hlive, Na.bits.le(t))
  +hins : S.Ins(m_r, 0, 64, 61, 0, 6, 1341, 0, 1341, 0) =
    (1341, (0, (0, (O.Mode.const{}, (O.Mode.const{},
      ((h0, (h1, (h2, h3))), (({==}, ({==}, ({==}, {==}))), ((h0, h1), (h0, h1)))))))))
  hturn = D.none(61, two, 0, 64, U32.add(64, t2), 0, 4294967295, 0, 6, 1341, 0, 1341, 0, m_r,
    False{}, 6, 64, U32.add(64, t2), 0, 4294967295, 6, 1341, 0, 64, m_r, hins,
    Ch.go(two, 0, 64, U32.add(64, t2), 0, 4294967295, 0, 6, 1341, 0, 1341, 0, m_r), ({==}, {==}))
  +hat6 = Aw.going(t7, U32.from_nat(t), two, 0, 64, U32.add(64, t2), 0, 4294967295, m_r,
    6, 64, U32.add(64, t2), 0, 4294967295, m_r, 1n+t, Sv.Spirv.rest(Nat, turns), grows, ins, Nil{}, most, hup, hturn)
  (m_r, (s3, (same2.low(Ov.Given(t), m0, m_r, lr), (hcalm, (r5,
    (Lo.size(Ov.Given(t), m0, m_r, 0, lr),
     (Lo.size(Ov.Given(t), m0, m_r, 1, lr),
      (Lo.size(Ov.Given(t), m0, m_r, 2, lr),
       (hrest, hat6)))))))))

# LAW: Md.Start on a linked program executes Ma.Op.go at pc = 0 in 1 step and reaches pc = 6
def start.entry(+two: U32, +linked: List<&2, U32>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: K.Yes(Nat.is_le(List.length(&2, U32, EntryCode(two, linked)), U32.to_nat(lim)))) ->
  Sigma<&2, &2, Mm.Buffers, m_r =>
    K.P2(Bl.Same3(Sv.Spirv.first(EntryCode(two, linked)), m_r),
      K.P2(SameBuf2(Sv.Spirv.first(EntryCode(two, linked)), m_r),
        K.P2(Aw.Calm(m_r, two),
          K.P2(Ov.Reads(m_r, 0, 5, 0),
            K.P2({W.Size(m_r, 0) == Some{16384} : Maybe<&2, U32>},
              K.P2({W.Size(m_r, 1) == Some{0} : Maybe<&2, U32>},
                K.P2({W.Size(m_r, 2) == Some{0} : Maybe<&2, U32>},
                  K.P2(De.Code(linked, m_r, 5),
                    Aw.At(Md.Step(Md.Start(EntryCode(two, linked), turns, grows, ins), most),
                      m_r, 6, 64, U32.add(64, O.Right(two, 1n)), 0, two, 4294967295, grows, ins, Nil{})))))))))>:
  +code = EntryCode(two, linked)
  +m0 = Sv.Spirv.first(code)
  +t = Sv.Spirv.turn(turns)
  +m_r = Md.Ready(m0, t)
  +g0 : Lo.Big(m0) = (16384, ({==}, {==}))
  +lr = Ov.ready(m0, t, g0)
  +s3 = Bl.same3.low(Ov.Given(t), m0, m_r, lr)
  start.entry.of(two, linked, turns, grows, ins, most, m_r, s3, lr, {==}, Bl.code.same3(code, m0, m_r, 0, s3, first.code.go(code, 0n, List.length(&2, U32, code), Tr.Tree.none{}, Sv.Spirv.first(code), {==}, K.le.refl(List.length(&2, U32, code)), N.fits.le(30n, List.length(&2, U32, code), U32.to_nat(lim), hlim, {\{U32: w => h0 => word.fits(30n, 2n, w, h0); \{}} : @x2: U32 -> @h2: {u32.hi30(x2) == Word.zero(2n) : Word(2n)} -> K.Yes(N.fits(30n, U32.to_nat(x2)))}(lim, hl)))))

# Waking while preserving BOTH control word 4 (ans) and word 5 (0)
# ----------------------------------------------------------------

def Woke45(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}))))))>>>>>>

def idle45.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +m_r = Md.Ready(m5, t)
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, m_r, l, lr)
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4c5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 4, ans, l, {==}, r4c)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (lall, (Sp.calm.ready(m5, t, two, g5, one5, r4_5),
      (Ov.after(m5, t, 4, ans, g5, {==}, {==}, r4c5),
       (Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5),
        (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
          Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t)))))))))))))

def idle45.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+m5, (e, (k, l))) = h
  idle45.of(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, n, g, nz, one, r4c, r5, r4, m5, e, k, l)

def idle45.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  idle45.in(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, n, g, nz, one, r4c, r5, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake45.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r4c, (r5, (l, h))))))))))))
    case False{}:
      idle45.at(c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4c, r5, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake45(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake45.of(up, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, st, one, r4c, r5, r4, nz, l, h5)

# Boot step primitives: grow, test, Stop(5), Reg.put, Regs.fill, Jump
# -------------------------------------------------------------------

def GrowBridge(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +q2: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws1 =>
    Sigma<&2, &2, Mm.Buffers, m_res => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
      Sigma<&2, &2, Tr.Tree<Word(32n)>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
        K.P2(Lo.Lows(ws1, m, m5), K.P2({m_res == Hs.Resize.of2(m5, b, q2, tws, tcs) : Mm.Buffers},
          Lo.Lows(ws2, m_res, m_fin)))>>>>>>

def BootGrow(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  +nsz0 = Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)
  +nsz1 = Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)
  +nsz2 = Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 3n),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(SameBuf2(m, m_fin),
          K.P2(Aw.Calm(m_fin, two),
            K.P2(Ov.Reads(m_fin, 0, 4, q2),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2({W.Size(m_fin, 0) == Some{nsz0} : Maybe<&2, U32>},
                  K.P2({W.Size(m_fin, 1) == Some{nsz1} : Maybe<&2, U32>},
                    K.P2({W.Size(m_fin, 2) == Some{nsz2} : Maybe<&2, U32>},
                      K.P2(GrowBridge(m, m_fin, b, q2),
                        Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Te.rest.of2(gs), xs, qs)))))))))))>>

# Preserve W.Size(m, c) and W.Holds on control slot j >= 6 across a GrowBridge for b != c (and b != 0)
def size.grow.other(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +c: U32, +q2: U32,
  +hne: K.No(U32.is_eq(c, b)), hbr: GrowBridge(m, m_fin, b, q2)) ->
  {W.Size(m_fin, c) == W.Size(m, c) : Maybe<&2, U32>}:
  (+m5, (+ws1, (+m_res, (+ws2, (+tws, (+tcs, (l1, (er, l2)))))))) = hbr
  %Equal.trans(Maybe<&2, U32>, W.Size(m_res, c), W.Size(m5, c), W.Size(m, c),
      (%Equal.sym(Mm.Buffers, m_res, Hs.Resize.of2(m5, b, q2, tws, tcs), er) : {W.Size(_, c) == W.Size(m5, c) : Maybe<&2, U32>};
       Hs.resize.size.other(m5, b, c, U32.mul(q2, 16384), tws, tcs, hne)),
      Lo.size(ws1, m, m5, c, l1)) : {W.Size(m_fin, c) == _ : Maybe<&2, U32>}
  Lo.size(ws2, m_res, m_fin, c, l2)

def holds.grow.other(+m: Mm.Buffers, +m_fin: Mm.Buffers, +b: U32, +q2: U32, +j: Nat, +lo: U32, +hi: U32,
  +hb0: K.No(U32.is_eq(0, b)), +hj: K.Yes(N.fits(31n, j)), +hge: Li.Le(6n, j),
  hbr: GrowBridge(m, m_fin, b, q2),
  hh: W.Holds(m, 0, St.At(j), lo, hi)) -> W.Holds(m_fin, 0, St.At(j), lo, hi):
  (+m5, (+ws1, (+m_res, (+ws2, (+tws, (+tcs, (l1, (er, l2)))))))) = hbr
  -t2 = Ov.Reads(m5, 0, U32.add(St.At(j), 1), hi)
  -t1 = Hs.Resize.of2(m5, b, q2, tws, tcs)
  +hh5 = St.holds.low(ws1, m, m5, 0, St.At(j), lo, hi, l1, St.at.far.lo(j, hj, hge), St.at.far.hi(j, hj, hge), hh)
  +r0 = K.p2.fst(Ov.Reads(m5, 0, St.At(j), lo), t2, hh5)
  +r1 = K.p2.snd(Ov.Reads(m5, 0, St.At(j), lo), t2, hh5)
  +hh_res : W.Holds(m_res, 0, St.At(j), lo, hi) =
    (%Equal.sym(Mm.Buffers, m_res, t1, er) : W.Holds(_, 0, St.At(j), lo, hi);
     (Equal.trans(Maybe<&2, U32>, Me.Read(t1, 0, St.At(j)), Me.Read(m5, 0, St.At(j)), Some{lo},
        Hs.resize.read.other(m5, b, 0, St.At(j), U32.mul(q2, 16384), tws, tcs, hb0), r0),
      (%r1 : {Me.Read(t1, 0, U32.add(St.At(j), 1)) == _ : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, U32.add(St.At(j), 1), U32.mul(q2, 16384), tws, tcs, hb0))))
  St.holds.low(ws2, m_res, m_fin, 0, St.At(j), lo, hi, l2, St.at.far.lo(j, hj, hge), St.at.far.hi(j, hj, hge), hh_res)

def size.resize.pick(is_c: Bool, +m5: Mm.Buffers, +b: U32, +c: U32, +szc: U32, +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +ec: {U32.is_eq(c, b) == is_c : Bool}, hszc: {W.Size(m5, c) == Some{szc} : Maybe<&2, U32>}) ->
  {W.Size(Hs.Resize(m5, b, sz2, tws, tcs), c) == Some{Bool.pick(U32, is_c, sz2, szc)} : Maybe<&2, U32>}:
  match is_c ec:
    case True{} ect:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, ect)) : {W.Size(Hs.Resize(m5, b, sz2, tws, tcs), _) == Some{sz2} : Maybe<&2, U32>}
      Hs.resize.size.same(m5, b, sz2, tws, tcs)
    case False{} ecf:
      %hszc : {W.Size(Hs.Resize(m5, b, sz2, tws, tcs), c) == _ : Maybe<&2, U32>}
      Hs.resize.size.other(m5, b, c, sz2, tws, tcs, ecf)

def boot.grow.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws1: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +szb: U32, +q2: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: K.Yes(U32.is_lt(b, 3)),
  +hk: L.Le(k, 3n),
  nz: K.Yes(U32.is_ne(fp, 0)),
  ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, req, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +g_res: Lo.Big(m_res), one_res: Ov.Reads(m_res, 0, 1, 0), r5_res: Ov.Reads(m_res, 0, 5, 0), r4_res: Ov.Reads(m_res, 3, 4, two),
  hkept_res: Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc),
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(szb, 16384), req, most) : U32},
  +emres: {m_res == Hs.Resize.of2(m5, b, q2, tws, tcs) : Mm.Buffers},
  +em6: {m6 == Sv.Spirv.with_control(m_res, 4, q2) : Mm.Buffers}) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, gs, xs, qs, most):
  +t7 = Te.rest.of2(gs)
  +t6 = Md.Steps(k, c, most)
  -t5 = Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)
  -t4 = Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)
  -t3 = Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)
  -t2 = Sv.Spirv.grow(m5, b, req, Sv.Spirv.answer(gs), most)
  +t1 = Hs.Resize.of2(m5, b, q2, tws, tcs)
  +w4 : Hr.Wrote(m_res, 4, q2, m6) = (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : Hr.Wrote(m_res, 4, q2, _); Lo.wrote(m_res, 4, q2, g_res, {==}))
  +g6 = Lo.big.move(m_res, m6, g_res, W.size(m_res, 0, 4, q2, m6, 0, w4))
  +one6 = Ov.stays(m_res, 4, q2, m6, 1, 0, w4, {==}, one_res)
  +r4c6 = W.there(m_res, 0, 4, q2, m6, w4)
  +r5_6 = Ov.stays(m_res, 4, q2, m6, 5, 0, w4, {==}, r5_res)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m_res, 3, 4), Some{two}, W.other(m_res, 0, 4, q2, m6, 3, 4, w4, {==}), r4_res)
  +hkept6 = Hs.kept.stay4(m_res, q2, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept_res)
  +egrow : {t2 == Some{m6} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : {t2 == Some{_} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(Mm.Buffers, m_res, t1, emres) : {t2 == Some{Sv.Spirv.with_control(_, 4, q2)} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(U32, q2, Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(szb, 16384), req, most), eq2) : {t2 == Some{Sv.Spirv.with_control(Hs.Resize(m5, b, U32.mul(_, 16384), tws, tcs), 4, _)} : Maybe<&2, Mm.Buffers>};
     Hs.grow.step.ok(m5, b, req, Sv.Spirv.answer(gs), most, szb, tws, tcs, hb, hat))
  +ec2 : {t6 == Md.Next(m6, Md.Rest{ts, t7, xs, qs}) : Md.Cfg} =
    %egrow : {t6 == Md.Next.if(_, Md.Rest{ts, t7, xs, qs}) : Md.Cfg}
    ec
  {\{Tuple: +m_fin => \{Tuple: +ws_r => \{Tuple: l_r => \{Tuple: hcalm_f => \{Tuple: r4c_f => \{Tuple: r5_f => hat_f => (+l_post = Lo.join([Lo.Low{4, q2}], ws_r, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l_r); +ws_post = List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws_r); +bne3 : K.No(U32.is_eq(3, b)) = Q.eq.sym(b, 3, False{}, Q.lt.ne(b, 3, hb)); +s3_res : Bl.Same3(m5, m_res) = (%Equal.sym(Mm.Buffers, m_res, t1, emres) : Bl.Same3(m5, _); Hs.resize.at.other(m5, b, 3, U32.mul(q2, 16384), tws, tcs, bne3)); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m_res, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws_post, m_res, m_fin, l_post), (%Bl.same3.low(ws1, m, m5, l1) : {Mm.Buffers.at(m_res, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_res)); +s2_res : SameBuf2(m5, m_res) = (%Equal.sym(Mm.Buffers, m_res, t1, emres) : SameBuf2(m5, _); {\{True: e2t => (+eb2 : {2 == b : U32} = Q.eq.of(2, b, e2t); +h5 : {BufWords(m5, 2) == Some{tws} : Maybe<&2, Tr.Tree<Word(32n)>>} = Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(32n)>>, mb2 => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), mb2), Mm.Buffers.at(m5, 2), Some{Mm.Buffer{szb, tws, tcs}}, (%Equal.sym(U32, 2, b, eb2) : {Mm.Buffers.at(m5, _) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}; hat)); +hr : {BufWords(t1, 2) == Some{tws} : Maybe<&2, Tr.Tree<Word(32n)>>} = Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(32n)>>, mb2 => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), mb2), Mm.Buffers.at(t1, 2), Some{Mm.Buffer{U32.mul(q2, 16384), tws, tcs}}, (%eb2 : {Mm.Buffers.at(Hs.Resize(m5, _, U32.mul(q2, 16384), tws, tcs), 2) == Some{Mm.Buffer{U32.mul(q2, 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}; Hs.resize.at.same(m5, 2, U32.mul(q2, 16384), tws, tcs))); (%Equal.sym(Maybe<&2, Tr.Tree<Word(32n)>>, BufWords(m5, 2), Some{tws}, h5) : {BufWords(t1, 2) == _ : Maybe<&2, Tr.Tree<Word(32n)>>}; hr)); \{False: e2f => same2.of.at(m5, t1, Hs.resize.at.other(m5, b, 2, U32.mul(q2, 16384), tws, tcs, e2f)); \{}}} : @is22: Bool -> @+e22: {U32.is_eq(2, b) == is22 : Bool} -> SameBuf2(m5, t1)}(U32.is_eq(2, b), {==})); +s2_all = same2.trans(m, m5, m_fin, same2.low(ws1, m, m5, l1), same2.trans(m5, m_res, m_fin, s2_res, same2.low(ws_post, m_res, m_fin, l_post))); +hsz0_r : {W.Size(m_res, 0) == Some{t3} : Maybe<&2, U32>} = (%Equal.sym(Mm.Buffers, m_res, t1, emres) : {W.Size(_, 0) == Some{t3} : Maybe<&2, U32>}; size.resize.pick(U32.is_eq(0, b), m5, b, 0, sz0, U32.mul(q2, 16384), tws, tcs, {==}, hsz0_5)); +hsz1_r : {W.Size(m_res, 1) == Some{t4} : Maybe<&2, U32>} = (%Equal.sym(Mm.Buffers, m_res, t1, emres) : {W.Size(_, 1) == Some{t4} : Maybe<&2, U32>}; size.resize.pick(U32.is_eq(1, b), m5, b, 1, sz1, U32.mul(q2, 16384), tws, tcs, {==}, hsz1_5)); +hsz2_r : {W.Size(m_res, 2) == Some{t5} : Maybe<&2, U32>} = (%Equal.sym(Mm.Buffers, m_res, t1, emres) : {W.Size(_, 2) == Some{t5} : Maybe<&2, U32>}; size.resize.pick(U32.is_eq(2, b), m5, b, 2, sz2, U32.mul(q2, 16384), tws, tcs, {==}, hsz2_5)); (k, (m_fin, (hk, (s3_all, (s2_all, (hcalm_f, (r4c_f, (r5_f, (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 0), W.Size(m_res, 0), Some{t3}, Lo.size(ws_post, m_res, m_fin, 0, l_post), hsz0_r), (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m_res, 1), Some{t4}, Lo.size(ws_post, m_res, m_fin, 1, l_post), hsz1_r), (Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m_res, 2), Some{t5}, Lo.size(ws_post, m_res, m_fin, 2, l_post), hsz2_r), ((m5, (ws1, (m_res, (ws_post, (tws, (tcs, (l1, (emres, l_post)))))))), hat_f))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hnext2: Sigma<&2, &2, Mm.Buffers, m_fin2 => Sigma<&2, &2, List<&2, Lo.Low>, ws_r2 => K.P2(Lo.Lows(ws_r2, m6, m_fin2), K.P2(Aw.Calm(m_fin2, two), K.P2(Ov.Reads(m_fin2, 0, 4, q2), K.P2(Ov.Reads(m_fin2, 0, 5, 0), Aw.At(t6, m_fin2, U32.add(pc, 4), fp, alt, sp, two, acc, t7, xs, qs)))))>> -> BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, gs, xs, qs, most)}(Hs.next.at4(t6, m6, ts, t7, xs, qs, U32.add(pc, 4), fp, alt, sp, two, acc, q2, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def code.link4(n: Re.Nums, +w0: U32, +w1: U32, +w2: U32, +w3: Cd.Word32, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words([Cd.Word32.k{w0}, Cd.Word32.k{w1}, Cd.Word32.k{w2}, w3], n, Nil{}), m, pc)) ->
  De.Code([w0, w1, w2, Re.Number(n, w3)], m, pc):
  match n hc:
    case Re.Nums{_, _} hc0:
      hc0

def boot.grow.split(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws1: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: K.Yes(U32.is_lt(b, 3)),
  +hk: L.Le(k, 3n),
  +eold: {U32.div(szb, 16384) == old : U32},
  +q2_le: K.Yes(U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), 16384))),
  nz: K.Yes(U32.is_ne(fp, 0)),
  ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, req, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  +l1: Lo.Lows(ws1, m, m5),
  +hsz0_5: {W.Size(m5, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1_5: {W.Size(m5, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2_5: {W.Size(m5, 2) == Some{sz2} : Maybe<&2, U32>},
  +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  hspl: Sigma<&2, &2, Tr.Tree<Word(32n)>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  BootGrow(c, m, pc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, gs, xs, qs, most):
  (+tws, (+tcs, +hat_b)) = hspl
  -t3 = U32.div(szb, 16384)
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most)
  +t2 = Hs.Resize.of2(m5, b, q2, tws, tcs)
  -t1 = Hs.Resize(m5, 0, U32.mul(q2, 16384), tws, tcs)
  +m_res = t2
  -t4 = Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc)
  +m6 = Sv.Spirv.with_control(m_res, 4, q2)
  +bne3 = Q.eq.sym(b, 3, False{}, Q.lt.ne(b, 3, hb))
  +r4_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 3, 4), Me.Read(m5, 3, 4), Some{two}, Hs.resize.read.other(m5, b, 3, 4, U32.mul(q2, 16384), tws, tcs, bne3), r4_5)
  {\{True: e0t => \{Tuple: +szg => \{Tuple: hszg => hltg => \{Tuple: k6 => \{Tuple: k7 => \{Tuple: k8 => \{Tuple: k9 => k10 => (+eb0 : {0 == b : U32} = Q.eq.of(0, b, e0t); +hat0 : {Mm.Buffers.at(m5, 0) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>} = (%Equal.sym(U32, 0, b, eb0) : {Mm.Buffers.at(m5, _) == Some{Mm.Buffer{szb, tws, tcs}} : Maybe<&2, Mm.Buffer>}; hat_b); +emres0 : {m_res == t1 : Mm.Buffers} = (%Equal.sym(U32, 0, b, eb0) : {m_res == Hs.Resize(m5, _, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers}; {==}); +hsz_res0 : {W.Size(m_res, 0) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>} = (%Equal.sym(Mm.Buffers, m_res, t1, emres0) : {W.Size(_, 0) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>}; Hs.resize.size.same(m5, 0, U32.mul(q2, 16384), tws, tcs)); +esz : {szb == szg : U32} = K.some.inj(U32, szb, szg, (%hat0 : {Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), _) == Some{szg} : Maybe<&2, U32>}; hszg)); +g_res : Lo.Big(m_res) = (U32.mul(q2, 16384), (hsz_res0, Q.lt.le.trans(16383, szb, U32.mul(q2, 16384), (%Equal.sym(U32, szb, szg, esz) : K.Yes(U32.is_lt(16383, _)); hltg), q2_le))); +one_res : Ov.Reads(m_res, 0, 1, 0) = (%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 1, 0); Hs.resize.read.same(m5, 0, 1, 0, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, one5)); +r5_res : Ov.Reads(m_res, 0, 5, 0) = (%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 5, 0); Hs.resize.read.same(m5, 0, 5, 0, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, r5_5)); +hkept_res : t4 = ((%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 6, U32.add(pc, 4)); Hs.resize.read.same(m5, 0, 6, U32.add(pc, 4), szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k6)), ((%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 7, fp); Hs.resize.read.same(m5, 0, 7, fp, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k7)), ((%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 8, alt); Hs.resize.read.same(m5, 0, 8, alt, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k8)), ((%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 9, sp); Hs.resize.read.same(m5, 0, 9, sp, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k9)), (%Equal.sym(Mm.Buffers, m_res, t1, emres0) : Ov.Reads(_, 0, 10, acc); Hs.resize.read.same(m5, 0, 10, acc, szb, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k10)))))); boot.grow.fin(c, m, m5, m_res, m6, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, szb, q2, sz0, sz1, sz2, tws, tcs, gs, xs, qs, most, hb, hk, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g_res, one_res, r5_res, r4_res, hkept_res, hat_b, Equal.cong(U32, U32, o => Sv.Spirv.grown(Sv.Spirv.answer(gs), o, req, most), old, t3, Equal.sym(U32, t3, old, eold)), {==}, {==})); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{False: +e0f => g52 => \{Tuple: k6 => \{Tuple: k7 => \{Tuple: k8 => \{Tuple: k9 => k10 => (+g_res = Lo.big.move(m5, m_res, g52, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {W.Size(_, 0) == W.Size(m5, 0) : Maybe<&2, U32>}; Hs.resize.size.other(m5, b, 0, U32.mul(q2, 16384), tws, tcs, e0f))); +one_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 1), Me.Read(m5, 0, 1), Some{0}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 1) == Me.Read(m5, 0, 1) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 1, U32.mul(q2, 16384), tws, tcs, e0f)), one5); +r5_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 5), Me.Read(m5, 0, 5), Some{0}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 5) == Me.Read(m5, 0, 5) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 5, U32.mul(q2, 16384), tws, tcs, e0f)), r5_5); +hkept_res : t4 = (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 6), Me.Read(m5, 0, 6), Some{U32.add(pc, 4)}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 6) == Me.Read(m5, 0, 6) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 6, U32.mul(q2, 16384), tws, tcs, e0f)), k6), (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 7), Me.Read(m5, 0, 7), Some{fp}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 7) == Me.Read(m5, 0, 7) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 7, U32.mul(q2, 16384), tws, tcs, e0f)), k7), (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 8), Me.Read(m5, 0, 8), Some{alt}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 8) == Me.Read(m5, 0, 8) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 8, U32.mul(q2, 16384), tws, tcs, e0f)), k8), (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 9), Me.Read(m5, 0, 9), Some{sp}, (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 9) == Me.Read(m5, 0, 9) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 9, U32.mul(q2, 16384), tws, tcs, e0f)), k9), (%k10 : {Me.Read(m_res, 0, 10) == _ : Maybe<&2, U32>}; (%Equal.sym(Mm.Buffers, m_res, t2, {==}) : {Me.Read(_, 0, 10) == Me.Read(m5, 0, 10) : Maybe<&2, U32>}; Hs.resize.read.other(m5, b, 0, 10, U32.mul(q2, 16384), tws, tcs, e0f))))))); boot.grow.fin(c, m, m5, m_res, m6, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, szb, q2, sz0, sz1, sz2, tws, tcs, gs, xs, qs, most, hb, hk, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g_res, one_res, r5_res, r4_res, hkept_res, hat_b, Equal.cong(U32, U32, o => Sv.Spirv.grown(Sv.Spirv.answer(gs), o, req, most), old, t3, Equal.sym(U32, t3, old, eold)), {==}, {==})); \{}}; \{}}; \{}}; \{}}; \{}}} : @is02: Bool -> @+e02: {U32.is_eq(0, b) == is02 : Bool} -> @+g52: Lo.Big(m5) -> @hkept2: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc) -> BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, gs, xs, qs, most)}(U32.is_eq(0, b), {==}, g5, hkept)

# Stop(5, End()) -> Outcome.out_of_memory
def Stop5Instr() -> Cd.Instr:
  Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}

def BootOom.of(+bound: Nat, -c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.end.of2() : Md.Cfg})>

def boot.oom.weaken(+b1: Nat, +b2: Nat, +c: Md.Cfg, +most: U32, hle: L.Le(b1, b2), h: BootOom.of(b1, c, most)) -> BootOom.of(b2, c, most):
  (+k, (hk, ec)) = h
  (k, (K.le.trans(k, b1, b2, hk, hle), ec))

def stop5.ins(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Stop5Instr(), Nil{}}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 70, 0, 5, De.Pack.number(), 0, De.Pack.number(), 0):
  (+hc, _) = hb
  +w0 = De.Pack.number()
  +e5 = Sexp.number.k(n, 5)
  +hc2 : De.Code([w0, 0, 0, 5], m, pc) = (%e5 : De.Code([w0, 0, 0, _], m, pc); code.link4(n, w0, 0, 0, Cd.Word32.k{5}, m, pc, hc))
  +hxy = Bl.any.arg(w0, 0, 0, 5, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %e5 : S.Ins(m, pc, fp, 70, 0, _, w0, 0, w0, 0)
  De.instr(m, pc, fp, Ma.Op.host{}, Cd.Ref.mode(Cd.Ref.any{}, at), Te.mode.any(at), 0, Cd.Word32.k{5}, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

# Test(no{lt}, Reg.answer(), Const(k_req, 0), d)
def test.ans.ins(+k_req: U32, +d: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +ans: U32,
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 129, 0, d, ans, 0, k_req, 0):
  (hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Lk.Reg.answer(), at)
  +my = Cd.Ref.mode(Cd.Const(k_req, 0), U32.add(at, 0))
  +hx : O.Arg(O.Mode.reg{}, 2, 0, pc, fp, m, ans, 0) = (r4c, r5)
  +hy = Bl.const.arg(Cd.Word32.k{k_req}, Cd.Word32.k{0}, Nil{}, n, m, U32.add(at, 0), 0, pc, fp, kc,
    (%Equal.sym(U32, U32.add(at, 0), at, H.u32.add.zero(at)) : {U32.add(pc, _) == kc : U32}; Bl.u32.sub.cancel(pc, kc)), hk)
  +ek = Sexp.number.k(n, k_req)
  +e0 = Sexp.number.k(n, 0)
  +ed = Sexp.number.k(n, d)
  %ed : S.Ins(m, pc, fp, 129, 0, _, ans, 0, k_req, 0)
  De.instr(m, pc, fp, Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{d}, Nil{}, n, O.Mode.reg{}, O.Mode.const{}, ans, 0, k_req, 0, {==}, {==}, {==}, hc, hx,
    (%ek : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, _, 0); %e0 : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, Re.Number(n, Cd.Word32.k{k_req}), _); hy))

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
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  +nsz0 = Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)
  +nsz1 = Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)
  +nsz2 = Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 5n),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(SameBuf2(m, m_fin),
          K.P2(Aw.Calm(m_fin, two),
            K.P2(Ov.Reads(m_fin, 0, 4, q2),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2({W.Size(m_fin, 0) == Some{nsz0} : Maybe<&2, U32>},
                  K.P2({W.Size(m_fin, 1) == Some{nsz1} : Maybe<&2, U32>},
                    K.P2({W.Size(m_fin, 2) == Some{nsz2} : Maybe<&2, U32>},
                      K.P2(GrowBridge(m, m_fin, b, q2),
                        K.P2(Bl.Block(Out.xs(r), n, m_fin, U32.add(pc, 8), U32.add(kc, 6)),
                          Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, Te.rest.of2(gs), xs, qs))))))))))))>>

def boot.pages.ask.tested(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +m1: Mm.Buffers, +k1: Nat,
  +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +k_req: U32, +d: U32, +sz0: U32, +sz1: U32, +sz2: U32, +r: Cd.Out,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +s3_1: Bl.Same3(m, m1), +s2_1: SameBuf2(m, m1), nz: K.Yes(U32.is_ne(fp, 0)),
  +hsz0_1: {W.Size(m1, 0) == Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)} : Maybe<&2, U32>},
  +hsz1_1: {W.Size(m1, 1) == Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)} : Maybe<&2, U32>},
  +hsz2_1: {W.Size(m1, 2) == Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)} : Maybe<&2, U32>},
  hbr1: GrowBridge(m, m1, b, q2),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), d)),
  hbl_r: Bl.Block(Out.xs(r), n, m, U32.add(pc, 8), U32.add(kc, 6)),
  htest: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(L.Le(k2, 2n), K.P2(Lo.Lows(ws2, m1, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, q2), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps.of3(k2, k1, c, most), m2, Bool.pick(U32, U32.is_lt(q2, k_req), U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4)), fp, alt, sp, two, acc, Te.rest.of2(gs), xs, qs))))))>>>) ->
  Bool.pick(Data, U32.is_lt(q2, k_req), BootOom.of(8n, c, most), AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, gs, xs, qs, most)):
  (+k2, (+m2, (+ws2, (+hk2, (+lw2, (+hcalm2, (r4c2, (r5_2, hat2)))))))) = htest
  -t3 = BootOom.of(8n, c, most)
  +t2 = Te.rest.of2(gs)
  +t1 = Md.Steps.of3(k2, k1, c, most)
  {\{True: elt => hat_t => (+s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws2, m1, m2, lw2), s3_1); {\{Tuple: +kc_s => hstop_bl => {\{Tuple: +k3 => \{Tuple: hk3 => ec3 => (+k12 = Nat.add(k1, k2); (Nat.add(k12, k3), (Li.le.sum(k12, 5n, k3, 3n, Li.le.sum(k1, 3n, k2, 2n, hk1, hk2), hk3), Equal.trans(Md.Cfg, Md.Steps.of2(k12, k3, c, most), Md.Steps.of3(k3, k12, c, most), Md.end.of2(), Hs.steps.add(k12, k3, c, most), (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), t1, Hs.steps.add(k1, k2, c, most)) : {Md.Steps(k3, _, most) == Md.end.of2() : Md.Cfg}; ec3))))); \{}}; \{}} : @hoom2: BootOom.of(3n, t1, most) -> t3}((+w0 = De.Pack.number(); Hs.serve.oom(t1, m2, U32.add(U32.add(pc, 4), d), fp, alt, sp, two, acc, w0, w0, t2, xs, qs, most, Hs.host.serve(t1, m2, U32.add(U32.add(pc, 4), d), fp, alt, sp, two, acc, 5, w0, 0, w0, 0, t2, xs, qs, most, hcalm2, r5_2, nz, hat_t, +m12 => ws0 => l0 => stop5.ins(n, m12, U32.add(U32.add(pc, 4), d), kc_s, fp, Bl.block.same3(Con{Stop5Instr(), Nil{}}, n, m2, m12, U32.add(U32.add(pc, 4), d), kc_s, Bl.same3.low(ws0, m2, m12, l0), hstop_bl)))))); \{}} : @hstop22: StopAt(n, m2, U32.add(U32.add(pc, 4), d)) -> t3}(stop.same3(n, m, m2, U32.add(U32.add(pc, 4), d), s3_all, hstop))); \{False: elt => hat_f => (+s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws2, m1, m2, lw2), s3_1); +s2_all = same2.trans(m, m1, m2, s2_1, same2.low(ws2, m1, m2, lw2)); +hbr2 = {\{Tuple: m5 => \{Tuple: ws_pre => \{Tuple: +m_res => \{Tuple: +ws_post => \{Tuple: tws => \{Tuple: tcs => \{Tuple: l_pre => \{Tuple: emres => l_post => (m5, (ws_pre, (m_res, (List.append(&2, Lo.Low, ws_post, ws2), (tws, (tcs, (l_pre, (emres, Lo.join(ws_post, ws2, m_res, m1, m2, l_post, lw2))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hbr12: GrowBridge(m, m1, b, q2) -> GrowBridge(m, m2, b, q2)}(hbr1); +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} = Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==}); (Nat.add(k1, k2), (m2, (Li.le.sum(k1, 3n, k2, 2n, hk1, hk2), (s3_all, (s2_all, (hcalm2, (r4c2, (r5_2, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m1, 0), Some{Bool.pick(U32, U32.is_eq(0, b), U32.mul(q2, 16384), sz0)}, Lo.size(ws2, m1, m2, 0, lw2), hsz0_1), (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{Bool.pick(U32, U32.is_eq(1, b), U32.mul(q2, 16384), sz1)}, Lo.size(ws2, m1, m2, 1, lw2), hsz1_1), (Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), Some{Bool.pick(U32, U32.is_eq(2, b), U32.mul(q2, 16384), sz2)}, Lo.size(ws2, m1, m2, 2, lw2), hsz2_1), (hbr2, (Bl.block.same3(Out.xs(r), n, m, m2, U32.add(pc, 8), U32.add(kc, 6), s3_all, hbl_r), %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), t1, Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc, 8), fp, alt, sp, two, acc, t2, xs, qs); %epc8 : Aw.At(t1, m2, _, fp, alt, sp, two, acc, t2, xs, qs); hat_f)))))))))))))); \{}}} : @lt2: Bool -> @+elt: {U32.is_lt(q2, k_req) == lt2 : Bool} -> @hat22: Aw.At(t1, m2, Bool.pick(U32, lt2, U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4)), fp, alt, sp, two, acc, t2, xs, qs) -> Bool.pick(Data, lt2, t3, AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, gs, xs, qs, most))}(U32.is_lt(q2, k_req), {==}, hat2)

def boot.pages.ask.grown(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +q2: U32, +k_req: U32, +sz0: U32, +sz1: U32, +sz2: U32, r: Cd.Out,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +nz: K.Yes(U32.is_ne(fp, 0)),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), 1), 2n))),
  hbl_test0: Bl.Block(Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, r)), n, m, U32.add(pc, 4), U32.add(kc, 4)),
  hbl_r: Bl.Block(Out.xs(r), n, m, U32.add(pc, 8), U32.add(kc, 6)),
  hgrow: BootGrow(c, m, pc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, gs, xs, qs, most)) ->
  Bool.pick(Data, U32.is_lt(q2, k_req), BootOom.of(8n, c, most), AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, q2, sz0, sz1, sz2, r, gs, xs, qs, most)):
  match r hstop hbl_test0 hbl_r:
    case Cd.Out{+cnt, +t, +xs_r} hstop0 hbl_t0 hbl_r0:
      (+k1, (+m1, (hk1, (+s3_1, (s2_1, (hcalm1, (r4c1, (r5_1, (hsz0_1, (hsz1_1, (hsz2_1, (hbr1, hat1)))))))))))) = hgrow
      +t3 = Md.Steps(k1, c, most)
      +t2 = Te.rest.of2(gs)
      +d = U32.shln(U32.sub(U32.inc(cnt), 1), 2n)
      -t1 = Bool.pick(U32, U32.is_lt(q2, k_req), U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4))
      +rest1 = Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, r))
      +hbl_test1 = Bl.block.same3(rest1, n, m, m1, U32.add(pc, 4), U32.add(kc, 4), s3_1, hbl_t0)
      boot.pages.ask.tested(c, n, m, m1, k1, pc, kc, fp, alt, sp, two, acc, b, q2, k_req, d, sz0, sz1, sz2, r, gs, xs, qs, most,
        hk1, s3_1, s2_1, nz, hsz0_1, hsz1_1, hsz2_1, hbr1, hstop0, hbl_r0,
        {\{Tuple: +k12 => (+t4 = Md.Steps.of3(k12, k1, c, most); \{Tuple: +m22 => \{Tuple: +ws2 => \{Tuple: left => \{Tuple: b3 => \{Tuple: ts => \{Tuple: hk12 => \{Tuple: +lw => \{Tuple: hcalm2 => \{Tuple: +r4c2 => \{Tuple: +r5_2 => hup => (+hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 0, Cd.Word32.k{d}}, xs_r}, n, m1, m22, U32.add(pc, 4), U32.add(kc, 4), Bl.same3.low(ws2, m1, m22, lw), hbl_test1); +hins = test.ans.ins(k_req, d, xs_r, n, m22, U32.add(pc, 4), U32.add(kc, 4), fp, q2, r4c2, r5_2, hbl2); hturn = Mt.turn(1, True{}, U32.is_lt(q2, k_req), q2, 0, k_req, 0, m22, two, U32.add(pc, 4), fp, alt, sp, acc, 0, d, hins, Mt.lt(q2, 0, k_req, 0, m22, True{}, two, U32.add(pc, 4), fp, alt, sp, acc, 0, d), ({==}, ({==}, ({==}, {==})))); +hat2 = Aw.going(t4, left, two, U32.add(pc, 4), fp, alt, sp, acc, m22, Mt.Next(True{}, U32.is_lt(q2, k_req), U32.add(pc, 4), d), fp, alt, sp, acc, m22, b3, ts, t2, xs, qs, most, hup, hturn); (1n+k12, (m22, (ws2, (hk12, (lw, (hcalm2, (r4c2, (r5_2, %Equal.sym(Md.Cfg, Md.Steps(1n+k12, t3, most), Md.Step(t4, most), Sp.steps.succ(k12, t3, most)) : Aw.At(_, m22, t1, fp, alt, sp, two, acc, t2, xs, qs); %By.bool(U32.is_lt(q2, k_req), b2 => {Mt.Next(True{}, b2, U32.add(pc, 4), d) == Bool.pick(U32, b2, U32.add(U32.add(pc, 4), d), U32.add(U32.add(pc, 4), 4)) : U32}, {==}, {==}) : Aw.At(Md.Step(t4, most), m22, _, fp, alt, sp, two, acc, t2, xs, qs); hat2))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @wk2: Woke45(t3, m1, U32.add(pc, 4), fp, alt, sp, two, acc, q2, t2, xs, qs, most) -> Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m23 => Sigma<&2, &2, List<&2, Lo.Low>, ws3 => K.P2(L.Le(k3, 2n), K.P2(Lo.Lows(ws3, m1, m23), K.P2(Aw.Calm(m23, two), K.P2(Ov.Reads(m23, 0, 4, q2), K.P2(Ov.Reads(m23, 0, 5, 0), Aw.At(Md.Steps.of3(k3, k1, c, most), m23, t1, fp, alt, sp, two, acc, t2, xs, qs))))))>>>}(wake45(t3, m1, U32.add(pc, 4), fp, alt, sp, two, acc, q2, t2, xs, qs, most, hcalm1, r4c1, r5_1, nz, hat1)))

def dup.block.mk(-A: Data, -B: Data, -C: Data, +a: A, +b: B, p: K.P2(C, C)) -> K.P2(K.P2(A, K.P2(B, C)), K.P2(A, K.P2(B, C))):
  (t1, t2) = p
  ((a, (b, t1)), (a, (b, t2)))

def dup.block(xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc)) -> K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)):
  match xs h:
    case Nil{} Unit{}:
      (h, h)
    case Con{Cd.Instr{o, x, y, e, d}, rest} Tuple{+c1, Tuple{+c2, tail}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
      dup.block.mk(
        De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e, d, Nil{}), n, Nil{}), m, pc),
        De.Code(De.Link.words(Te4.words.words(mx, my), n, Nil{}), m, kc),
        Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my))),
        c1, c2, dup.block(rest, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my)), tail))

def with.dup.block(-R: Type, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc),
  k: Bl.Block(xs, n, m, pc, kc) -> Bl.Block(xs, n, m, pc, kc) -> R) -> R:
  {\{Tuple: h1 => h2 => k(h1)(h2); \{}} : @p2: K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)) -> R}(dup.block(xs, n, m, pc, kc, h))

# LAW: Pages.ask(b, req, k_req, r) either OOMs (when grown < k_req) or reaches r at pc+8 (when grown >= k_req)
def boot.pages.ask(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +req: U32, +k_req: U32, +old: U32, +szb: U32, +sz0: U32, +sz1: U32, +sz2: U32, r: Cd.Out,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: K.Yes(U32.is_lt(b, 3)),
  +eold: {U32.div(szb, 16384) == old : U32},
  +hszb: {W.Size(m, b) == Some{szb} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  +q2_le: K.Yes(U32.is_le(szb, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), 16384))),
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), +nz: K.Yes(U32.is_ne(fp, 0)),
  hstop: StopAt(n, m, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), 1), 2n))),
  hbl: Bl.Block(Out.xs(Lk.Pages.ask(b, req, k_req, r)), n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Bool.pick(Data, U32.is_lt(Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), k_req),
    BootOom.of(8n, c, most),
    AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most), sz0, sz1, sz2, r, gs, xs, qs, most)):
  match r hstop hbl:
    case Cd.Out{+cnt, +t, +xs_r} hstop0 hbl0:
      -t11 = U32.add(U32.add(pc, 4), 4)
      +t10: O.Mode = O.Mode.const{}
      +t8: Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Const(req, 0), 0, Cd.Word32.k{4}}
      +t7: Cd.Word32 = Cd.Word32.k{b}
      +t4 = words.k(req, n)
      +t3: Cd.Word32 = Cd.Word32.k{0}
      -t9 = De.Link.words([t7, t3, Cd.Word32.k{req}, t3], n, Nil{})
      -t2 = Bl.Block(Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, Cd.Out{cnt, t, xs_r})), n, m, U32.add(pc, 4), U32.add(kc, 4))
      +t1 = Sv.Spirv.grown(Sv.Spirv.answer(gs), old, req, most)
      +r0 : Cd.Out = r
      -t5 = AskOk(c, n, m, pc, kc, fp, alt, sp, two, acc, b, t1, sz0, sz1, sz2, r0, gs, xs, qs, most)
      +rest1 = Out.xs(Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(k_req, 0), 1, r0))
      +epc8 : {t11 == U32.add(pc, 8) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==})
      +ekc6 : {U32.add(U32.add(kc, 4), 2) == U32.add(kc, 6) : U32} =
        Gr.eq([], [kc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{2}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{6}}, {==})
      with.dup.block(Bool.pick(Data, U32.is_lt(t1, k_req),
          BootOom.of(8n, c, most),
          t5),
        Out.xs(Lk.Pages.ask(b, req, k_req, r0)), n, m, pc, kc, hbl0, hbl0_a => hbl0_b =>
          with.dup.block(Bool.pick(Data, U32.is_lt(t1, k_req),
              BootOom.of(8n, c, most),
              t5),
            rest1, n, m, U32.add(pc, 4), U32.add(kc, 4), {\{Tuple: _ => \{Tuple: _ => hbl_t => hbl_t; \{}}; \{}} : @hbl0_a2: Bl.Block(Out.xs(Lk.Pages.ask(b, req, k_req, Cd.Out{cnt, t, xs_r})), n, m, pc, kc) -> t2}(hbl0_a), hbl_t_a => hbl_t_b =>
              hbl_r : Bl.Block(xs_r, n, m, U32.add(pc, 8), U32.add(kc, 6)) =
                (%epc8 : Bl.Block(xs_r, n, m, _, U32.add(kc, 6));
                 %ekc6 : Bl.Block(xs_r, n, m, t11, _);
                 {\{Tuple: _ => \{Tuple: _ => hbl_r2 => hbl_r2; \{}}; \{}} : @hbl_t2: t2 -> Bl.Block(xs_r, n, m, t11, U32.add(U32.add(kc, 4), 2))}(hbl_t_a))
              boot.pages.ask.grown(c, n, m, pc, kc, fp, alt, sp, two, acc, b, t1, k_req, sz0, sz1, sz2, r0, gs, xs, qs, most,
                nz, hstop0, hbl_t_b, hbl_r,
                {\{Tuple: k => \{Tuple: +m5 => \{Tuple: +ws1 => \{Tuple: ts => \{Tuple: hk2 => \{Tuple: ec => \{Tuple: +l1 => \{Tuple: g5 => \{Tuple: one5 => \{Tuple: r5_5 => \{Tuple: r4_5 => hkept => (+hszb5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, b), W.Size(m, b), Some{szb}, Lo.size(ws1, m, m5, b, l1), hszb); +hsz0_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 0), W.Size(m, 0), Some{sz0}, Lo.size(ws1, m, m5, 0, l1), hsz0); +hsz1_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 1), W.Size(m, 1), Some{sz1}, Lo.size(ws1, m, m5, 1, l1), hsz1); +hsz2_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 2), W.Size(m, 2), Some{sz2}, Lo.size(ws1, m, m5, 2, l1), hsz2); boot.grow.split(c, m, m5, ws1, ts, k, pc, fp, alt, sp, two, acc, b, req, old, szb, sz0, sz1, sz2, gs, xs, qs, most, hb, hk2, eold, q2_le, nz, ec, l1, hsz0_5, hsz1_5, hsz2_5, g5, one5, r5_5, r4_5, hkept, Hs.buf.split(Mm.Buffers.at(m5, b), szb, hszb5))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hsrv2: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 4, b, req, gs, xs, qs, most) -> BootGrow(c, m, pc, fp, alt, sp, two, acc, b, t1, sz0, sz1, sz2, gs, xs, qs, most)}(Hs.host.serve(c, m, pc, fp, alt, sp, two, acc, 4, b, 0, req, 0, gs, xs, qs, most, hcalm, r5, nz, hat, +m1 => ws0 => l0 => (-t6 = De.Code(t4, m1, U32.add(kc, U32.from_nat(List.length(&2, U32, words.k(b, n))))); {\{Tuple: hc => \{Tuple: hk => _ => (+at = U32.sub(kc, pc); +mx = Cd.Ref.mode(Cd.Const(b, 0), at); +a2 = U32.add(at, 2); +my = Cd.Ref.mode(Cd.Const(req, 0), a2); +ew_app : {t9 == List.append(&2, U32, words.k(b, n), t4) : List<&2, U32>} = Equal.trans(List<&2, U32>, t9, De.Link.words([t7, t3], n, t4), List.append(&2, U32, words.k(b, n), t4), Bl.link.append([t7, t3], [Cd.Word32.k{req}, t3], n, Nil{}), Bl.link.words.app([t7, t3], n, t4)); +hk_split = Bl.code.split(words.k(b, n), t4, m1, kc, (%ew_app : De.Code(_, m1, kc); hk)); +hkx = K.p2.fst(De.Code(words.k(b, n), m1, kc), t6, hk_split); +hky0 = K.p2.snd(De.Code(words.k(b, n), m1, kc), t6, hk_split); +elen2 : {List.length(&2, U32, words.k(b, n)) == 2n : Nat} = La.link.len.nil([t7, t3], n); +hky : De.Code(t4, m1, U32.add(kc, 2)) = (%elen2 : De.Code(t4, m1, U32.add(kc, U32.from_nat(_))); hky0); +hx = Bl.const.arg(t7, t3, Nil{}, n, m1, at, 0, pc, fp, kc, Bl.u32.sub.cancel(pc, kc), hkx); +hy = Bl.const.arg(Cd.Word32.k{req}, t3, Nil{}, n, m1, a2, 0, pc, fp, U32.add(kc, 2), Bl.u32.sub.cancel.off(pc, kc, 2), hky); +e1 = Sexp.number.k(n, b); +e2 = Sexp.number.k(n, 0); +e3 = Sexp.number.k(n, req); +e4 = Sexp.number.k(n, 4); %e4 : S.Ins(m1, pc, fp, 70, 0, _, b, 0, req, 0); De.instr(m1, pc, fp, Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, n, t10, t10, b, 0, req, 0, {==}, {==}, {==}, hc, (%e1 : O.Arg(t10, at, 0, pc, fp, m1, _, 0); %e2 : O.Arg(t10, at, 0, pc, fp, m1, Re.Number(n, t7), _); hx), (%e3 : O.Arg(t10, a2, 0, pc, fp, m1, _, 0); %e2 : O.Arg(t10, a2, 0, pc, fp, m1, Re.Number(n, Cd.Word32.k{req}), _); hy))); \{}}; \{}} : @hb2: Bl.Block(Con{t8, rest1}, n, m1, pc, kc) -> S.Ins(m1, pc, fp, 70, 0, 4, b, 0, req, 0)}(Bl.block.same3(Con{t8, rest1}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl0_b))))))))

# Reg.put(i, Const(lo, hi)) and Reg.put(i, Reg.answer())
def reg.const.ins(+i: U32, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{i}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 58, 0, i, Re.Number(n, lo), Re.Number(n, hi), De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0), U32.sub(kc, pc)):
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.const{lo, hi}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 2))
  +w0 = De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0)
  +ei = Sexp.number.k(n, i)
  +hc2 : De.Code([w0, at, 0, i], m, pc) = (%ei : De.Code([w0, at, 0, _], m, pc); code.link4(n, w0, at, 0, Cd.Word32.k{i}, m, pc, hc))
  +hx = Bl.const.arg(lo, hi, Nil{}, n, m, at, 0, pc, fp, kc, Bl.u32.sub.cancel(pc, kc), hk)
  +hy = Bl.any.arg(w0, at, 0, i, m, 0, pc, fp, hc2)
  %ei : S.Ins(m, pc, fp, 58, 0, _, Re.Number(n, lo), Re.Number(n, hi), w0, at)
  De.instr(m, pc, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{i}, Nil{}, n, O.Mode.const{}, O.Mode.const{}, Re.Number(n, lo), Re.Number(n, hi), w0, at, {==}, {==}, {==}, hc, hx, hy)

def reg.ans.ins(+i: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +ans: U32,
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{i}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 58, 0, i, ans, 0, De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0), 2):
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Lk.Reg.answer(), at)
  +my = Te.mode.any(at)
  +w0 = De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0)
  +ei = Sexp.number.k(n, i)
  +hc2 : De.Code([w0, 2, 0, i], m, pc) = (%ei : De.Code([w0, 2, 0, _], m, pc); code.link4(n, w0, 2, 0, Cd.Word32.k{i}, m, pc, hc))
  +hx : O.Arg(O.Mode.reg{}, 2, 0, pc, fp, m, ans, 0) = (r4c, r5)
  +hy = Bl.any.arg(w0, 2, 0, i, m, 0, pc, fp, hc2)
  %ei : S.Ins(m, pc, fp, 58, 0, _, ans, 0, w0, 2)
  De.instr(m, pc, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{i}, Nil{}, n, O.Mode.reg{}, O.Mode.const{}, ans, 0, w0, 2, {==}, {==}, {==}, hc, hx, hy)

def can.ctl.slot(+m: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +g: Lo.Big(m),
  +hlt: K.Yes(U32.is_lt(U32.add(St.At(k), 1), 16383)),
  +hlt0: K.Yes(U32.is_lt(St.At(k), 16383))) -> W.Can.two(m, 0, St.At(k), lo, hi):
  W.puts.can(m, 0, St.At(k), lo, hi, Lo.big.in(m, St.At(k), g, hlt0), Lo.big.in(m, U32.add(St.At(k), 1), g, hlt))

def ctl.slot.lt0(+i: Nat, +hi_hi: Li.Le(i, 19n)) -> K.Yes(U32.is_lt(St.At(i), 16383)):
  +t1: Li.Hy = Li.F{Li.V{0n}, Li.C{19n}}
  +h39 : K.Yes(U32.is_lt(St.At(i), 39)) =
    (%Equal.sym(U32, St.At(i), Gr.U(Nat.double(i)), St.at.u(i)) : K.Yes(U32.is_lt(_, 39));
     Nu.lt.yes(Nat.double(i), 39n, Nu.small(31n, Nat.double(i), {==}, N.fits.le(31n, Nat.double(i), 38n,
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(_, 38n);
        Li.le([i], [t1, t1], Li.P{Li.V{0n}, Li.V{0n}}, Li.C{38n}, (hi_hi, (hi_hi, {==})))), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, 39n);
        Li.le([i], [t1, t1], Li.p.C7(), Li.C{39n}, (hi_hi, (hi_hi, {==}))))))
  Q.lt.trans(St.At(i), 39, 16383, h39, {==})

def ctl.slot.lt1(+i: Nat, +hi_hi: Li.Le(i, 19n)) -> K.Yes(U32.is_lt(U32.add(St.At(i), 1), 16383)):
  +t1: Li.Hy = Li.F{Li.V{0n}, Li.C{19n}}
  +h40 : K.Yes(U32.is_lt(U32.add(St.At(i), 1), 40)) =
    (%Equal.sym(U32, U32.add(St.At(i), 1), Gr.U(1n+Nat.double(i)), St.at.next.u(i)) : K.Yes(U32.is_lt(_, 40));
     Nu.lt.yes(1n+Nat.double(i), 40n, Nu.small(31n, 1n+Nat.double(i), {==}, N.fits.le(31n, 1n+Nat.double(i), 39n,
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(1n+_, 39n);
        Li.le([i], [t1, t1], Li.p.C7(), Li.C{39n}, (hi_hi, (hi_hi, {==})))), {==})), {==},
       (%Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Q.twice(i)) : Li.Le(2n+_, 40n);
        Li.le([i], [t1, t1], Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.V{0n}}}, Li.C{40n}, (hi_hi, (hi_hi, {==}))))))
  Q.lt.trans(U32.add(St.At(i), 1), 40, 16383, h40, {==})

def calm.big(+m: Mm.Buffers, +two: U32, h: Aw.Calm(m, two)) -> Lo.Big(m):
  (g, _) = h
  g

def boot.reg.const.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +lo: Cd.Word32, +hi: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi_lo: Li.Le(6n, i), +hi_hi: Li.Le(i, 19n),
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: K.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), Re.Number(n, lo), Re.Number(n, hi), m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 4, ans) -> Ov.Reads(m3, 0, 5, 0) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  +t2 = Re.Number(n, hi)
  +t1 = Re.Number(n, lo)
  {\{Tuple: +k1 => \{Tuple: +m22 => \{Tuple: +ws2 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk1 => \{Tuple: +lw => \{Tuple: +hcalm2 => \{Tuple: r4c2 => \{Tuple: r5_2 => hup => (+g2 = calm.big(m22, two, hcalm2); {\{Tuple: +m32 => +hp => (+hfi : K.Yes(N.fits(31n, i)) = N.fits.le(31n, i, 19n, hi_hi, {==}); +hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.const{lo, hi}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m22, pc, kc, Bl.same3.low(ws2, m, m22, lw), hbl); +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 1, 1, 0); +y2 = U32.sub(kc, pc); +hins = reg.const.ins(U32.from_nat(i), lo, hi, rest, n, m22, pc, kc, fp, hbl2); hturn = D.none(58, two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), t1, t2, y1, y2, m22, False{}, U32.add(pc, 4), fp, alt, sp, acc, U32.from_nat(i), t1, t2, fp, m32, hins, Ch.set(two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), t1, t2, y1, y2, m22, m32, hp), ({==}, {==})); +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m22, U32.add(pc, 4), fp, alt, sp, acc, m32, b, ts, gs, xs, qs, most, hup, hturn); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m22, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m22, 0, St.At(i), t1, t2, m32, hp, {==}), Bl.same3.low(ws2, m, m22, lw)); +hne2 = K.lt.ne(2n, i, K.le.lt(2n, i, Li.le([i], [Li.F{Li.C{6n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (hi_lo, {==})))); +r4c3 = Equal.trans(Maybe<&2, U32>, Me.Read(m32, 0, 4), Me.Read(m22, 0, 4), Some{ans}, W.puts.other(m22, 0, St.At(i), t1, t2, m32, 0, 4, hp, St.apart.at.ll(0, i, 2n, hfi, {==}, hne2), St.apart.at.hl(0, i, 2n, hfi, {==})), r4c2); +r5_3 = Equal.trans(Maybe<&2, U32>, Me.Read(m32, 0, 5), Me.Read(m22, 0, 5), Some{0}, W.puts.other(m22, 0, St.At(i), t1, t2, m32, 0, 5, hp, St.apart.at.lh(0, i, 2n, hfi, {==}), St.apart.at.hh(0, i, 2n, hfi, {==}, hne2)), r5_2); go(1n+k1)(m22)(m32)(ws2)(hk1)(lw)(hp)(s3_all)(St.calm.put.ctl(m22, i, t1, t2, m32, two, hp, hfi, hi_lo, hcalm2))(r4c3)(r5_3)( %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step.Steps(k1, c, most), Sp.steps.succ(k1, c, most)) : Aw.At(_, m32, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs); hat3)); \{}} : @hcan2: W.Can.two(m22, 0, St.At(i), t1, t2) -> R}(can.ctl.slot(m22, i, t1, t2, g2, ctl.slot.lt1(i, hi_hi), ctl.slot.lt0(i, hi_hi)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most) -> R}(wake45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most, hcalm, r4c, r5, nz, hat))

def boot.reg.ans.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ans: U32, +i: Nat, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi_lo: Li.Le(6n, i), +hi_hi: Li.Le(i, 19n),
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: K.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), ans, 0, m3) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 5, 0) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  {\{Tuple: +k1 => \{Tuple: +m22 => \{Tuple: +ws2 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk1 => \{Tuple: +lw => \{Tuple: +hcalm2 => \{Tuple: r4c2 => \{Tuple: +r5_2 => hup => (+g2 = calm.big(m22, two, hcalm2); {\{Tuple: +m32 => +hp => (+hfi : K.Yes(N.fits(31n, i)) = N.fits.le(31n, i, 19n, hi_hi, {==}); +hbl2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m22, pc, kc, Bl.same3.low(ws2, m, m22, lw), hbl); +y1 = De.Pack(Ma.Op.number(Ma.Op.set{}), 3, 1, 0); +hins = reg.ans.ins(U32.from_nat(i), rest, n, m22, pc, kc, fp, ans, r4c2, r5_2, hbl2); hturn = D.none(58, two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), ans, 0, y1, 2, m22, False{}, U32.add(pc, 4), fp, alt, sp, acc, U32.from_nat(i), ans, 0, fp, m32, hins, Ch.set(two, pc, fp, alt, sp, acc, 0, U32.from_nat(i), ans, 0, y1, 2, m22, m32, hp), ({==}, {==})); +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m22, U32.add(pc, 4), fp, alt, sp, acc, m32, b, ts, gs, xs, qs, most, hup, hturn); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m22, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m22, 0, St.At(i), ans, 0, m32, hp, {==}), Bl.same3.low(ws2, m, m22, lw)); +hne2 = K.lt.ne(2n, i, K.le.lt(2n, i, Li.le([i], [Li.F{Li.C{6n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (hi_lo, {==})))); +r5_3 = Equal.trans(Maybe<&2, U32>, Me.Read(m32, 0, 5), Me.Read(m22, 0, 5), Some{0}, W.puts.other(m22, 0, St.At(i), ans, 0, m32, 0, 5, hp, St.apart.at.lh(0, i, 2n, hfi, {==}), St.apart.at.hh(0, i, 2n, hfi, {==}, hne2)), r5_2); go(1n+k1)(m22)(m32)(ws2)(hk1)(lw)(hp)(s3_all)(St.calm.put.ctl(m22, i, ans, 0, m32, two, hp, hfi, hi_lo, hcalm2))(r5_3)( %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step.Steps(k1, c, most), Sp.steps.succ(k1, c, most)) : Aw.At(_, m32, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs); hat3)); \{}} : @hcan2: W.Can.two(m22, 0, St.At(i), ans, 0) -> R}(can.ctl.slot(m22, i, ans, 0, g2, ctl.slot.lt1(i, hi_hi), ctl.slot.lt0(i, hi_hi)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most) -> R}(wake45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most, hcalm, r4c, r5, nz, hat))

def reg.wd.put.of(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +i: Nat, +w: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi_lo: Li.Le(8n, i), +hi_hi: Li.Le(1n+i, 16n),
  hok: Re.Ok(n, w),
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: K.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  hwc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>,
  hw4: Sigma<&2, &2, U32, ans => Ov.Reads(m, 0, 4, ans)>,
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+lo: U32 -> @+hi: U32 ->
    L.Le(k, 2n) -> Lo.Lows(ws, m, m2) -> W.Put(m2, 0, St.At(i), lo, hi, m3) -> Re.Is(n, w, lo, hi) ->
    Bl.Same3(m, m3) -> Aw.Calm(m3, two) -> Ov.Reads(m3, 0, 5, 0) ->
    Bl.Block(rest, n, m3, U32.add(pc, 4), U32.add(kc, 2)) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  (+wl, (+wh, +er)) = hwc
  (+ans, r4c) = hw4
  -t7: Cd.Word32 = Cd.Word32.k{U32.from_nat(i)}
  -t6 = Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, 2))
  -t5 = Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 2))
  -t4: Cd.Ref = Cd.Ref.const{wl, wh}
  +t3 = Re.Number(n, wh)
  +t2 = Re.Number(n, wl)
  -t1 = De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(t4, U32.sub(kc, pc)), Cd.Mode.words(t5, Nil{})), n, Nil{}), m, kc)
  +hbl_c : Bl.Block(Con{Cd.Instr{Ma.Op.set{}, t4, Cd.Ref.any{}, 0, t7}, rest}, n, m, pc, kc) =
    (%er : Bl.Block(Con{Cd.Instr{Ma.Op.set{}, _, Cd.Ref.any{}, 0, t7}, rest}, n, m, pc, kc); hbl)
  +hbl_rest = K.p2.snd(t1,
    t6,
    K.p2.snd(De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(t4, U32.sub(kc, pc)), t5, Ma.Op.number(Ma.Op.set{}), 0, t7, Nil{}), n, Nil{}), m, pc),
      K.P2(t1,
        t6), hbl_c))
  +hi6 = Li.le([i], [Li.F{Li.C{8n}, Li.V{0n}}], Li.C{6n}, Li.V{0n}, (hi_lo, {==}))
  +hi19 = Li.le([i], [Li.f.V()], Li.V{0n}, Li.C{19n}, (hi_hi, {==}))
  +hre = {(+elo : {t2 == Re.Lo(n, Cd.Wd.ref(w)) : U32} = (%Equal.sym(Cd.Ref, Cd.Wd.ref(w), t4, er) : {t2 == Re.Lo(n, _) : U32}; {==}); +ehi : {t3 == Re.Hi(n, Cd.Wd.ref(w)) : U32} = (%Equal.sym(Cd.Ref, Cd.Wd.ref(w), t4, er) : {t3 == Re.Hi(n, _) : U32}; {==}); {\{Nt.Wd.raw: w2195 => \{Tuple: _ => hbad => _ => _ => Empty.absurd(Re.Is(n, Nt.Wd.raw{w2195}, t2, t3), hbad); \{}}; \{Nt.Wd.flat: _ => _ => _ => _ => _ => Unit{}; \{Nt.Wd.ptr: _ => _ => _ => _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.ctor: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.odd: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.lab: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.rfl: h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.opq: h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.nil: h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.nat: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.word: _ => _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.u32: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.fun: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.exp: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.none: h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.hdr: _ => _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.fwd: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.adr: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.num: _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.slot: _ => _ => h0 => l0 => h1 => (h0, (l0, h1)); \{Nt.Wd.arr: _ => _ => _ => _ => h0 => l0 => h1 => (h0, (l0, h1)); \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @hok2: Re.Ok(n, w2) -> @elo2: {t2 == Re.Lo(n, Cd.Wd.ref(w2)) : U32} -> @ehi2: {t3 == Re.Hi(n, Cd.Wd.ref(w2)) : U32} -> Re.Is(n, w2, t2, t3)}(w, hok, elo, ehi)) : Re.Is(n, w, t2, t3)}
  boot.reg.const.cps(R, c, n, m, pc, kc, fp, alt, sp, two, acc, ans, i, wl, wh, rest, gs, xs, qs, most,
    hi6, hi19, hcalm, r4c, r5, nz, hbl_c, hat,
    k => m2 => +m3 => ws => hk => lw => hp => +s3 => hcalm3 => _ => r5_3 => hat3 =>
      go(k)(m2)(m3)(ws)(t2)(t3)(hk)(lw)(hp)(hre)(s3)(hcalm3)(r5_3)(Bl.block.same3(rest, n, m, m3, U32.add(pc, 4), U32.add(kc, 2), s3, hbl_rest))(hat3))

def app.snoc(xs: List<&2, Nt.Wd>, +w: Nt.Wd, +ys: List<&2, Nt.Wd>) ->
  {List.append(&2, Nt.Wd, Nt.Wds.snoc(xs, w), ys) == List.append(&2, Nt.Wd, xs, Con{w, ys}) : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, rest}:
      %app.snoc(rest, w, ys) : {Con{v, List.append(&2, Nt.Wd, Nt.Wds.snoc(rest, w), ys)} == Con{v, _} : List<&2, Nt.Wd>}
      {==}

def two.u32(+k: Nat) -> {U32.shln(U32.from_nat(k), 1n) == Gr.U(Nat.double(k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.shln(_, 1n) == Gr.U(Nat.double(k)) : U32}
  Nu.left(1n, k)

def two.succ(+k: Nat) -> {U32.shln(U32.from_nat(1n+k), 1n) == U32.add(2, U32.shln(U32.from_nat(k), 1n)) : U32}:
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 1n), Gr.U(Nat.double(1n+k)), two.u32(1n+k)) : {_ == U32.add(2, U32.shln(U32.from_nat(k), 1n)) : U32}
  %Equal.sym(U32, U32.shln(U32.from_nat(k), 1n), Gr.U(Nat.double(k)), two.u32(k)) : {Gr.U(2n+Nat.double(k)) == U32.add(2, _) : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.n{Li.P{Li.C{2n}, Li.V{0n}}}, Gr.G.a{Gr.G.k{2}, Gr.G.n{Li.V{0n}}}, {==})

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

def regs.fill.count(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out) ->
  {Cd.Out.count(Lk.Regs.fill(ws, i, r)) == U32.add(Te.from_nat.of2(ws), Cd.Out.count(r)) : U32}:
  match ws:
    case Nil{}:
      Equal.sym(U32, U32.add(0, Cd.Out.count(r)), Cd.Out.count(r), Gr.eq([], [Cd.Out.count(r)], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==}))
    case Con{w, +rest}:
      -t4 = Cd.Out.count(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r)))
      -t3 = U32.from_nat(1n+List.length(&2, Nt.Wd, rest))
      +t2 = Te.from_nat.of2(rest)
      +t1 = Cd.Out.count(r)
      %Equal.trans(U32, U32.inc(U32.add(t2, t1)),
            U32.add(U32.add(t2, t1), 1),
            U32.add(t3, t1),
            Equal.sym(U32, U32.add(U32.add(t2, t1), 1), U32.inc(U32.add(t2, t1)), U321.add.one(U32.add(t2, t1))),
            (%Equal.sym(U32, t2, Gr.U(List.length(&2, Nt.Wd, rest)), N.u32.from(List.length(&2, Nt.Wd, rest))) :
              {U32.add(U32.add(_, t1), 1) == U32.add(t3, t1) : U32};
             %Equal.sym(U32, t3, Gr.U(1n+List.length(&2, Nt.Wd, rest)), N.u32.from(1n+List.length(&2, Nt.Wd, rest))) :
              {U32.add(U32.add(Gr.U(List.length(&2, Nt.Wd, rest)), t1), 1) == U32.add(_, t1) : U32};
             Gr.eq([List.length(&2, Nt.Wd, rest)], [t1],
               Gr.G.a{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.v{0n}}, Gr.G.k{1}},
               Gr.G.a{Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}, Gr.G.v{0n}}, {==}))) : {t4 == _ : U32}
      %regs.fill.count(rest, U32.inc(i), r) : {t4 == U32.inc(_) : U32}
      out.count.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))

def regs.fill.len(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out) ->
  {List.length(&2, Cd.Instr, Out.xs(Lk.Regs.fill(ws, i, r))) == Nat.add(List.length(&2, Nt.Wd, ws), List.length(&2, Cd.Instr, Out.xs(r))) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{w, +rest}:
      -t1 = List.length(&2, Cd.Instr, Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))))
      %regs.fill.len(rest, U32.inc(i), r) : {t1 == 1n+_ : Nat}
      %out.xs.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r)) : {t1 == List.length(&2, Cd.Instr, _) : Nat}
      {==}

def regs.fill.drop(ws: List<&2, Nt.Wd>, +i: U32, +r: Cd.Out, +k: Nat) ->
  {List.drop(&2, Cd.Instr, Out.xs(Lk.Regs.fill(ws, i, r)), Te.add.of2(ws, k)) == List.drop(&2, Cd.Instr, Out.xs(r), k) : List<&2, Cd.Instr>}:
  match ws:
    case Nil{}:
      {==}
    case Con{w, +rest}:
      -t1 = List.drop(&2, Cd.Instr, Out.xs(Cd.Reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r))), 1n+Te.add.of2(rest, k))
      %regs.fill.drop(rest, U32.inc(i), r, k) : {t1 == _ : List<&2, Cd.Instr>}
      %out.xs.reg.put(i, Cd.Wd.ref(w), Lk.Regs.fill(rest, U32.inc(i), r)) : {t1 == List.drop(&2, Cd.Instr, _, 1n+Te.add.of2(rest, k)) : List<&2, Cd.Instr>}
      {==}

def regs.fill.cps(-R: Type, todo: List<&2, Nt.Wd>, +done: List<&2, Nt.Wd>, +r: Cd.Out, +top: Nat, +pg1: Nat, +pg2: Nat,
  +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi_end: Li.Le(Nat.add(Nat.add(List.length(&2, Nt.Wd, done), 8n), List.length(&2, Nt.Wd, todo)), 16n),
  hok: AllOk(todo, n),
  hdone: St.Words(done, n, m, 0, 8n),
  +hcalm: Aw.Calm(m, two), hroom: Fr.Room(m, top), hcnt1: St.Counts(m, 1, 16n, pg1), hcnt2: St.Counts(m, 2, 18n, pg2),
  r5: Ov.Reads(m, 0, 5, 0), +nz: K.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Out.xs(Lk.Regs.fill(todo, U32.from_nat(Nat.add(List.length(&2, Nt.Wd, done), 8n)), r)), n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m_end: Mm.Buffers -> L.Le(k, Nat.double(List.length(&2, Nt.Wd, todo))) ->
    Bl.Same3(m, m_end) -> SameBuf2(m, m_end) ->
    {W.Size(m_end, 1) == W.Size(m, 1) : Maybe<&2, U32>} ->
    {W.Size(m_end, 2) == W.Size(m, 2) : Maybe<&2, U32>} ->
    Aw.Calm(m_end, two) -> Fr.Room(m_end, top) ->
    St.Words(Te.append.of3(done, todo), n, m_end, 0, 8n) ->
    St.Counts(m_end, 1, 16n, pg1) -> St.Counts(m_end, 2, 18n, pg2) -> Ov.Reads(m_end, 0, 5, 0) ->
    Bl.Block(Out.xs(r), n, m_end, U32.add(pc, U32.shln(Te.from_nat.of2(todo), 2n)), U32.add(kc, U32.shln(Te.from_nat.of2(todo), 1n))) ->
    Aw.At(Md.Steps(k, c, most), m_end, U32.add(pc, U32.shln(Te.from_nat.of2(todo), 2n)), fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  match todo hi_end hok hbl go:
    case Nil{} _ _ hbl0 g0:
      +ep = Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc))
      +ek = Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc))
      g0(0n)(m)({==})({==})({==})({==})({==})(hcalm)(hroom)(
        %Equal.sym(List<&2, Nt.Wd>, Te.append.of3(done, todo), done, K.app.nil(Nt.Wd, done)) : St.Words(_, n, m, 0, 8n); hdone
      )(hcnt1)(hcnt2)(r5)(
        %ep : Bl.Block(Out.xs(r), n, m, _, U32.add(kc, 0)); %ek : Bl.Block(Out.xs(r), n, m, pc, _); hbl0
      )(
        %ep : Aw.At(c, m, _, fp, alt, sp, two, acc, gs, xs, qs); hat
      )
    case Con{+w, +rest} +hi_e Tuple{hw_ok, hok_r} hbl0 g0:
      +t3 = Te.from_nat.of2(rest)
      -t6 = U32.add(U32.add(kc, 2), U32.shln(t3, 1n))
      -t5 = U32.add(U32.add(pc, 4), U32.shln(t3, 2n))
      -t2 = Nat.add(Te.length.of3(done, w), 8n)
      -t1 = U32.from_nat(1n+List.length(&2, Nt.Wd, rest))
      +i = Nat.add(List.length(&2, Nt.Wd, done), 8n)
      +t4 = Lk.Regs.fill(rest, U32.inc(U32.from_nat(i)), r)
      +hi_lo = Li.le([List.length(&2, Nt.Wd, done)], [], Li.C{8n}, Li.P{Li.V{0n}, Li.C{8n}}, {==})
      +hi16 = Li.le([i, List.length(&2, Nt.Wd, rest)], [Li.F{Li.p.P(), Li.C{16n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hi_e, {==}))
      +hi18 = Li.le([i], [Li.f.V()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{18n}, (hi16, {==}))
      +hfi : K.Yes(N.fits(31n, i)) = N.fits.le(31n, i, 16n, Li.le([i], [Li.f.V()], Li.V{0n}, Li.C{16n}, (hi16, {==})), {==})
      +hbl0_un = {(%out.xs.reg.put(U32.from_nat(i), Cd.Wd.ref(w), t4) : Bl.Block(_, n, m, pc, kc); hbl0) :
        Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Wd.ref(w), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Out.xs(t4)}, n, m, pc, kc)}
      {\{Tuple: +g02 => w2197 => reg.wd.put.of(R, c, n, m, pc, kc, fp, alt, sp, two, acc, i, w, Out.xs(t4), gs, xs, qs, most, hi_lo, hi16, hw_ok, (g02, w2197), r5, nz, hbl0_un, hat, Bl.wd.ref.is_const(w), Aw.word(m, 4, g02, {==}), +k1 => +m2 => +m3 => +lws => +lo => +hi => hk1 => +lw => +hp => hre => s3_1 => hcalm3 => r5_3 => hbl_r0 => hat3 => (+s2_1 = same2.trans(m, m2, m3, same2.low(lws, m, m2, lw), same2.put(m2, 0, St.At(i), lo, hi, m3, hp, {==})); +esz1_1 = Equal.trans(Maybe<&2, U32>, W.Size(m3, 1), W.Size(m2, 1), W.Size(m, 1), W.puts.size(m2, 0, St.At(i), lo, hi, m3, 1, hp), Lo.size(lws, m, m2, 1, lw)); +esz2_1 = Equal.trans(Maybe<&2, U32>, W.Size(m3, 2), W.Size(m2, 2), W.Size(m, 2), W.puts.size(m2, 0, St.At(i), lo, hi, m3, 2, hp), Lo.size(lws, m, m2, 2, lw)); +hroom3 = Fr.room.put(m2, 0, St.At(i), lo, hi, m3, top, hp, Fr.room.low(lws, m, m2, top, lw, hroom)); +hcnt1_3 = Wr.counts.put.below(m2, i, lo, hi, m3, 1, 16n, pg1, hp, hfi, {==}, hi16, St.counts.low(lws, m, m2, 1, 16n, pg1, lw, {==}, {==}, hcnt1)); +hcnt2_3 = Wr.counts.put.below(m2, i, lo, hi, m3, 2, 18n, pg2, hp, hfi, {==}, hi18, St.counts.low(lws, m, m2, 2, 18n, pg2, lw, {==}, {==}, hcnt2)); +hdone2 = St.words.low.ctl(done, lws, n, m, m2, 8n, lw, {==}, hfi, hdone); +hdone3 : St.Words(Nt.Wds.snoc(done, w), n, m3, 0, 8n) = St.words.put.snoc(done, m2, 0, lo, hi, m3, n, w, 8n, hp, hfi, hre, hdone2); +elen_snoc : {t2 == 1n+i : Nat} = Equal.cong(Nat, Nat, x => Nat.add(x, 8n), Te.length.of3(done, w), 1n+List.length(&2, Nt.Wd, done), Scontro.snoc.len(done, w)); +einc_u32 : {U32.inc(U32.from_nat(i)) == U32.from_nat(t2) : U32} = Equal.trans(U32, U32.inc(U32.from_nat(i)), U32.from_nat(1n+i), U32.from_nat(t2), U321.inc(i), (%Equal.sym(Nat, t2, 1n+i, elen_snoc) : {U32.from_nat(1n+i) == U32.from_nat(_) : U32}; {==})); +hrest_e : Li.Le(Nat.add(t2, List.length(&2, Nt.Wd, rest)), 16n) = (%Equal.sym(Nat, t2, 1n+i, elen_snoc) : Li.Le(Nat.add(_, List.length(&2, Nt.Wd, rest)), 16n); %K.add.succ(i, List.length(&2, Nt.Wd, rest)) : Li.Le(_, 16n); hi_e); +hbl_r1 : Bl.Block(Out.xs(Lk.Regs.fill(rest, U32.from_nat(t2), r)), n, m3, U32.add(pc, 4), U32.add(kc, 2)) = (%einc_u32 : Bl.Block(Out.xs(Lk.Regs.fill(rest, _, r)), n, m3, U32.add(pc, 4), U32.add(kc, 2)); hbl_r0); regs.fill.cps(R, rest, Nt.Wds.snoc(done, w), r, top, pg1, pg2, Md.Steps(k1, c, most), n, m3, U32.add(pc, 4), U32.add(kc, 2), fp, alt, sp, two, acc, gs, xs, qs, most, hrest_e, hok_r, hdone3, hcalm3, hroom3, hcnt1_3, hcnt2_3, r5_3, nz, hbl_r1, hat3, +k2 => +m_end => hk2 => s3_2 => s2_2 => esz1_2 => esz2_2 => hcalm_e => hroom_e => hwords_e => hcnt1_e => hcnt2_e => r5_e => hbl_e => hat_e => (+efour : {t5 == U32.add(pc, U32.shln(t1, 2n)) : U32} = (%Equal.sym(U32, U32.shln(t1, 2n), U32.add(4, U32.shln(t3, 2n)), La.four.succ(List.length(&2, Nt.Wd, rest))) : {t5 == U32.add(pc, _) : U32}; Gr.eq([], [pc, U32.shln(t3, 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==})); +etwo : {t6 == U32.add(kc, U32.shln(t1, 1n)) : U32} = (%Equal.sym(U32, U32.shln(t1, 1n), U32.add(2, U32.shln(t3, 1n)), two.succ(List.length(&2, Nt.Wd, rest))) : {t6 == U32.add(kc, _) : U32}; Gr.eq([], [kc, U32.shln(t3, 1n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{2}, Gr.G.v{1n}}}, {==})); g0(Nat.add(k1, k2))(m_end)( Li.le.sum(k1, 2n, k2, Nat.double(List.length(&2, Nt.Wd, rest)), hk1, hk2) )( Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_end, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_2, s3_1) )( same2.trans(m, m3, m_end, s2_1, s2_2) )( Equal.trans(Maybe<&2, U32>, W.Size(m_end, 1), W.Size(m3, 1), W.Size(m, 1), esz1_2, esz1_1) )( Equal.trans(Maybe<&2, U32>, W.Size(m_end, 2), W.Size(m3, 2), W.Size(m, 2), esz2_2, esz2_1) )(hcalm_e)(hroom_e)( %app.snoc(done, w, rest) : St.Words(_, n, m_end, 0, 8n); hwords_e )(hcnt1_e)(hcnt2_e)(r5_e)( %efour : Bl.Block(Out.xs(r), n, m_end, _, U32.add(kc, U32.shln(t1, 1n))); %etwo : Bl.Block(Out.xs(r), n, m_end, t5, _); hbl_e )( %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m_end, U32.add(pc, U32.shln(t1, 2n)), fp, alt, sp, two, acc, gs, xs, qs); %efour : Aw.At(Md.Steps.of3(k2, k1, c, most), m_end, _, fp, alt, sp, two, acc, gs, xs, qs); hat_e))))); \{}} : @+hcalm2: Aw.Calm(m, two) -> R}(hcalm)

# Jump to Fn.turn() and establish Sp.Inv for Boot.state
# -----------------------------------------------------

def Boot.state.of(regs: List<&2, Nt.Wd>, max: Nat, oks: List<&2, Bool>) -> Nt.State:
  Nt.State{Nil{}, regs, Rt.Start.pages(), max, oks}

def BootDone.at(+bound: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32, -gs_fin: List<&2, Maybe<&2, Nat>>) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m_fin),
        K.P2(SameBuf2(m, m_fin),
          K.P2(SizeMost(m_fin, 1, most),
            K.P2(SizeMost(m_fin, 2, most),
              K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2(Sp.Inv(n, top, two, Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, m_fin),
                  Aw.At(Md.Steps(k, c, most), m_fin, U32.add(at_turn, 1),
                    U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs_fin, xs, qs))))))))>>

def boot.done.weaken(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +gs_fin: List<&2, Maybe<&2, Nat>>,
  hle: L.Le(b1, b2), h: BootDone.at(b1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin)) ->
  BootDone.at(b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin):
  (+k, (+m_fin, (hk, rest))) = h
  (k, (m_fin, (K.le.trans(k, b1, b2, hk, hle), rest)))

def jump.turn.ins(+at_turn: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  hb: Bl.Block(Con{Te.Instr.jump(), rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 62, 0, at_turn, De.Pack.jump(), 0, De.Pack.jump(), 0):
  (+hc, _) = hb
  +t1: Cd.Word32 = Cd.Word32.fn{Lk.Fn.turn()}
  +w0 = De.Pack.jump()
  +w3 = Re.Number(n, t1)
  +et = {\{Re.Nums: ps => _ => hpl0 => (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(Lk.Fn.turn()), ps), Some{at_turn}, hpl0) : {Lk.Found(_) == at_turn : U32}; {==}); \{}} : @n2: Re.Nums -> @hpl2: Re.Place.at(n2, Lk.Fn.turn(), at_turn) -> {Re.Number(n2, t1) == at_turn : U32}}(n, hpl)
  +hc2 : De.Code([w0, 0, 0, w3], m, pc) = code.link4(n, w0, 0, 0, t1, m, pc, hc)
  +hxy = Bl.any.arg(w0, 0, 0, w3, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %et : S.Ins(m, pc, fp, 62, 0, _, w0, 0, w0, 0)
  De.instr(m, pc, fp, Ma.Op.jump{}, Cd.Ref.mode(Cd.Ref.any{}, at), Te.mode.any(at), 0, t1, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

def block.drop.cps(-R: Type, k: Nat, xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl: Bl.Block(xs, n, m, pc, kc),
  go: @+kc2: U32 -> Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2) -> R) -> R:
  match k xs hbl go:
    case 0n Nil{} h0 g0:
      g0(kc)(%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Bl.Block(xs, n, m, _, kc); h0)
    case 0n Con{+i, +rest} h0 g0:
      g0(kc)(%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Bl.Block(xs, n, m, _, kc); h0)
    case 1n+_ Nil{} _ g0:
      g0(kc)(Unit{})
    case 1n++p Con{+i, +rest} h0 g0:
      -t1 = U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(p), 2n))
      {\{Cd.Instr: _ => x => y => _ => _ => \{Tuple: _ => \{Tuple: _ => hr => g02 => g02(Bl.add.of2(kc, x, pc, y))(hr); \{}}; \{}}; \{}} : @i2: Cd.Instr -> @hbl2: Bl.Block(Con{i2, rest}, n, m, pc, kc) -> @go2: (@+kc22: U32 -> Bl.Block(rest, n, m, U32.add(pc, 4), kc22) -> R) -> R}(i, h0, kc1 => h1 => block.drop.cps(R, p, rest, n, m, U32.add(pc, 4), kc1, h1, +kc2 => h2 => (+efour : {t1 == U32.add(pc, U32.shln(U32.from_nat(1n+p), 2n)) : U32} = (%Equal.sym(U32, U32.shln(U32.from_nat(1n+p), 2n), U32.add(4, U32.shln(U32.from_nat(p), 2n)), La.four.succ(p)) : {t1 == U32.add(pc, _) : U32}; Gr.eq([], [pc, U32.shln(U32.from_nat(p), 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==})); g0(kc2)(%efour : Bl.Block(List.drop(&2, Cd.Instr, rest, p), n, m, _, kc2); h2))))

def block.drop(+k: Nat, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hbl: Bl.Block(xs, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>:
  block.drop.cps(Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>,
    k, xs, n, m, pc, kc, hbl, kc2 => h2 => (kc2, h2))

# Named sub-blocks of Boot.out.of(regs, ...)
def Boot.o1.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  Lk.Regs.fill(regs, 8, Te.put.fn())

def put.answer(regs: List<&2, Nt.Wd>) -> Cd.Out:
  Cd.Reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))


def Boot.r2.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  Cd.Reg.put(18, Cd.Const(1, 0), put.answer(regs))

def Boot.r1.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  +pages = Te.from_nat.of3()
  Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))))

def Boot.o2.of(regs: List<&2, Nt.Wd>) -> Cd.Out:
  +pages = Te.from_nat.of3()
  Lk.Pages.ask(1, pages, pages, Boot.r1.of(regs))

def boot.out.of.eq(+regs: List<&2, Nt.Wd>, +n: U32) ->
  {Lk.Boot.out.of(regs, n) == Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, Boot.o2.of(regs)), Boot.o2.of(regs)) : Cd.Out}:
  +t1 = Lk.Reg.answer()
  +pages = Te.from_nat.of3()
  +o1 = Lk.Regs.fill(regs, 8, Te.put.fn())
  +o2 = Lk.Pages.ask(1, pages, pages, Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, t1,
    Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, t1, o1))))))
  Equal.cong(Cd.Out, Cd.Out, x => Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, x), x), o2, Boot.o2.of(regs), (+pages = Te.from_nat.of3(); +o1 = Lk.Regs.fill(regs, 8, Te.put.fn()); +e1 : {o1 == Boot.o1.of(regs) : Cd.Out} = {==}; +r2_raw = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, t1, o1)); +e_r2 : {r2_raw == Boot.r2.of(regs) : Cd.Out} = Equal.cong(Cd.Out, Cd.Out, x => Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, t1, x)), o1, Boot.o1.of(regs), e1); +r1_raw = Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, t1, Lk.Pages.ask(2, 1, 1, r2_raw))); +e_r1 : {r1_raw == Boot.r1.of(regs) : Cd.Out} = Equal.cong(Cd.Out, Cd.Out, x => Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, t1, Lk.Pages.ask(2, 1, 1, x))), r2_raw, Boot.r2.of(regs), e_r2); Equal.cong(Cd.Out, Cd.Out, x => Lk.Pages.ask(1, pages, pages, x), r1_raw, Boot.r1.of(regs), e_r1)))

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

def boot.r2.count(+regs: List<&2, Nt.Wd>, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.r2.of(regs)) == 12 : U32}:
  +e1 = out.count.reg.put(18, Cd.Const(1, 0), put.answer(regs))
  +e2 = out.count.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs))
  +e3 = Equal.trans(U32, Cd.Out.count(Boot.o1.of(regs)), U32.add(Te.from_nat.of2(regs), 2), 10, regs.fill.count(regs, 8, Te.put.fn()), (%Equal.sym(Nat, List.length(&2, Nt.Wd, regs), 8n, hlen) : {U32.add(U32.from_nat(_), 2) == 10 : U32}; {==}))
  %e3 : {Cd.Out.count(Boot.r2.of(regs)) == U32.inc(U32.inc(_)) : U32}
  %e2 : {Cd.Out.count(Boot.r2.of(regs)) == U32.inc(_) : U32}
  e1

def boot.r1.count(+regs: List<&2, Nt.Wd>, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.r1.of(regs)) == 16 : U32}:
  -t1 = Cd.Out.count(Boot.r1.of(regs))
  +pages = Te.from_nat.of3()
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  +e1 = out.count.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2))
  +e2 = out.count.reg.put(17, Lk.Reg.answer(), ask2)
  +e3 = out.count.pages.ask(2, 1, 1, Boot.r2.of(regs))
  +e4 = boot.r2.count(regs, hlen)
  %e4 : {t1 == U32.inc(U32.inc(U32.inc(U32.inc(_)))) : U32}
  %e3 : {t1 == U32.inc(U32.inc(_)) : U32}
  %e2 : {t1 == U32.inc(_) : U32}
  e1

def boot.o2.count(+regs: List<&2, Nt.Wd>, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {Cd.Out.count(Boot.o2.of(regs)) == 18 : U32}:
  +pages = Te.from_nat.of3()
  %boot.r1.count(regs, hlen) : {Cd.Out.count(Boot.o2.of(regs)) == U32.inc(U32.inc(_)) : U32}
  out.count.pages.ask(1, pages, pages, Boot.r1.of(regs))

def boot.o2.drop17(+regs: List<&2, Nt.Wd>, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)), 17n) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  -t4 = List.drop(&2, Cd.Instr, Out.xs(put.answer(regs)), 10n)
  -t3 = List.drop(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)), 17n)
  -t2 = List.drop(&2, Cd.Instr, Out.xs(Boot.r2.of(regs)), 11n)
  -t1 = List.drop(&2, Cd.Instr, Out.xs(Boot.r1.of(regs)), 15n)
  +pages = Te.from_nat.of3()
  +e1 = out.xs.pages.ask(1, pages, pages, Boot.r1.of(regs))
  Equal.trans(List<&2, Cd.Instr>, t3,
    t1, [Stop5Instr()],
    (%e1 : {t3 == List.drop(&2, Cd.Instr, _, 17n) : List<&2, Cd.Instr>}; {==}),
    (+pages2 = Te.from_nat.of3(); +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)); -t5 = List.drop(&2, Cd.Instr, Out.xs(ask2), 13n); +e13 = out.xs.reg.put(16, Cd.Const(pages2, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2)); +e2 = out.xs.reg.put(17, Lk.Reg.answer(), ask2); +e3 = out.xs.pages.ask(2, 1, 1, Boot.r2.of(regs)); (%Equal.trans(List<&2, Cd.Instr>, t5, t2, [Stop5Instr()], (%e3 : {t5 == List.drop(&2, Cd.Instr, _, 13n) : List<&2, Cd.Instr>}; {==}), (+e12 = out.xs.reg.put(18, Cd.Const(1, 0), put.answer(regs)); +e22 = out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)); (%Equal.trans(List<&2, Cd.Instr>, t4, List.drop(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)), 9n), [Stop5Instr()], (%e22 : {t4 == List.drop(&2, Cd.Instr, _, 10n) : List<&2, Cd.Instr>}; {==}), (%hlen : {List.drop(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)), Nat.add(_, 1n)) == [Stop5Instr()] : List<&2, Cd.Instr>}; regs.fill.drop(regs, 8, Te.put.fn(), 1n))) : {t2 == _ : List<&2, Cd.Instr>}; %e12 : {t2 == List.drop(&2, Cd.Instr, _, 11n) : List<&2, Cd.Instr>}; {==}))) : {t1 == _ : List<&2, Cd.Instr>}; %e2 : {t1 == List.drop(&2, Cd.Instr, _, 14n) : List<&2, Cd.Instr>}; %e13 : {t1 == List.drop(&2, Cd.Instr, _, 15n) : List<&2, Cd.Instr>}; {==})))

def boot.ask0.drop19(+regs: List<&2, Nt.Wd>, +req0: U32, +fp_u: U32, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {List.drop(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), 19n) == [Stop5Instr()] : List<&2, Cd.Instr>}:
  -t1 = List.drop(&2, Cd.Instr, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), 19n)
  +e1 = out.xs.pages.ask(0, req0, fp_u, Boot.o2.of(regs))
  %boot.o2.drop17(regs, hlen) : {t1 == _ : List<&2, Cd.Instr>}
  %e1 : {t1 == List.drop(&2, Cd.Instr, _, 19n) : List<&2, Cd.Instr>}
  {==}

def boot.o2.len(+regs: List<&2, Nt.Wd>, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))) == 18n : Nat}:
  -t5 = List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs)))
  -t4 = List.length(&2, Cd.Instr, Out.xs(Boot.o1.of(regs)))
  -t2 = List.length(&2, Cd.Instr, Out.xs(Boot.r1.of(regs)))
  -t1 = List.length(&2, Cd.Instr, Out.xs(Boot.r2.of(regs)))
  +pages = Te.from_nat.of3()
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  -t3 = List.length(&2, Cd.Instr, Out.xs(ask2))
  +lo1 : {t4 == 10n : Nat} =
    Equal.trans(Nat, t4, Nat.add(List.length(&2, Nt.Wd, regs), 2n), 10n,
      regs.fill.len(regs, 8, Te.put.fn()),
      (%Equal.sym(Nat, List.length(&2, Nt.Wd, regs), 8n, hlen) : {Nat.add(_, 2n) == 10n : Nat}; {==}))
  +lr2 : {t1 == 12n : Nat} =
    %lo1 : {t1 == 2n+_ : Nat}
    %out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)) : {t1 == 1n+List.length(&2, Cd.Instr, _) : Nat}
    %out.xs.reg.put(18, Cd.Const(1, 0), put.answer(regs)) : {t1 == List.length(&2, Cd.Instr, _) : Nat}
    {==}
  +lask2 : {t3 == 14n : Nat} =
    %lr2 : {t3 == 2n+_ : Nat}
    %out.xs.pages.ask(2, 1, 1, Boot.r2.of(regs)) : {t3 == List.length(&2, Cd.Instr, _) : Nat}
    {==}
  +lr1 : {t2 == 16n : Nat} =
    %lask2 : {t2 == 2n+_ : Nat}
    %out.xs.reg.put(17, Lk.Reg.answer(), ask2) : {t2 == 1n+List.length(&2, Cd.Instr, _) : Nat}
    %out.xs.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2)) : {t2 == List.length(&2, Cd.Instr, _) : Nat}
    {==}
  %lr1 : {t5 == 2n+_ : Nat}
  %out.xs.pages.ask(1, pages, pages, Boot.r1.of(regs)) : {t5 == List.length(&2, Cd.Instr, _) : Nat}
  {==}

def boot.r1.xs(+regs: List<&2, Nt.Wd>) ->
  {Out.xs(Boot.r1.of(regs)) ==
   Con{Cd.Instr{Ma.Op.set{}, Cd.Const(Te.from_nat.of3(), 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
     Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)))}} : List<&2, Cd.Instr>}:
  +pages = Te.from_nat.of3()
  +ask2 = Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))
  %out.xs.reg.put(17, Lk.Reg.answer(), ask2) : {Out.xs(Boot.r1.of(regs)) == Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}}, _} : List<&2, Cd.Instr>}
  out.xs.reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(), ask2))

# Building St.Counts after Reg.put(i, Const(p, 0)) + Reg.put(1+i, Reg.answer()) (CPS)
def boot.counts.pair.cps(-R: Type, +c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +i: Nat, +p: Nat, +q_u: U32, +sz0: U32, +sz1: U32, +sz2: U32, +rest: List<&2, Cd.Instr>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi_lo: Li.Le(6n, i), +hi_hi: Li.Le(1n+i, 19n),
  +hle_pq: K.Yes(U32.is_le(U32.from_nat(p), q_u)),
  +hp_fit: K.Yes(N.fits(32n, p)),
  +hq_lt: K.Yes(U32.is_lt(q_u, 65536)),
  +hszb: {W.Size(m, b) == Some{U32.mul(q_u, 16384)} : Maybe<&2, U32>},
  +hsz0: {W.Size(m, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m, 1) == Some{sz1} : Maybe<&2, U32>},
  +hsz2: {W.Size(m, 2) == Some{sz2} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, q_u), r5: Ov.Reads(m, 0, 5, 0), +nz: K.Yes(U32.is_ne(fp, 0)),
  +hbl: Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(U32.from_nat(p), 0), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}},
    Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n+i)}}, rest}}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m_fin: Mm.Buffers -> @+m1a: Mm.Buffers -> @+m1b: Mm.Buffers -> @+ws1: List<&2, Lo.Low> ->
    @+m2a: Mm.Buffers -> @+ws2: List<&2, Lo.Low> ->
    L.Le(k, 4n) ->
    Lo.Lows(ws1, m, m1a) -> W.Put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b) ->
    Lo.Lows(ws2, m1b, m2a) -> W.Put(m2a, 0, St.At(1n+i), q_u, 0, m_fin) ->
    Bl.Same3(m, m_fin) -> SameBuf2(m, m_fin) -> Aw.Calm(m_fin, two) -> Ov.Reads(m_fin, 0, 5, 0) ->
    {W.Size(m_fin, 0) == Some{sz0} : Maybe<&2, U32>} ->
    {W.Size(m_fin, 1) == Some{sz1} : Maybe<&2, U32>} ->
    {W.Size(m_fin, 2) == Some{sz2} : Maybe<&2, U32>} ->
    St.Counts(m_fin, b, i, p) ->
    Bl.Block(rest, n, m_fin, U32.add(pc, 8), U32.add(kc, 2)) ->
    Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  (_, (_, (+hc1, (+hk1, hbl_r0)))) = hbl
  +hi19 = Li.le([i], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{19n}}], Li.V{0n}, Li.C{19n}, (hi_hi, {==}))
  +hfi : K.Yes(N.fits(31n, i)) = N.fits.le(31n, i, 19n, hi19, {==})
  +hfi1 : K.Yes(N.fits(31n, 1n+i)) = N.fits.le(31n, 1n+i, 19n, hi_hi, {==})
  +rest1 : List<&2, Cd.Instr> = Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n+i)}}, rest}
  +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, {==})
  +ekc2 : {U32.add(U32.add(kc, 2), 0) == U32.add(kc, 2) : U32} = H.u32.add.zero(U32.add(kc, 2))
  +ep_n = Sexp.number.k(n, U32.from_nat(p))
  +e0_n = Sexp.number.k(n, 0)
  boot.reg.const.cps(R, c, n, m, pc, kc, fp, alt, sp, two, acc, q_u, i, Cd.Word32.k{U32.from_nat(p)}, Cd.Word32.k{0}, rest1, gs, xs, qs, most,
    hi_lo, hi19, hcalm, r4c, r5, nz, hbl, hat,
    +k1 => +m1a => +m1b => +ws1 => hle1 => +lw1 => hp1_0 => +s3_1 => hcalm1 => r4c1 => r5_1 => hat1 =>
      +hp1 : W.Put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b) =
        (%ep_n : W.Put(m1a, 0, St.At(i), _, 0, m1b); %e0_n : W.Put(m1a, 0, St.At(i), Re.Number(n, Cd.Word32.k{U32.from_nat(p)}), _, m1b); hp1_0)
      +hbl_r1b = Bl.block.same3(rest1, n, m, m1b, U32.add(pc, 4), U32.add(kc, 2), s3_1, (hc1, (hk1, hbl_r0)))
      boot.reg.ans.cps(R, Md.Steps(k1, c, most), n, m1b, U32.add(pc, 4), U32.add(kc, 2), fp, alt, sp, two, acc, q_u, 1n+i, rest, gs, xs, qs, most,
        K.le.succ(6n, i, hi_lo), hi_hi, hcalm1, r4c1, r5_1, nz, hbl_r1b, hat1,
        +k2 => +m2a => +m_fin => +ws2 => hle2 => +lw2 => +hp2 => s3_2 => hcalm2 => r5_2 => hat2 =>
          +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m1b, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
          +s2_1 = same2.trans(m, m1a, m1b, same2.low(ws1, m, m1a, lw1), same2.put(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, hp1, {==}))
          +s2_2 = same2.trans(m1b, m2a, m_fin, same2.low(ws2, m1b, m2a, lw2), same2.put(m2a, 0, St.At(1n+i), q_u, 0, m_fin, hp2, {==}))
          +s2_all = same2.trans(m, m1b, m_fin, s2_1, s2_2)
          +hhp_1b : W.Holds(m1b, 0, St.At(i), U32.from_nat(p), 0) = W.puts.there(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, St.at.ne.next(i, hfi), hp1)
          +hhp_2a = St.holds.low(ws2, m1b, m2a, 0, St.At(i), U32.from_nat(p), 0, lw2, St.at.far.lo(i, hfi, hi_lo), St.at.far.hi(i, hfi, hi_lo), hhp_1b)
          +hne_ii1 = K.lt.ne(i, 1n+i, K.lt.refl(i))
          +hhp_fin = St.holds.put.other(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 0, St.At(i), U32.from_nat(p), 0, hp2,
            St.apart.at.ll(0, 1n+i, i, hfi1, hfi, hne_ii1), St.apart.at.hl(0, 1n+i, i, hfi1, hfi),
            St.apart.at.lh(0, 1n+i, i, hfi1, hfi), St.apart.at.hh(0, 1n+i, i, hfi1, hfi, hne_ii1), hhp_2a)
          +hhq_fin : W.Holds(m_fin, 0, St.At(1n+i), q_u, 0) = W.puts.there(m2a, 0, St.At(1n+i), q_u, 0, m_fin, St.at.ne.next(1n+i, hfi1), hp2)
          +hsz0_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 0), W.Size(m2a, 0), Some{sz0}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 0, hp2),
            (%hsz0 : {W.Size(m2a, 0) == _ : Maybe<&2, U32>}; %Lo.size(ws1, m, m1a, 0, lw1) : {W.Size(m2a, 0) == _ : Maybe<&2, U32>}; %W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 0, hp1) : {W.Size(m2a, 0) == _ : Maybe<&2, U32>}; Lo.size(ws2, m1b, m2a, 0, lw2)))
          +hsz1_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m2a, 1), Some{sz1}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 1, hp2),
            (%hsz1 : {W.Size(m2a, 1) == _ : Maybe<&2, U32>}; %Lo.size(ws1, m, m1a, 1, lw1) : {W.Size(m2a, 1) == _ : Maybe<&2, U32>}; %W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 1, hp1) : {W.Size(m2a, 1) == _ : Maybe<&2, U32>}; Lo.size(ws2, m1b, m2a, 1, lw2)))
          +hsz2_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m2a, 2), Some{sz2}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, 2, hp2),
            (%hsz2 : {W.Size(m2a, 2) == _ : Maybe<&2, U32>}; %Lo.size(ws1, m, m1a, 2, lw1) : {W.Size(m2a, 2) == _ : Maybe<&2, U32>}; %W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, 2, hp1) : {W.Size(m2a, 2) == _ : Maybe<&2, U32>}; Lo.size(ws2, m1b, m2a, 2, lw2)))
          +hszb_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, b), W.Size(m2a, b), Some{U32.mul(q_u, 16384)}, W.puts.size(m2a, 0, St.At(1n+i), q_u, 0, m_fin, b, hp2),
            (%hszb : {W.Size(m2a, b) == _ : Maybe<&2, U32>}; %Lo.size(ws1, m, m1a, b, lw1) : {W.Size(m2a, b) == _ : Maybe<&2, U32>}; %W.puts.size(m1a, 0, St.At(i), U32.from_nat(p), 0, m1b, b, hp1) : {W.Size(m2a, b) == _ : Maybe<&2, U32>}; Lo.size(ws2, m1b, m2a, b, lw2)))
          +qn = U32.to_nat(q_u)
          +eq_back = U321.back(q_u)
          +hle_nat : K.Yes(Nat.is_le(p, qn)) =
            (%U321.to.from(p, hp_fit) : K.Yes(Nat.is_le(_, qn)); Q.le.nat(U32.from_nat(p), q_u, hle_pq))
          +hlt_nat : K.Yes(Nat.is_lt(qn, 65536n)) =
            (%K.most.number() : K.Yes(Nat.is_lt(qn, _)); Q.lt.nat(q_u, 65536, hq_lt))
          +hcnt : St.Counts(m_fin, b, i, p) =
            (qn, (hle_nat, (hlt_nat,
              ((%Equal.sym(U32, U32.from_nat(qn), q_u, eq_back) : {W.Size(m_fin, b) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hszb_f),
               (hhp_fin, (%Equal.sym(U32, U32.from_nat(qn), q_u, eq_back) : W.Holds(m_fin, 0, St.At(1n+i), _, 0); hhq_fin))))))
          +hbl_fin : Bl.Block(rest, n, m_fin, U32.add(pc, 8), U32.add(kc, 2)) =
            Bl.block.same3(rest, n, m, m_fin, U32.add(pc, 8), U32.add(kc, 2), s3_all,
              (%epc8 : Bl.Block(rest, n, m, _, U32.add(kc, 2)); %ekc2 : Bl.Block(rest, n, m, U32.add(U32.add(pc, 4), 4), _); hbl_r0))
          go(Nat.add(k1, k2))(m_fin)(m1a)(m1b)(ws1)(m2a)(ws2)(Li.le.sum(k1, 2n, k2, 2n, hle1, hle2))(lw1)(hp1)(lw2)(hp2)(s3_all)(s2_all)(hcalm2)(r5_2)(hsz0_f)(hsz1_f)(hsz2_f)(hcnt)(hbl_fin)(
            %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
              Aw.At(_, m_fin, U32.add(pc, 8), fp, alt, sp, two, acc, gs, xs, qs);
            %epc8 : Aw.At(Md.Steps.of3(k2, k1, c, most), m_fin, _, fp, alt, sp, two, acc, gs, xs, qs);
            hat2)))

# Tail of Boot.o2.of(regs) from AskOk(buffer 2) -> BootDone.at(27n, regs, ...) (shared by boot.run and boot.ok)
# -------------------------------------------------------------------------------------------------------------

def boot.done.chain(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +c1: Md.Cfg, +k_pre: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +gs_fin: List<&2, Maybe<&2, Nat>>,
  hk1: L.Le(k_pre, b1), +ec1: {Md.Steps(k_pre, c, most) == c1 : Md.Cfg}, +s3_pre: Bl.Same3(m0, m1), +s2_pre: SameBuf2(m0, m1),
  hdone: BootDone.at(b2, regs, n, top, two, at_turn, max, oks, c1, m1, xs, qs, most, gs_fin)) ->
  BootDone.at(Nat.add(b1, b2), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most, gs_fin):
  (+k2, (+m_f, (hk2, (s3_2, (s2_2, (hsm1_f, (hsm2_f, (r5_f, (hinv_f, hat_f))))))))) = hdone
  -t1 = Md.Steps.of2(k_pre, k2, c, most)
  +ec_all : {t1 == Md.Steps(k2, c1, most) : Md.Cfg} =
    %ec1 : {t1 == Md.Steps(k2, _, most) : Md.Cfg}
    Hs.steps.add(k_pre, k2, c, most)
  (Nat.add(k_pre, k2), (m_f,
    (Li.le.sum(k_pre, b1, k2, b2, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_f, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s3_2, s3_pre),
      (same2.trans(m0, m1, m_f, s2_pre, s2_2),
       (hsm1_f, (hsm2_f, (r5_f, (hinv_f,
         %Equal.sym(Md.Cfg, t1, Md.Steps(k2, c1, most), ec_all) :
           Aw.At(_, m_f, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs_fin, xs, qs);
         hat_f)))))))))

def boot.after.ask2.ok(+regs: List<&2, Nt.Wd>, +c1: Md.Cfg, +n: Re.Nums, +m1: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +q2_u: U32, +sz0: U32, +sz1: U32,
  +gs1: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hq2_le_most: K.Yes(U32.is_le(q2_u, most)),
  +hnlt2: K.No(U32.is_lt(q2_u, 1)),
  hroom1: Fr.Room(m1, top), hcnt1_1: St.Counts(m1, 1, 16n, Rt.Start.pages()), hsm1: SizeMost(m1, 1, most),
  hask2: AskOk(c1, n, m1, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 2, q2_u, sz0, sz1, 0, Boot.r2.of(regs), gs1, xs, qs, most)) ->
  BootDone.at(27n, regs, n, top, two, at_turn, max, oks, c1, m1, xs, qs, most, Te.rest.of2(gs1)):
  (+k2, (+m2, (hk2, (+s3_2, (+s2_2, (hcalm2, (r4c2, (r5_2, (+hsz0_2, (+hsz1_2, (+hsz2_2, (+hbr2, (hbl_r2_0, hat2))))))))))))) = hask2
  +t9 = Out.xs(Boot.o1.of(regs))
  +t8 = size.grow.other(m1, m2, 2, 1, q2_u, {==}, hbr2)
  +t7: Cd.Instr = Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{19}}
  +t6 = from_nat.of2(top)
  -t5 = List.length(&2, Nt.Wd, regs)
  +t3 = U32.add(U32.add(U32.add(pc, 8), 8), U32.shln(Te.from_nat.of2(regs), 2n))
  +t1: Cd.Instr = Cd.Instr{Ma.Op.set{}, Cd.Const(1, 0), Cd.Ref.any{}, 0, Cd.Word32.k{18}}
  +gs2 = Te.rest.of2(gs1)
  -t4 = BootDone.at(27n, regs, n, top, two, at_turn, max, oks, c1, m1, xs, qs, most, gs2)
  +hsz0_2a : {W.Size(m2, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_2
  +hsz1_2a : {W.Size(m2, 1) == Some{sz1} : Maybe<&2, U32>} = hsz1_2
  +hsz2_2a : {W.Size(m2, 2) == Some{U32.mul(q2_u, 16384)} : Maybe<&2, U32>} = hsz2_2
  +hq2_lt = Q.le.lt.trans(q2_u, most, 65536, hq2_le_most, hmost_lt)
  +hle_1q2 = u32.lt.false.le(q2_u, 1, hnlt2)
  +hroom2 = Fr.room.move(m1, m2, top, size.grow.other(m1, m2, 2, 0, q2_u, {==}, hbr2), hroom1)
  +hcnt1_2 = {\{Tuple: +q => \{Tuple: hle => \{Tuple: hlt => \{Tuple: hsz => \{Tuple: hp => hq => (+hi0 = N.fits.le(31n, 16n, 1n+16n, Li.le([16n], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), {==}); (q, (hle, (hlt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{Te.mul.of2(q)}, t8, hsz), (holds.grow.other(m1, m2, 2, q2_u, 16n, Te.from_nat.of3(), 0, {==}, hi0, {==}, hbr2, hp), holds.grow.other(m1, m2, 2, q2_u, 1n+16n, U32.from_nat(q), 0, {==}, {==}, K.le.succ(6n, 16n, {==}), hbr2, hq))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @hcnt2: St.Counts(m1, 1, 16n, Rt.Start.pages()) -> St.Counts(m2, 1, 16n, Rt.Start.pages())}(hcnt1_1)
  +hsm1_2 = size.most.same(m1, m2, 1, most, t8, hsm1)
  hbl_r2 = {(%Equal.trans(List<&2, Cd.Instr>, Out.xs(Boot.r2.of(regs)), Con{t1, Out.xs(put.answer(regs))}, Con{t1, Con{t7, t9}}, out.xs.reg.put(18, Cd.Const(1, 0), put.answer(regs)), (%out.xs.reg.put(19, Lk.Reg.answer(), Boot.o1.of(regs)) : {Con{t1, Out.xs(put.answer(regs))} == Con{t1, _} : List<&2, Cd.Instr>}; {==})) : Bl.Block(_, n, m2, U32.add(pc, 8), U32.add(kc, 6)); hbl_r2_0) :
    Bl.Block(Con{t1,
      Con{t7, t9}}, n, m2, U32.add(pc, 8), U32.add(kc, 6))}
  +hi_end : Li.Le(Nat.add(8n, t5), 16n) =
    (%Equal.sym(Nat, t5, 8n, hlen) : Li.Le(Nat.add(8n, _), 16n); {==})
  boot.counts.pair.cps(t4,
    Md.Steps(k2, c1, most), n, m2, U32.add(pc, 8), U32.add(kc, 6), 64, t6, 0, two, 4294967295,
    2, 18n, 1n, q2_u, sz0, sz1, U32.mul(q2_u, 16384), t9, gs2, xs, qs, most,
    {==}, {==}, hle_1q2, {==}, hq2_lt, hsz2_2a, hsz0_2a, hsz1_2a, hsz2_2a, hcalm2, r4c2, r5_2, {==}, hbl_r2, hat2,
    +k3 => +m3 => +m3a => +m3b => +ws3a => +m3c => +ws3b => hk3 => +lw3a => +hp3a => +lw3b => +hp3b => s3_3 => s2_3 => hcalm3 => r5_3 => _ => hsz1_3 => hsz2_3 => hcnt2_3 => hbl_o1 => hat3 =>
      +hroom3 = Fr.room.put(m3c, 0, St.At(19n), q2_u, 0, m3, top, hp3b,
        Fr.room.low(ws3b, m3b, m3c, top, lw3b,
          Fr.room.put(m3a, 0, St.At(18n), 1, 0, m3b, top, hp3a, Fr.room.low(ws3a, m2, m3a, top, lw3a, hroom2))))
      +hcnt1_3 = St.counts.put.ctl(m3c, 19n, q2_u, 0, m3, 1, 16n, Rt.Start.pages(), hp3b, {==}, {==},
        St.counts.low(ws3b, m3b, m3c, 1, 16n, Rt.Start.pages(), lw3b, {==}, {==},
          St.counts.put.ctl(m3a, 18n, 1, 0, m3b, 1, 16n, Rt.Start.pages(), hp3a, {==}, {==},
            St.counts.low(ws3a, m2, m3a, 1, 16n, Rt.Start.pages(), lw3a, {==}, {==}, hcnt1_2))))
      +hsm1_3 = size.most.same(m2, m3, 1, most, (%Equal.sym(Maybe<&2, U32>, W.Size(m2, 1), Some{sz1}, hsz1_2a) : {W.Size(m3, 1) == _ : Maybe<&2, U32>}; hsz1_3), hsm1_2)
      +hsm2_3 : SizeMost(m3, 2, most) = (q2_u, (hsz2_3, hq2_le_most))
      regs.fill.cps(t4,
        regs, Nil{}, Te.put.fn(),
        top, Rt.Start.pages(), 1n, Md.Steps.of3(k3, k2, c1, most), n, m3,
        U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, t6, 0, two, 4294967295,
        gs2, xs, qs, most, hi_end, hok, Unit{}, hcalm3, hroom3, hcnt1_3, hcnt2_3, r5_3, {==}, hbl_o1, hat3,
        +k4 => +m4 => hk4_0 => s3_4 => s2_4 => esz1_4 => esz2_4 => hcalm4 => hroom4 => hregs4 => hcnt1_4 => hcnt2_4 => r5_4 => hbl_jmp => hat4 =>
          (+t2 = Md.Steps.Steps2(k4, k3, k2, c1, most); +hk4 : L.Le(k4, 16n) = (%hlen : L.Le(k4, Nat.double(_)); hk4_0)
          +k23 = Nat.add(k2, k3)
          +hk234 : L.Le(Nat.add(k23, k4), 25n) = Li.le.sum(k23, 9n, k4, 16n, Li.le.sum(k2, 5n, k3, 4n, hk2, hk3), hk4)
          +ec234 : {Md.Steps.of2(k23, k4, c1, most) == t2 : Md.Cfg} =
            %Hs.steps.add(k2, k3, c1, most) : {Md.Steps.of2(k23, k4, c1, most) == Md.Steps(k4, _, most) : Md.Cfg}
            Hs.steps.add(k23, k4, c1, most)
          +s3_14 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m1, 3), s3_4,
            (%s3_2 : {Mm.Buffers.at(m3, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_3))
          +s2_14 = same2.trans(m1, m2, m4, s2_2, same2.trans(m2, m3, m4, s2_3, s2_4))
          +hsm1_4 = size.most.same(m3, m4, 1, most, esz1_4, hsm1_3)
          +hsm2_4 = size.most.same(m3, m4, 2, most, esz2_4, hsm2_3)
          boot.done.chain(25n, 2n, regs, n, top, two, at_turn, max, oks, c1, t2, Nat.add(k23, k4), m1, m4, xs, qs, most, gs2, hk234, ec234, s3_14, s2_14,
            {\{Tuple: +k1 => (+t10 = Md.Steps.Steps22(k1, k4, k3, k2, c1, most); \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk1 => \{Tuple: +lw => \{Tuple: hcalm2 => \{Tuple: r5_2 => hup => (+fp0 : U32 = 64; +alt0 : U32 = t6; +s3 = Bl.same3.low(ws, m4, m2, lw); +s2 = same2.low(ws, m4, m2, lw); +hsm1_2 = size.most.same(m4, m2, 1, most, Lo.size(ws, m4, m2, 1, lw), hsm1_4); +hsm2_2 = size.most.same(m4, m2, 2, most, Lo.size(ws, m4, m2, 2, lw), hsm2_4); hbl2 = Bl.block.same3(Out.xs(Te.put.fn()), n, m4, m2, t3, U32.add(U32.add(U32.add(kc, 6), 2), U32.shln(Te.from_nat.of2(regs), 1n)), s3, hbl_jmp); +x1 = De.Pack.jump(); +hins = jump.turn.ins(at_turn, [Stop5Instr()], n, m2, t3, U32.add(U32.add(U32.add(kc, 6), 2), U32.shln(Te.from_nat.of2(regs), 1n)), fp0, hpl, hbl2); hturn = D.none(62, two, t3, fp0, alt0, 0, 4294967295, 0, at_turn, x1, 0, x1, 0, m2, False{}, U32.add(at_turn, 1), alt0, fp0, 0, 4294967295, 0, x1, 0, alt0, m2, hins, Ch.jump(two, t3, fp0, alt0, 0, 4294967295, 0, at_turn, x1, 0, x1, 0, m2), ({==}, {==})); +hat2 = Aw.going(t10, left, two, t3, fp0, alt0, 0, 4294967295, m2, U32.add(at_turn, 1), alt0, fp0, 0, 4294967295, m2, b, ts, gs2, xs, qs, most, hup, hturn); +hroom2 = Fr.room.low(ws, m4, m2, top, lw, hroom4); +hf_regs : K.Yes(N.fits(31n, Nat.add(t5, 8n))) = (%Equal.sym(Nat, t5, 8n, hlen) : K.Yes(N.fits(31n, Nat.add(_, 8n))); {==}); +hregs2 = St.words.low.ctl(regs, ws, n, m4, m2, 8n, lw, {==}, hf_regs, hregs4); +hcnt1_2 = St.counts.low(ws, m4, m2, 1, 16n, Rt.Start.pages(), lw, {==}, {==}, hcnt1_4); +hcnt2_2 = St.counts.low(ws, m4, m2, 2, 18n, 1n, lw, {==}, {==}, hcnt2_4); +his2 : St.Is(n, Boot.state.of(regs, max, oks), m2) = (hregs2, (Unit{}, (hcnt1_2, (Unit{}, hcnt2_2)))); +hinv2 : Sp.Inv(n, top, two, Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, m2) = (hcalm2, (hroom2, (his2, (Unit{}, Unit{})))); (1n+k1, (m2, (hk1, (s3, (s2, (hsm1_2, (hsm2_2, (r5_2, (hinv2, %Equal.sym(Md.Cfg, Md.Steps(1n+k1, t2, most), Md.Step(t10, most), Sp.steps.succ(k1, t2, most)) : Aw.At(_, m2, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})), 0, two, 4294967295, gs2, xs, qs); hat2)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @wk2: Hs.Woke5(t2, m4, t3, 64, t6, 0, two, 4294967295, gs2, xs, qs, most) -> BootDone.at(2n, regs, n, top, two, at_turn, max, oks, t2, m4, xs, qs, most, gs2)}(Hs.wake5(t2, m4, t3, 64, t6, 0, two, 4294967295, gs2, xs, qs, most, hcalm4, r5_4, {==}, hat4))))))

# Full Boot.o2.of(regs) execution (either OOM or reaches Fn.turn() with Sp.Inv)
# -----------------------------------------------------------------------------

def BootEither.at(+b_oom: Nat, +b_done: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Either<&2, &2, BootOom.of(b_oom, c, most), Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs_fin => BootDone.at(b_done, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin)>>

def BootEither.of(regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  BootEither.at(48n, 48n, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)

def boot.either.weaken(+bo1: Nat, +bo2: Nat, +bd1: Nat, +bd2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  ho: L.Le(bo1, bo2), hd: L.Le(bd1, bd2),
  res: BootEither.at(bo1, bd1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)) ->
  BootEither.at(bo2, bd2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most):
  match res:
    case Inl{hoom}:
      Inl{boot.oom.weaken(bo1, bo2, c, most, ho, hoom)}
    case Inr{Tuple{+gs_f, hdone}}:
      Inr{(gs_f, boot.done.weaken(bd1, bd2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_f, hd, hdone))}

def boot.o2.after1(lt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +q1_u: U32, +sz0: U32,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hq1_le_most: K.Yes(U32.is_le(q1_u, most)),
  +elt1: {U32.is_lt(q1_u, Te.from_nat.of3()) == lt1 : Bool},
  hroom0: Fr.Room(m0, top),
  hstop: StopAt(n, m0, U32.add(pc, 68)),
  hask1: Bool.pick(Data, lt1, BootOom.of(8n, c, most),
    AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most))) ->
  BootEither.at(17n, 36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match lt1 elt1 hask1:
    case True{} _ hoom:
      Inl{boot.oom.weaken(8n, 17n, c, most, {==}, hoom)}
    case False{} elt1f Tuple{+k1, Tuple{+m1, Tuple{hk1, Tuple{+s3_1, Tuple{+s2_1, Tuple{hcalm1, Tuple{r4c1, Tuple{r5_1, Tuple{+hsz0_1, Tuple{+hsz1_1, Tuple{+hsz2_1, Tuple{+hbr1, Tuple{hbl_r1_0, hat1}}}}}}}}}}}}}:
      -t3 = U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48)
      +t2 = Boot.r2.of(regs)
      +gs1 = Te.rest.of2(gs0)
      +pages = Te.from_nat.of3()
      +hsz0_1a : {W.Size(m1, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_1
      +hsz1_1a : {W.Size(m1, 1) == Some{U32.mul(q1_u, 16384)} : Maybe<&2, U32>} = hsz1_1
      +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
      +hq1_lt = Q.le.lt.trans(q1_u, most, 65536, hq1_le_most, hmost_lt)
      +hle_pq1 = u32.lt.false.le(q1_u, pages, elt1f)
      +hroom1 = Fr.room.move(m0, m1, top, size.grow.other(m0, m1, 1, 0, q1_u, {==}, hbr1), hroom0)
      +fp33 : K.Yes(N.fits(32n, Rt.Start.pages())) = start.pages.fits()
      hbl_r1 = {(%boot.r1.xs(regs) : Bl.Block(_, n, m1, U32.add(pc, 8), U32.add(kc, 6)); hbl_r1_0) :
        Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
          Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, t2))}}, n, m1, U32.add(pc, 8), U32.add(kc, 6))}
      boot.counts.pair.cps(BootEither.at(17n, 36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
        Md.Steps(k1, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), 64, Fr.from_nat.of5(top, lt1), 0, two, 4294967295,
        1, 16n, Rt.Start.pages(), q1_u, sz0, U32.mul(q1_u, 16384), 0, Out.xs(Lk.Pages.ask(2, 1, 1, t2)), gs1, xs, qs, most,
        {==}, {==}, hle_pq1, fp33, hq1_lt, hsz1_1a, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r4c1, r5_1, {==}, hbl_r1, hat1,
        +k2 => +m2 => +m2a => +m2b => ws2a => +m2c => ws2b => hk2 => lw2a => hp2a => lw2b => hp2b => s3_2 => s2_2 => hcalm2 => r5_2 => hsz0_2 => +hsz1_2 => +hsz2_2 => hcnt1_2 => hbl_ask2 => hat2 =>
          (+t1 = Md.Steps.of3(k2, k1, c, most); +hroom2 = Fr.room.put(m2c, 0, St.At(17n), q1_u, 0, m2, top, hp2b,
            Fr.room.low(ws2b, m2b, m2c, top, lw2b,
              Fr.room.put(m2a, 0, St.At(16n), pages, 0, m2b, top, hp2a, Fr.room.low(ws2a, m1, m2a, top, lw2a, hroom1))))
          +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s3_2, s3_1)
          +s2_02 = same2.trans(m0, m1, m2, s2_1, s2_2)
          +hsm1_2 : SizeMost(m2, 1, most) = (q1_u, (hsz1_2, hq1_le_most))
          +q2_u = Sv.Spirv.grown(Sv.Spirv.answer(gs1), 0, 1, most)
          +h0_le_most : K.Yes(U32.is_le(0, most)) = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
          +hq2_le_most = grown.le.most(Sv.Spirv.answer(gs1), 0, 1, most, h0_le_most)
          +hq2_le_sz : K.Yes(U32.is_le(0, U32.mul(q2_u, 16384))) = u32.le.of.nat(0, U32.mul(q2_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q2_u, 16384))))
          +estp2 : {t3 == U32.add(pc, 68) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{8}}, Gr.G.k{4}}, Gr.G.k{48}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
          +hstop2 : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(t2)), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(t2), 12, boot.r2.count(regs, hlen)) : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, t3, U32.add(pc, 68), estp2) : StopAt(n, m2, _);
             stop.same3(n, m0, m2, U32.add(pc, 68), s3_02, hstop))
          +hask2 = boot.pages.ask(t1, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2),
            64, Fr.from_nat.of5(top, lt1), 0, two, 4294967295, 2, 1, 1, 0, 0, sz0, U32.mul(q1_u, 16384), 0, t2,
            gs1, xs, qs, most, {==}, {==}, hsz2_2, hsz0_2, hsz1_2, hsz2_2, hq2_le_sz, hcalm2, r5_2, {==}, hstop2, hbl_ask2, hat2)
          {\{True: _ => \{Tuple: +ko => \{Tuple: hko => eco => Inl{(Nat.add(Nat.add(k1, k2), ko), (Li.le.sum(Nat.add(k1, k2), 9n, ko, 8n, Li.le.sum(k1, 5n, k2, 4n, hk1, hk2), hko), Equal.trans(Md.Cfg, Md.Steps(Nat.add(Nat.add(k1, k2), ko), c, most), Md.Steps(ko, Md.Steps.of2(k1, k2, c, most), most), Md.end.of2(), Hs.steps.add(Nat.add(k1, k2), ko, c, most), (%Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), t1, Hs.steps.add(k1, k2, c, most)) : {Md.Steps(ko, _, most) == Md.end.of2() : Md.Cfg}; eco))))}; \{}}; \{}}; \{False: elt2f => hask2_ok => Inr{(Te.rest.of2(gs1), boot.done.chain(9n, 27n, regs, n, top, two, at_turn, max, oks, c, t1, Nat.add(k1, k2), m0, m2, xs, qs, most, Te.rest.of2(gs1), Li.le.sum(k1, 5n, k2, 4n, hk1, hk2), Hs.steps.add(k1, k2, c, most), s3_02, s2_02, boot.after.ask2.ok(regs, t1, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), top, two, at_turn, max, oks, q2_u, sz0, U32.mul(q1_u, 16384), gs1, xs, qs, most, hpl, hlen, hok, hmost_lt, hq2_le_most, elt2f, hroom2, hcnt1_2, hsm1_2, hask2_ok)))}; \{}}} : @lt22: Bool -> @+elt22: {U32.is_lt(q2_u, 1) == lt22 : Bool} -> @hask22: Bool.pick(Data, lt22, BootOom.of(8n, t1, most), AskOk(t1, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, from_nat.of2(top), 0, two, 4294967295, 2, q2_u, sz0, U32.mul(q1_u, 16384), 0, t2, gs1, xs, qs, most)) -> BootEither.at(Nat.add(9n, 8n), Nat.add(9n, 27n), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most)}(U32.is_lt(q2_u, 1), {==}, hask2)))

# LAW: execute Boot.o2.of(regs) from any state with Fr.Room and buffers 1, 2 empty
def boot.o2(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hsz0: {W.Size(m0, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0), hroom0: Fr.Room(m0, top),
  hbl: Bl.Block(Out.xs(Boot.o2.of(regs)), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, from_nat.of2(top), 0, two, 4294967295, gs0, xs, qs)) ->
  BootEither.at(17n, 36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  +pages = Te.from_nat.of3()
  +q1_u = Sv.Spirv.grown(Sv.Spirv.answer(gs0), 0, pages, most)
  +h0_le_most : K.Yes(U32.is_le(0, most)) = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
  +hq1_le_most = grown.le.most(Sv.Spirv.answer(gs0), 0, pages, most, h0_le_most)
  +hq1_le_sz : K.Yes(U32.is_le(0, U32.mul(q1_u, 16384))) = u32.le.of.nat(0, U32.mul(q1_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q1_u, 16384))))
  with.dup.block(BootEither.at(17n, 36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
    Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl, hbl_a => hbl_b =>
      +hstop : StopAt(n, m0, U32.add(pc, 68)) =
        (%boot.o2.drop17(regs, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 68), kc2)>;
         block.drop(17n, Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl_a))
      +estp1 : {U32.add(U32.add(pc, 4), 64) == U32.add(pc, 68) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{64}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
      +hstop1 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n))) =
        (%Equal.sym(U32, Cd.Out.count(Boot.r1.of(regs)), 16, boot.r1.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
         %Equal.sym(U32, U32.add(U32.add(pc, 4), 64), U32.add(pc, 68), estp1) : StopAt(n, m0, _); hstop)
      +hask1 = boot.pages.ask(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295,
        1, pages, pages, 0, 0, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most, {==}, {==}, hsz1, hsz0, hsz1, hsz2, hq1_le_sz, hcalm, r5, {==}, hstop1, hbl_b, hat)
      boot.o2.after1(U32.is_lt(q1_u, pages), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, q1_u, sz0, gs0, xs, qs, most,
        hpl, hlen, hok, hmost_lt, hq1_le_most, {==}, hroom0, hstop, hask1))

# Full Boot.out.of(regs, ...) execution (handles optional buffer-0 grow when 1 < Frames.pages(top))
# -------------------------------------------------------------------------------------------------

def boot.either.chain(+b0: Nat, +bo: Nat, +bd: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +k0: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hk0: L.Le(k0, b0), +s3_0: Bl.Same3(m0, m1), +s2_0: SameBuf2(m0, m1),
  res: BootEither.at(bo, bd, regs, n, top, two, at_turn, max, oks, Md.Steps(k0, c, most), m1, xs, qs, most)) ->
  BootEither.at(Nat.add(b0, bo), Nat.add(b0, bd), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match res:
    case Inl{Tuple{+k2, Tuple{hk2, ec2}}}:
      Inl{(Nat.add(k0, k2), (Li.le.sum(k0, b0, k2, bo, hk0, hk2),
        (%ec2 : {Md.Steps.of2(k0, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k0, k2, c, most))))}
    case Inr{Tuple{+gs_f, hdone}}:
      Inr{(gs_f, boot.done.chain(b0, bd, regs, n, top, two, at_turn, max, oks, c, Md.Steps(k0, c, most), k0, m0, m1, xs, qs, most, gs_f, hk0, {==}, s3_0, s2_0, hdone))}

def boot.run.after0(lt0: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +fp_u: U32, +q0_u: U32,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hq0_lt: K.Yes(U32.is_lt(q0_u, 65536)),
  +hfp_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u))),
  +elt0: {U32.is_lt(q0_u, fp_u) == lt0 : Bool},
  hask0: Bool.pick(Data, lt0, BootOom.of(8n, c, most),
    AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), gs0, xs, qs, most))) ->
  BootEither.at(22n, 41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match lt0 elt0 hask0:
    case True{} _ hoom:
      Inl{boot.oom.weaken(8n, 22n, c, most, {==}, hoom)}
    case False{} elt0f Tuple{+k0, Tuple{+m1, Tuple{hk0, Tuple{+s3_0, Tuple{+s2_0, Tuple{hcalm1, Tuple{_, Tuple{r5_1, Tuple{+hsz0_1, Tuple{+hsz1_1, Tuple{+hsz2_1, Tuple{_, Tuple{hbl_o2, hat1}}}}}}}}}}}}}:
      +gs1 = Te.rest.of2(gs0)
      +hsz0_1a : {W.Size(m1, 0) == Some{U32.mul(q0_u, 16384)} : Maybe<&2, U32>} = hsz0_1
      +hsz1_1a : {W.Size(m1, 1) == Some{0} : Maybe<&2, U32>} = hsz1_1
      +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
      +q0n = U32.to_nat(q0_u)
      +fq0 : K.Yes(N.fits(16n, q0n)) = u32.lt_most.fits16(q0_u, hq0_lt)
      +hle_fp_q0 : Li.Le(U32.to_nat(fp_u), q0n) = Q.le.nat(fp_u, q0_u, u32.lt.false.le(q0_u, fp_u, elt0f))
      +hle_end : Li.Le(Fr.Frame.end(top), Q.times2(13n, q0n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, q0n), hfp_end,
          (%Dou.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, q0n));
           %Dou.mul.times2(13n, q0n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Li.le.mul(U32.to_nat(fp_u), q0n, Q.times2(13n, 1n), hle_fp_q0)))
      +hroom1 : Fr.Room(m1, top) =
        (q0n, ((%Equal.sym(U32, U32.from_nat(q0n), q0_u, U321.back(q0_u)) : {W.Size(m1, 0) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz0_1a), (fq0, hle_end)))
      boot.either.chain(5n, 17n, 36n, regs, n, top, two, at_turn, max, oks, c, k0, m0, m1, xs, qs, most, hk0, s3_0, s2_0,
        boot.o2(regs, Md.Steps(k0, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), top, two, at_turn, max, oks, U32.mul(q0_u, 16384),
          gs1, xs, qs, most, hpl, hlen, hok, hmost_lt, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r5_1, hroom1, hbl_o2, hat1))

def boot.run.branch(gt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: K.Yes(N.fits(24n, top)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  +egt1: {U32.is_lt(1, Te.pages.of2(top)) == gt1 : Bool},
  hbl: Bl.Block(Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(Te.pages.of2(top), 1), Te.pages.of2(top), Boot.o2.of(regs)), Boot.o2.of(regs))), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, from_nat.of2(top), 0, two, 4294967295, gs0, xs, qs)) ->
  BootEither.at(22n, 41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match gt1 egt1 hbl:
    case False{} egt1f hbl_o2:
      +fp_u = Te.pages.of2(top)
      +hfp_end = frames.pages.end(top, htop)
      +hfp_le1 : Li.Le(U32.to_nat(fp_u), 1n) = Q.le.nat(fp_u, 1, u32.lt.false.le(1, fp_u, egt1f))
      +hend1 : Li.Le(Fr.Frame.end(top), Q.times2(13n, 1n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, 1n), hfp_end,
          (%Dou.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, 1n));
           %Dou.mul.times2(13n, 1n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Li.le.mul(U32.to_nat(fp_u), 1n, Q.times2(13n, 1n), hfp_le1)))
      +hroom0 : Fr.Room(m0, top) = (1n, (hsz0, ({==}, hend1)))
      boot.either.weaken(17n, 22n, 36n, 41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most, {==}, {==},
        boot.o2(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, 16384, gs0, xs, qs, most, hpl, hlen, hok, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, hroom0, hbl_o2, hat))
    case True{} _ hbl_ask0:
      +t3 = Boot.o2.of(regs)
      +fp_u = Te.pages.of2(top)
      +hfp_end = frames.pages.end(top, htop)
      +req0 = U32.sub(fp_u, 1)
      +t2 = Sv.Spirv.grown(Sv.Spirv.answer(gs0), 1, req0, most)
      +q0_u = t2
      +hgl = {{\{True: +x0 => +elt => (grown.ge.old(x0, 1, req0, most, elt), Q.le.lt.trans(Sv.Spirv.grown(x0, 1, req0, most), most, 65536, grown.le.most(x0, 1, req0, most, elt), hmost_lt)); \{False: \{None: _ => (U321.le.same(1), {==}); \{Some: +k => elf => (-t1 = Bool.pick(U32, U32.is_lt(U32.sub(most, 1), req0), 1, U32.add(1, U32.add(req0, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, 1), req0))))))); (%Equal.sym(Bool, U32.is_le(1, most), False{}, elf) : K.P2(K.Yes(U32.is_le(1, Bool.pick(U32, _, t1, 1))), K.Yes(U32.is_lt(Bool.pick(U32, _, t1, 1), 65536))); (U321.le.same(1), {==}))); \{}}}; \{}}} : @le2: Bool -> @x2: Maybe<&2, Nat> -> @+ele2: {U32.is_le(1, most) == le2 : Bool} -> K.P2(K.Yes(U32.is_le(1, Sv.Spirv.grown(x2, 1, req0, most))), K.Yes(U32.is_lt(Sv.Spirv.grown(x2, 1, req0, most), 65536)))}(U32.is_le(1, most), Sv.Spirv.answer(gs0), {==}) : K.P2(K.Yes(U32.is_le(1, t2)), K.Yes(U32.is_lt(t2, 65536)))}
      +h1_le_q0 = K.p2.fst({U32.is_le(1, q0_u) == gt1 : Bool}, {U32.is_lt(q0_u, 65536) == gt1 : Bool}, hgl)
      +hq0_lt = K.p2.snd({U32.is_le(1, q0_u) == gt1 : Bool}, {U32.is_lt(q0_u, 65536) == gt1 : Bool}, hgl)
      +hsz_le : {U32.is_le(16384, U32.mul(q0_u, 16384)) == gt1 : Bool} =
        u32.mul.page.le(1, q0_u, h1_le_q0, hq0_lt)
      with.dup.block(BootEither.at(22n, 41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
        Out.xs(Lk.Pages.ask(0, req0, fp_u, t3)), n, m0, pc, kc, hbl_ask0, hbl_ask0_a => hbl_ask0_b =>
          +hstop0_raw : StopAt(n, m0, U32.add(pc, 76)) =
            (%boot.ask0.drop19(regs, req0, fp_u, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 76), kc2)>;
             block.drop(19n, Out.xs(Lk.Pages.ask(0, req0, fp_u, t3)), n, m0, pc, kc, hbl_ask0_a))
          +estp0 : {U32.add(U32.add(pc, 4), 72) == U32.add(pc, 76) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{72}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{76}}, {==})
          +hstop0 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(t3)), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(t3), 18, boot.o2.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, U32.add(U32.add(pc, 4), 72), U32.add(pc, 76), estp0) : StopAt(n, m0, _); hstop0_raw)
          +hask0 = boot.pages.ask(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295,
            0, req0, fp_u, 1, 16384, 16384, 0, 0, t3, gs0, xs, qs, most, {==}, {==}, hsz0, hsz0, hsz1, hsz2, hsz_le, hcalm, r5, {==}, hstop0, hbl_ask0_b, hat)
          boot.run.after0(U32.is_lt(q0_u, fp_u), regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, fp_u, q0_u, gs0, xs, qs, most,
            hpl, hlen, hok, hmost_lt, hq0_lt, hfp_end, {==}, hask0))

# Non-OOM theorem: when grows are granted and most covers frames_pages, Rt.Start.pages(), and 1
# ---------------------------------------------------------------------------------------------

def BootGranted.at(+bound: Nat, regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs_fin =>
    K.P2(K.Yes(Sv.Spirv.grants(gs_fin)), BootDone.at(bound, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_fin))>

def BootGranted.of(regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  BootGranted.at(48n, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)

def boot.granted.weaken(+b1: Nat, +b2: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hle: L.Le(b1, b2), res: BootGranted.at(b1, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most)) ->
  BootGranted.at(b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most):
  (+gs_f, (hgr_f, hdone)) = res
  (gs_f, (hgr_f, boot.done.weaken(b1, b2, regs, n, top, two, at_turn, max, oks, c, m, xs, qs, most, gs_f, hle, hdone)))

def boot.o2.ok.after1(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32,
  +q1_u: U32, +g2k: Nat, +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +eg2: {Sv.Spirv.answer(Te.rest.of2(gs0)) == Some{g2k} : Maybe<&2, Nat>},
  +hgrants2: K.Yes(Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, Te.rest.of2(gs0)))),
  +hmost_1: K.Yes(U32.is_le(1, most)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hq1_le_most: K.Yes(U32.is_le(q1_u, most)),
  +hnlt1: K.No(U32.is_lt(q1_u, Te.from_nat.of3())),
  hroom0: Fr.Room(m0, top), hstop: StopAt(n, m0, U32.add(pc, 68)),
  hask1: AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most)) ->
  BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  (+k1, (+m1, (hk1, (+s3_1, (+s2_1, (hcalm1, (r4c1, (r5_1, (+hsz0_1, (+hsz1_1, (+hsz2_1, (+hbr1, (hbl_r1_0, hat1))))))))))))) = hask1
  +pages = Te.from_nat.of3()
  +gs1 = Te.rest.of2(gs0)
  +gs2 = Te.rest.of2(gs1)
  +hsz0_1a : {W.Size(m1, 0) == Some{sz0} : Maybe<&2, U32>} = hsz0_1
  +hsz1_1a : {W.Size(m1, 1) == Some{U32.mul(q1_u, 16384)} : Maybe<&2, U32>} = hsz1_1
  +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
  +hq1_lt = Q.le.lt.trans(q1_u, most, 65536, hq1_le_most, hmost_lt)
  +hle_pq1 = u32.lt.false.le(q1_u, pages, hnlt1)
  +hroom1 = Fr.room.move(m0, m1, top, size.grow.other(m0, m1, 1, 0, q1_u, {==}, hbr1), hroom0)
  +fp33 : K.Yes(N.fits(32n, Rt.Start.pages())) = start.pages.fits()
  hbl_r1 = {(%boot.r1.xs(regs) : Bl.Block(_, n, m1, U32.add(pc, 8), U32.add(kc, 6)); hbl_r1_0) :
    Bl.Block(Con{Cd.Instr{Ma.Op.set{}, Cd.Const(pages, 0), Cd.Ref.any{}, 0, Cd.Word32.k{16}},
      Con{Cd.Instr{Ma.Op.set{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{17}}, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs)))}}, n, m1, U32.add(pc, 8), U32.add(kc, 6))}
  boot.counts.pair.cps(BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
    Md.Steps(k1, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), 64, from_nat.of2(top), 0, two, 4294967295,
    1, 16n, Rt.Start.pages(), q1_u, sz0, U32.mul(q1_u, 16384), 0, Out.xs(Lk.Pages.ask(2, 1, 1, Boot.r2.of(regs))), gs1, xs, qs, most,
    {==}, {==}, hle_pq1, fp33, hq1_lt, hsz1_1a, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r4c1, r5_1, {==}, hbl_r1, hat1,
    +k2 => +m2 => +m2a => +m2b => ws2a => +m2c => ws2b => hk2 => lw2a => hp2a => lw2b => hp2b => s3_2 => s2_2 => hcalm2 => r5_2 => hsz0_2 => +hsz1_2 => +hsz2_2 => hcnt1_2 => hbl_ask2 => hat2 =>
      +hroom2 = Fr.room.put(m2c, 0, St.At(17n), q1_u, 0, m2, top, hp2b,
        Fr.room.low(ws2b, m2b, m2c, top, lw2b,
          Fr.room.put(m2a, 0, St.At(16n), pages, 0, m2b, top, hp2a, Fr.room.low(ws2a, m1, m2a, top, lw2a, hroom1))))
      +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s3_2, s3_1)
      +s2_02 = same2.trans(m0, m1, m2, s2_1, s2_2)
      +hsm1_2 : SizeMost(m2, 1, most) = (q1_u, (hsz1_2, hq1_le_most))
      +h0_le_most : K.Yes(U32.is_le(0, most)) = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
      +q2_u = Sv.Spirv.grown(Sv.Spirv.answer(gs1), 0, 1, most)
      +hq2_le_most = grown.le.most(Sv.Spirv.answer(gs1), 0, 1, most, h0_le_most)
      +hq2_le_sz : K.Yes(U32.is_le(0, U32.mul(q2_u, 16384))) = u32.le.of.nat(0, U32.mul(q2_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q2_u, 16384))))
      +hnlt2 : K.No(U32.is_lt(q2_u, 1)) =
        (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs1), Some{g2k}, eg2) : K.No(U32.is_lt(Sv.Spirv.grown(_, 0, 1, most), 1));
         grown.ok(g2k, 0, 1, most, h0_le_most, Q.le.nat(1, most, hmost_1)))
      +estp2 : {U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48) == U32.add(pc, 68) : U32} =
        Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{8}}, Gr.G.k{4}}, Gr.G.k{48}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
      +hstop2 : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r2.of(regs))), 1), 2n))) =
        (%Equal.sym(U32, Cd.Out.count(Boot.r2.of(regs)), 12, boot.r2.count(regs, hlen)) : StopAt(n, m2, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
         %Equal.sym(U32, U32.add(U32.add(U32.add(U32.add(pc, 8), 8), 4), 48), U32.add(pc, 68), estp2) : StopAt(n, m2, _);
         stop.same3(n, m0, m2, U32.add(pc, 68), s3_02, hstop))
      +c2 = Md.Steps.of3(k2, k1, c, most)
      +hask2 : AskOk(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, from_nat.of2(top), 0, two, 4294967295, 2, q2_u, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), gs1, xs, qs, most) =
        (%hnlt2 : Bool.pick(Data, _, BootOom.of(8n, c2, most), AskOk(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, from_nat.of2(top), 0, two, 4294967295, 2, q2_u, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), gs1, xs, qs, most));
         boot.pages.ask(c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), 64, from_nat.of2(top), 0, two, 4294967295,
           2, 1, 1, 0, 0, sz0, U32.mul(q1_u, 16384), 0, Boot.r2.of(regs), gs1, xs, qs, most, {==}, {==}, hsz2_2, hsz0_2, hsz1_2, hsz2_2, hq2_le_sz, hcalm2, r5_2, {==}, hstop2, hbl_ask2, hat2))
      (gs2, (hgrants2,
        boot.done.chain(9n, 27n, regs, n, top, two, at_turn, max, oks, c, c2, Nat.add(k1, k2), m0, m2, xs, qs, most, gs2, Li.le.sum(k1, 5n, k2, 4n, hk1, hk2), Hs.steps.add(k1, k2, c, most), s3_02, s2_02,
          boot.after.ask2.ok(regs, c2, n, m2, U32.add(U32.add(pc, 8), 8), U32.add(U32.add(kc, 6), 2), top, two, at_turn, max, oks, q2_u, sz0, U32.mul(q1_u, 16384),
            gs1, xs, qs, most, hpl, hlen, hok, hmost_lt, hq2_le_most, hnlt2, hroom2, hcnt1_2, hsm1_2, hask2)))))

def boot.o2.ok(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>, +sz0: U32,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hgrants: K.Yes(Sv.Spirv.grants(gs0)),
  +hmost_33: K.Yes(U32.is_le(Te.from_nat.of3(), most)),
  +hmost_1: K.Yes(U32.is_le(1, most)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hsz0: {W.Size(m0, 0) == Some{sz0} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0), hroom0: Fr.Room(m0, top),
  hbl: Bl.Block(Out.xs(Boot.o2.of(regs)), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, from_nat.of2(top), 0, two, 4294967295, gs0, xs, qs)) ->
  BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  +pages = Te.from_nat.of3()
  +gs1 = Te.rest.of2(gs0)
  with.dup.block(BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
    Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl, hbl_a => hbl_b =>
      grants.split.cps(BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most), gs0, hgrants, +g1k => eg1 => +hgrants1 =>
        grants.split.cps(BootGranted.at(36n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most), gs1, hgrants1, g2k => eg2 => +hgrants2 =>
          +h0_le_most : K.Yes(U32.is_le(0, most)) = u32.le.of.nat(0, most, K.le.add(0n, U32.to_nat(most)))
          +q1_u = Sv.Spirv.grown(Sv.Spirv.answer(gs0), 0, pages, most)
          +hq1_le_most = grown.le.most(Sv.Spirv.answer(gs0), 0, pages, most, h0_le_most)
          +hq1_le_sz : K.Yes(U32.is_le(0, U32.mul(q1_u, 16384))) = u32.le.of.nat(0, U32.mul(q1_u, 16384), K.le.add(0n, U32.to_nat(U32.mul(q1_u, 16384))))
          +e0p : {U32.add(0, pages) == pages : U32} = Gr.eq([], [pages], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==})
          +hnlt1 : K.No(U32.is_lt(q1_u, pages)) =
            (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs0), Some{g1k}, eg1) : K.No(U32.is_lt(Sv.Spirv.grown(_, 0, pages, most), pages));
             %e0p : K.No(U32.is_lt(Sv.Spirv.grown(Some{g1k}, 0, pages, most), _));
             grown.ok(g1k, 0, pages, most, h0_le_most, Q.le.nat(pages, most, hmost_33)))
          +hstop : StopAt(n, m0, U32.add(pc, 68)) =
            (%boot.o2.drop17(regs, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 68), kc2)>;
             block.drop(17n, Out.xs(Boot.o2.of(regs)), n, m0, pc, kc, hbl_a))
          +estp1 : {U32.add(U32.add(pc, 4), 64) == U32.add(pc, 68) : U32} =
            Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{64}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{68}}, {==})
          +hstop1 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.r1.of(regs))), 1), 2n))) =
            (%Equal.sym(U32, Cd.Out.count(Boot.r1.of(regs)), 16, boot.r1.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
             %Equal.sym(U32, U32.add(U32.add(pc, 4), 64), U32.add(pc, 68), estp1) : StopAt(n, m0, _); hstop)
          +hask1 : AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most) =
            (%hnlt1 : Bool.pick(Data, _, BootOom.of(8n, c, most), AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 1, q1_u, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most));
             boot.pages.ask(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295,
               1, pages, pages, 0, 0, sz0, 0, 0, Boot.r1.of(regs), gs0, xs, qs, most, {==}, {==}, hsz1, hsz0, hsz1, hsz2, hq1_le_sz, hcalm, r5, {==}, hstop1, hbl_b, hat))
          boot.o2.ok.after1(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, sz0, q1_u, g2k, gs0, xs, qs, most,
            hpl, hlen, hok, eg2, hgrants2, hmost_1, hmost_lt, hq1_le_most, hnlt1, hroom0, hstop, hask1))))

def boot.granted.chain(+b0: Nat, +bd: Nat, +regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +c: Md.Cfg, +k0: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers,
  +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, hk0: L.Le(k0, b0), +s3_0: Bl.Same3(m0, m1), +s2_0: SameBuf2(m0, m1),
  res: BootGranted.at(bd, regs, n, top, two, at_turn, max, oks, Md.Steps(k0, c, most), m1, xs, qs, most)) ->
  BootGranted.at(Nat.add(b0, bd), regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  (+gs_f, (hgr_f, hdone)) = res
  (gs_f, (hgr_f, boot.done.chain(b0, bd, regs, n, top, two, at_turn, max, oks, c, Md.Steps(k0, c, most), k0, m0, m1, xs, qs, most, gs_f, hk0, {==}, s3_0, s2_0, hdone)))

def boot.ok.after0(+regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +fp_u: U32, +q0_u: U32, +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +hgrants1: K.Yes(Sv.Spirv.grants(Te.rest.of2(gs0))),
  +hmost_33: K.Yes(U32.is_le(Te.from_nat.of3(), most)),
  +hmost_1: K.Yes(U32.is_le(1, most)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hq0_lt: K.Yes(U32.is_lt(q0_u, 65536)),
  +hnlt0: K.No(U32.is_lt(q0_u, fp_u)),
  +hfp_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u))),
  hask0: AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), gs0, xs, qs, most)) ->
  BootGranted.at(41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  (+k0, (+m1, (hk0, (+s3_0, (+s2_0, (hcalm1, (_, (r5_1, (+hsz0_1, (+hsz1_1, (+hsz2_1, (_, (hbl_o2, hat1))))))))))))) = hask0
  +gs1 = Te.rest.of2(gs0)
  +hsz0_1a : {W.Size(m1, 0) == Some{U32.mul(q0_u, 16384)} : Maybe<&2, U32>} = hsz0_1
  +hsz1_1a : {W.Size(m1, 1) == Some{0} : Maybe<&2, U32>} = hsz1_1
  +hsz2_1a : {W.Size(m1, 2) == Some{0} : Maybe<&2, U32>} = hsz2_1
  +q0n = U32.to_nat(q0_u)
  +fq0 : K.Yes(N.fits(16n, q0n)) = u32.lt_most.fits16(q0_u, hq0_lt)
  +hle_fp_q0 : Li.Le(U32.to_nat(fp_u), q0n) = Q.le.nat(fp_u, q0_u, u32.lt.false.le(q0_u, fp_u, hnlt0))
  +hle_end : Li.Le(Fr.Frame.end(top), Q.times2(13n, q0n)) =
    K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, q0n), hfp_end,
      (%Dou.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, q0n));
       %Dou.mul.times2(13n, q0n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
       Li.le.mul(U32.to_nat(fp_u), q0n, Q.times2(13n, 1n), hle_fp_q0)))
  +hroom1 : Fr.Room(m1, top) =
    (q0n, ((%Equal.sym(U32, U32.from_nat(q0n), q0_u, U321.back(q0_u)) : {W.Size(m1, 0) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz0_1a), (fq0, hle_end)))
  boot.granted.chain(5n, 36n, regs, n, top, two, at_turn, max, oks, c, k0, m0, m1, xs, qs, most, hk0, s3_0, s2_0,
    boot.o2.ok(regs, Md.Steps(k0, c, most), n, m1, U32.add(pc, 8), U32.add(kc, 6), top, two, at_turn, max, oks, U32.mul(q0_u, 16384),
      gs1, xs, qs, most, hpl, hlen, hok, hgrants1, hmost_33, hmost_1, hmost_lt, hsz0_1a, hsz1_1a, hsz2_1a, hcalm1, r5_1, hroom1, hbl_o2, hat1))

def boot.ok.branch(gt1: Bool, +regs: List<&2, Nt.Wd>, +c: Md.Cfg, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32,
  +top: Nat, +two: U32, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +gs0: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: K.Yes(N.fits(24n, top)),
  +hgrants: K.Yes(Sv.Spirv.grants(gs0)),
  +hmost_fp: K.Yes(U32.is_le(Te.pages.of2(top), most)),
  +hmost_33: K.Yes(U32.is_le(Te.from_nat.of3(), most)),
  +hmost_1: K.Yes(U32.is_le(1, most)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +hsz0: {W.Size(m0, 0) == Some{16384} : Maybe<&2, U32>},
  +hsz1: {W.Size(m0, 1) == Some{0} : Maybe<&2, U32>},
  +hsz2: {W.Size(m0, 2) == Some{0} : Maybe<&2, U32>},
  hcalm: Aw.Calm(m0, two), r5: Ov.Reads(m0, 0, 5, 0),
  +egt1: {U32.is_lt(1, Te.pages.of2(top)) == gt1 : Bool},
  hbl: Bl.Block(Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(Te.pages.of2(top), 1), Te.pages.of2(top), Boot.o2.of(regs)), Boot.o2.of(regs))), n, m0, pc, kc),
  hat: Aw.At(c, m0, pc, 64, from_nat.of2(top), 0, two, 4294967295, gs0, xs, qs)) ->
  BootGranted.at(41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most):
  match gt1 egt1 hbl:
    case False{} egt1f hbl_o2:
      +fp_u = Te.pages.of2(top)
      +hfp_end = frames.pages.end(top, htop)
      +hfp_le1 : Li.Le(U32.to_nat(fp_u), 1n) = Q.le.nat(fp_u, 1, u32.lt.false.le(1, fp_u, egt1f))
      +hend1 : Li.Le(Fr.Frame.end(top), Q.times2(13n, 1n)) =
        K.le.trans(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(fp_u)), Q.times2(13n, 1n), hfp_end,
          (%Dou.mul.times2(13n, U32.to_nat(fp_u)) : Li.Le(_, Q.times2(13n, 1n));
           %Dou.mul.times2(13n, 1n) : Li.Le(Nat.mul(U32.to_nat(fp_u), Q.times2(13n, 1n)), _);
           Li.le.mul(U32.to_nat(fp_u), 1n, Q.times2(13n, 1n), hfp_le1)))
      +hroom0 : Fr.Room(m0, top) = (1n, (hsz0, ({==}, hend1)))
      boot.granted.weaken(36n, 41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most, {==},
        boot.o2.ok(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, 16384, gs0, xs, qs, most,
          hpl, hlen, hok, hgrants, hmost_33, hmost_1, hmost_lt, hsz0, hsz1, hsz2, hcalm, r5, hroom0, hbl_o2, hat))
    case True{} egt1t hbl_ask0:
      +fp_u = Te.pages.of2(top)
      +hfp_end = frames.pages.end(top, htop)
      +req0 = U32.sub(fp_u, 1)
      +h1_le_fp : {U32.is_le(1, fp_u) == gt1 : Bool} =
        u32.le.of.nat(1, fp_u, Li.le([U32.to_nat(fp_u)], [Li.F{Li.C{2n}, Li.V{0n}}], Li.C{1n}, Li.V{0n}, (K.lt.le(1n, U32.to_nat(fp_u), Q.lt.nat(1, fp_u, egt1t)), {==})))
      with.dup.block(BootGranted.at(41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most),
        Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0, hbl_ask0_a => hbl_ask0_b =>
          grants.split.cps(BootGranted.at(41n, regs, n, top, two, at_turn, max, oks, c, m0, xs, qs, most), gs0, hgrants, +g0k => eg0 => +hgrants1 =>
            +q0_u = Sv.Spirv.grown(Sv.Spirv.answer(gs0), 1, req0, most)
            +h1_le_q0 = grown.ge.old(Sv.Spirv.answer(gs0), 1, req0, most, hmost_1)
            +hq0_le_most = grown.le.most(Sv.Spirv.answer(gs0), 1, req0, most, hmost_1)
            +hq0_lt = Q.le.lt.trans(q0_u, most, 65536, hq0_le_most, hmost_lt)
            +hsz_le : {U32.is_le(16384, U32.mul(q0_u, 16384)) == gt1 : Bool} = u32.mul.page.le(1, q0_u, h1_le_q0, hq0_lt)
            +e_sum_nat : {Nat.add(1n, U32.to_nat(req0)) == U32.to_nat(fp_u) : Nat} =
              (%Equal.sym(Nat, U32.to_nat(req0), Nat.sub(U32.to_nat(fp_u), 1n), u32.sub.to(fp_u, 1, h1_le_fp)) : {Nat.add(1n, _) == U32.to_nat(fp_u) : Nat};
               K.le.sub(1n, U32.to_nat(fp_u), Q.le.nat(1, fp_u, h1_le_fp)))
            +e_sum_u32 : {U32.add(1, req0) == fp_u : U32} =
              Gr.eq([], [fp_u], Gr.G.a{Gr.G.k{1}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, Gr.G.v{0n}, {==})
            +hnlt0 : K.No(U32.is_lt(q0_u, fp_u)) =
              (%Equal.sym(Maybe<&2, Nat>, Sv.Spirv.answer(gs0), Some{g0k}, eg0) : K.No(U32.is_lt(Sv.Spirv.grown(_, 1, req0, most), fp_u));
               %e_sum_u32 : K.No(U32.is_lt(Sv.Spirv.grown(Some{g0k}, 1, req0, most), _));
               grown.ok(g0k, 1, req0, most, hmost_1,
                 (%Equal.sym(Nat, Nat.add(1n, U32.to_nat(req0)), U32.to_nat(fp_u), e_sum_nat) : Li.Le(_, U32.to_nat(most));
                  Q.le.nat(fp_u, most, hmost_fp))))
            +hstop0_raw : StopAt(n, m0, U32.add(pc, 76)) =
              (%boot.ask0.drop19(regs, req0, fp_u, hlen) : Sigma<&2, &2, U32, kc2 => Bl.Block(_, n, m0, U32.add(pc, 76), kc2)>;
               block.drop(19n, Out.xs(Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))), n, m0, pc, kc, hbl_ask0_a))
            +estp0 : {U32.add(U32.add(pc, 4), 72) == U32.add(pc, 76) : U32} =
              Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{72}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{76}}, {==})
            +hstop0 : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(Cd.Out.count(Boot.o2.of(regs))), 1), 2n))) =
              (%Equal.sym(U32, Cd.Out.count(Boot.o2.of(regs)), 18, boot.o2.count(regs, hlen)) : StopAt(n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.sub(U32.inc(_), 1), 2n)));
               %Equal.sym(U32, U32.add(U32.add(pc, 4), 72), U32.add(pc, 76), estp0) : StopAt(n, m0, _); hstop0_raw)
            +hask0 : AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), gs0, xs, qs, most) =
              (%hnlt0 : Bool.pick(Data, _, BootOom.of(8n, c, most), AskOk(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295, 0, q0_u, 16384, 0, 0, Boot.o2.of(regs), gs0, xs, qs, most));
               boot.pages.ask(c, n, m0, pc, kc, 64, from_nat.of2(top), 0, two, 4294967295,
                 0, req0, fp_u, 1, 16384, 16384, 0, 0, Boot.o2.of(regs), gs0, xs, qs, most, {==}, {==}, hsz0, hsz0, hsz1, hsz2, hsz_le, hcalm, r5, {==}, hstop0, hbl_ask0_b, hat))
            boot.ok.after0(regs, c, n, m0, pc, kc, top, two, at_turn, max, oks, fp_u, q0_u, gs0, xs, qs, most,
              hpl, hlen, hok, hgrants1, hmost_33, hmost_1, hmost_lt, hq0_lt, hnlt0, hfp_end, hask0)))

# End-to-end startup from Md.Start(EntryCode(2*top, linked), ...) to Fn.turn()
# ----------------------------------------------------------------------------

def boot.out.count.if(gt1: Bool, +regs: List<&2, Nt.Wd>, +fp_u: U32, +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {Cd.Out.count(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs))) ==
   U32.from_nat(List.length(&2, Cd.Instr, Out.xs(Bool.pick(Cd.Out, gt1, Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs))))) : U32}:
  match gt1:
    case True{}:
      +req0 = U32.sub(fp_u, 1)
      -t1 = Lk.Pages.ask(0, req0, fp_u, Boot.o2.of(regs))
      -t2 = List.length(&2, Cd.Instr, Out.xs(t1))
      +c_lhs : {Cd.Out.count(t1) == 20 : U32} =
        %boot.o2.count(regs, hlen) : {Cd.Out.count(t1) == U32.inc(U32.inc(_)) : U32}
        out.count.pages.ask(0, req0, fp_u, Boot.o2.of(regs))
      +l_rhs : {t2 == 20n : Nat} =
        %boot.o2.len(regs, hlen) : {t2 == 2n+_ : Nat}
        %out.xs.pages.ask(0, req0, fp_u, Boot.o2.of(regs)) : {t2 == List.length(&2, Cd.Instr, _) : Nat}
        {==}
      %Equal.sym(Nat, t2, 20n, l_rhs) : {Cd.Out.count(t1) == U32.from_nat(_) : U32}
      c_lhs
    case False{}:
      %Equal.sym(Nat, List.length(&2, Cd.Instr, Out.xs(Boot.o2.of(regs))), 18n, boot.o2.len(regs, hlen)) : {Cd.Out.count(Boot.o2.of(regs)) == U32.from_nat(_) : U32}
      boot.o2.count(regs, hlen)

def boot.out.block.of(o: Cd.Out, +n: Re.Nums, +m: Mm.Buffers,
  ecnt: {Cd.Out.count(o) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(o))) : U32},
  hc: De.Code(De.Link.words(La.Body.ws(Cd.Out.body(o, Lk.Fn.boot(), 0n)), n, Nil{}), m, 5)) ->
  Sigma<&2, &2, U32, kc => Bl.Block(Out.xs(o), n, m, 6, kc)>:
  match o ecnt hc:
    case Cd.Out{+cnt, +t, +xs} ecnt0 hc0:
      +r = La.out.body.block(cnt, t, xs, Lk.Fn.boot(), 0n, n, m, 5, ecnt0, hc0)
      (U32.add(6, Te.shln.of2(xs)),
       K.p2.snd(F.At(m, 3, 5, 0), Bl.Block(xs, n, m, 6, U32.add(6, Te.shln.of2(xs))), r))

# LAW: From Md.Start on EntryCode(2*top, linked) where boot body for regs sits at pc = 5,
# when grants(grows) == True and frames_pages, Rt.Start.pages(), 1 <= most < 65536,
# the machine enters Boot.out.of(regs, ...) at pc = 6, never OOMs, and reaches Fn.turn() within 48 steps.
def start.boot.ok(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: K.Yes(N.fits(24n, top)),
  +hgrants: K.Yes(Sv.Spirv.grants(grows)),
  +hmost_fp: K.Yes(U32.is_le(Te.pages.of2(top), most)),
  +hmost_33: K.Yes(U32.is_le(Te.from_nat.of3(), most)),
  +hmost_1: K.Yes(U32.is_le(1, most)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: K.Yes(Nat.is_le(List.length(&2, U32, EntryCode.of2(top, linked)), U32.to_nat(lim))),
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(La.Body.ws(Te.body.of(regs, top)), n, Nil{}), m, 5)) ->
  BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode.of2(top, linked), turns, grows, ins),
    first.of2(top, linked), ins, Nil{}, most):
  -t5 = first.of2(top, linked)
  +t3 = Te.pages.of2(top)
  -t2 = Md.Start(EntryCode.of2(top, linked), turns, grows, ins)
  -t1 = BootGranted.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks, t2, t5, ins, Nil{}, most)
  {\{Tuple: +m_r => \{Tuple: s3_e => \{Tuple: s2_e => \{Tuple: hcalm_r => \{Tuple: r5_r => \{Tuple: hsz0_r => \{Tuple: hsz1_r => \{Tuple: hsz2_r => \{Tuple: hlinked => hat6_0 => (+two = U32.mul(2, U32.from_nat(top)); +c0 = Md.Start(EntryCode(two, linked), turns, grows, ins); +fp_u = t3; +hat6 : Aw.At(Md.Step(c0, most), m_r, 6, 64, from_nat.of2(top), 0, two, 4294967295, grows, ins, Nil{}) = (%alt.start.eq(top, htop) : Aw.At(Md.Step(c0, most), m_r, 6, 64, _, 0, two, 4294967295, grows, ins, Nil{}); hat6_0); {\{Tuple: +kc_b => hbl_b => (+two2 = U32.mul(2, U32.from_nat(top)); +t4 = EntryCode(two2, linked); +c02 = Md.Start(t4, turns, grows, ins); boot.granted.weaken(42n, 48n, regs, n, top, two2, at_turn, max, oks, c02, Sv.Spirv.first(t4), ins, Nil{}, most, {==}, boot.granted.chain(1n, 41n, regs, n, top, two2, at_turn, max, oks, c02, 1n, Sv.Spirv.first(t4), m_r, ins, Nil{}, most, {==}, s3_e, s2_e, boot.ok.branch(U32.is_lt(1, t3), regs, Md.Step(c02, most), n, m_r, 6, kc_b, top, two2, at_turn, max, oks, grows, ins, Nil{}, most, hpl, hlen, hok, htop, hgrants, hmost_fp, hmost_33, hmost_1, hmost_lt, hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, {==}, (%boot.out.of.eq(regs, t3) : Bl.Block(Out.xs(_), n, m_r, 6, kc_b); hbl_b), hat6)))); \{}} : @hbl_pair2: Sigma<&2, &2, U32, kc_b2 => Bl.Block(Out.xs(Lk.Boot.out.of(regs, t3)), n, m_r, 6, kc_b2)> -> t1}(boot.out.block.of(Lk.Boot.out.of(regs, fp_u), n, m_r, (%Equal.sym(Cd.Out, Lk.Boot.out.of(regs, fp_u), Bool.pick(Cd.Out, U32.is_lt(1, fp_u), Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs)), boot.out.of.eq(regs, fp_u)) : {Cd.Out.count(_) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(_))) : U32}; boot.out.count.if(U32.is_lt(1, fp_u), regs, fp_u, hlen)), hboot_code(m_r)(hlinked)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @he2: Sigma<&2, &2, Mm.Buffers, m_r2 => K.P2(Bl.Same3(t5, m_r2), K.P2(SameBuf2(t5, m_r2), K.P2(Aw.Calm(m_r2, U32.mul(2, U32.from_nat(top))), K.P2(Ov.Reads(m_r2, 0, 5, 0), K.P2({W.Size(m_r2, 0) == Some{16384} : Maybe<&2, U32>}, K.P2({W.Size(m_r2, 1) == Some{0} : Maybe<&2, U32>}, K.P2({W.Size(m_r2, 2) == Some{0} : Maybe<&2, U32>}, K.P2(De.Code(linked, m_r2, 5), Aw.At(Md.Step(t2, most), m_r2, 6, 64, U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{})))))))))> -> t1}(start.entry(U32.mul(2, U32.from_nat(top)), linked, turns, grows, ins, most, lim, hl, hlim))

# LAW: From Md.Start on EntryCode(2*top, linked) where boot body for regs sits at pc = 5,
# for any driver with most < 65536, within 48 steps the machine either OOMs or reaches Fn.turn() with Sp.Inv.
def start.boot.run(+regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  +hpl: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hlen: {List.length(&2, Nt.Wd, regs) == 8n : Nat},
  hok: AllOk(regs, n),
  +htop: K.Yes(N.fits(24n, top)),
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +lim: U32, +hl: {u32.hi30(lim) == Word.zero(2n) : Word(2n)},
  +hlim: K.Yes(Nat.is_le(List.length(&2, U32, EntryCode.of2(top, linked)), U32.to_nat(lim))),
  hboot_code: @+m: Mm.Buffers -> De.Code(linked, m, 5) -> De.Code(De.Link.words(La.Body.ws(Te.body.of(regs, top)), n, Nil{}), m, 5)) ->
  BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(EntryCode.of2(top, linked), turns, grows, ins),
    first.of2(top, linked), ins, Nil{}, most):
  -t5 = first.of2(top, linked)
  +t3 = Te.pages.of2(top)
  -t2 = Md.Start(EntryCode.of2(top, linked), turns, grows, ins)
  -t1 = BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks, t2, t5, ins, Nil{}, most)
  {\{Tuple: +m_r => \{Tuple: s3_e => \{Tuple: s2_e => \{Tuple: hcalm_r => \{Tuple: r5_r => \{Tuple: hsz0_r => \{Tuple: hsz1_r => \{Tuple: hsz2_r => \{Tuple: hlinked => hat6_0 => (+two = U32.mul(2, U32.from_nat(top)); +c0 = Md.Start(EntryCode(two, linked), turns, grows, ins); +fp_u = t3; +hat6 : Aw.At(Md.Step(c0, most), m_r, 6, 64, from_nat.of2(top), 0, two, 4294967295, grows, ins, Nil{}) = (%alt.start.eq(top, htop) : Aw.At(Md.Step(c0, most), m_r, 6, 64, _, 0, two, 4294967295, grows, ins, Nil{}); hat6_0); {\{Tuple: +kc_b => hbl_b => (+two2 = U32.mul(2, U32.from_nat(top)); +t4 = EntryCode(two2, linked); +c02 = Md.Start(t4, turns, grows, ins); boot.either.weaken(23n, 48n, 42n, 48n, regs, n, top, two2, at_turn, max, oks, c02, Sv.Spirv.first(t4), ins, Nil{}, most, {==}, {==}, boot.either.chain(1n, 22n, 41n, regs, n, top, two2, at_turn, max, oks, c02, 1n, Sv.Spirv.first(t4), m_r, ins, Nil{}, most, {==}, s3_e, s2_e, boot.run.branch(U32.is_lt(1, t3), regs, Md.Step(c02, most), n, m_r, 6, kc_b, top, two2, at_turn, max, oks, grows, ins, Nil{}, most, hpl, hlen, hok, htop, hmost_lt, hsz0_r, hsz1_r, hsz2_r, hcalm_r, r5_r, {==}, (%boot.out.of.eq(regs, t3) : Bl.Block(Out.xs(_), n, m_r, 6, kc_b); hbl_b), hat6)))); \{}} : @hbl_pair2: Sigma<&2, &2, U32, kc_b2 => Bl.Block(Out.xs(Lk.Boot.out.of(regs, t3)), n, m_r, 6, kc_b2)> -> t1}(boot.out.block.of(Lk.Boot.out.of(regs, fp_u), n, m_r, (%Equal.sym(Cd.Out, Lk.Boot.out.of(regs, fp_u), Bool.pick(Cd.Out, U32.is_lt(1, fp_u), Lk.Pages.ask(0, U32.sub(fp_u, 1), fp_u, Boot.o2.of(regs)), Boot.o2.of(regs)), boot.out.of.eq(regs, fp_u)) : {Cd.Out.count(_) == U32.from_nat(List.length(&2, Cd.Instr, Out.xs(_))) : U32}; boot.out.count.if(U32.is_lt(1, fp_u), regs, fp_u, hlen)), hboot_code(m_r)(hlinked)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @he2: Sigma<&2, &2, Mm.Buffers, m_r2 => K.P2(Bl.Same3(t5, m_r2), K.P2(SameBuf2(t5, m_r2), K.P2(Aw.Calm(m_r2, U32.mul(2, U32.from_nat(top))), K.P2(Ov.Reads(m_r2, 0, 5, 0), K.P2({W.Size(m_r2, 0) == Some{16384} : Maybe<&2, U32>}, K.P2({W.Size(m_r2, 1) == Some{0} : Maybe<&2, U32>}, K.P2({W.Size(m_r2, 2) == Some{0} : Maybe<&2, U32>}, K.P2(De.Code(linked, m_r2, 5), Aw.At(Md.Step(t2, most), m_r2, 6, 64, U32.add(64, O.Right(U32.mul(2, U32.from_nat(top)), 1n)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, grows, ins, Nil{})))))))))> -> t1}(start.entry(U32.mul(2, U32.from_nat(top)), linked, turns, grows, ins, most, lim, hl, hlim))
