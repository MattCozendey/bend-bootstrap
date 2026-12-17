# compiler: M.read_bool in the SS.Exec form of the codegen proofs
# =================================================================
# From the machine's proof PP.ppb.read_bool_tot (Lg.Tot.with, in_func False):
# read_bool has no byte, size, emit, halt, while or call, so it runs the same
# with in_func True.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/routines/out.bend as RO
import ../Machine/moves/ret.bend as Ret
import ../Machine/moves/call.bend as MvC
import ../Machine/moves/prim_paths.bend as PP
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ./sem_prims.bend as SP

def rb.file() -> Unit:
  Unit{}

# read_bool runs the same inside a helper function
def rb.flip(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +dst: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, True{}, Mc.M.read_bool(r, dst), st) == Cr.Cir.exec.go(f, funcs, False{}, Mc.M.read_bool(r, dst), st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def rb.tot(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +dst: Nat, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, Mc.M.read_bool(r, dst), st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.read_bool(r, dst), st, b, Q, Lg.No):
  (+f, ok) = t
  (f, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, True{}, Mc.M.read_bool(r, dst), st), Cr.Cir.exec.go(f, funcs, False{}, Mc.M.read_bool(r, dst), st), rb.flip(f, funcs, r, dst, st)) : Lg.Ok(_, Lg.Lim(st), b, Q, Lg.No); ok))

# a register list set at i to the value it holds is unchanged
def rb.lset_same(xs: List<&2, U32>, i: Nat, +v: U32,
  +h: {List.get(&2, U32, xs, i) == Some{v} : Maybe<&2, U32>}) -> {List.set(&2, U32, xs, i, v) == xs : List<&2, U32>}:
  match xs i:
    case Nil{} _:
      Empty.absurd({List.set(&2, U32, Nil{}, i, v) == Nil{} : List<&2, U32>}, Ret.rt.u.none_some(U32, v, h))
    case Con{+y, +ys} 0n:
      +ey = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, y), Some{y}, Some{v}, h)
      Equal.cong(U32, List<&2, U32>, z => Con{z, ys}, v, y, Equal.sym(U32, y, v, ey))
    case Con{+y, +ys} 1n+j:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, List.set(&2, U32, ys, j, v), ys, rb.lset_same(ys, j, v, h))

def rb.set_same(st: Cr.Cir.State, +i: Nat, +v: U32,
  +h: {Lg.Reg(st, i) == Some{v} : Maybe<&2, U32>}) -> {Lg.St.set(st, i, v) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, regs, i, v), regs, rb.lset_same(regs, i, v, h))

# the state the read leaves is st with dst set to v
def rb.end(+st: Cr.Cir.State, +s2: Cr.Cir.State, +dst: Nat, +v: U32,
  +hp: {Lg.St.set(s2, dst, 0) == Lg.St.set(st, dst, 0) : Cr.Cir.State},
  +hv: {Lg.Reg(s2, dst) == Some{v} : Maybe<&2, U32>}) -> {s2 == Lg.St.set(st, dst, v) : Cr.Cir.State}:
  +e1 = Equal.sym(Cr.Cir.State, Lg.St.set(s2, dst, v), s2, rb.set_same(s2, dst, v, hv))
  +e2 = Equal.sym(Cr.Cir.State, Lg.St.set(Lg.St.set(s2, dst, 0), dst, v), Lg.St.set(s2, dst, v), PP.ppb.set_set(s2, dst, 0, v))
  +e3 = Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, dst, v), Lg.St.set(s2, dst, 0), Lg.St.set(st, dst, 0), hp)
  +e4 = PP.ppb.set_set(st, dst, 0, v)
  Equal.trans(Cr.Cir.State, s2, Lg.St.set(s2, dst, v), Lg.St.set(st, dst, v), e1,
    Equal.trans(Cr.Cir.State, Lg.St.set(s2, dst, v), Lg.St.set(Lg.St.set(s2, dst, 0), dst, v), Lg.St.set(st, dst, v), e2,
      Equal.trans(Cr.Cir.State, Lg.St.set(Lg.St.set(s2, dst, 0), dst, v), Lg.St.set(Lg.St.set(st, dst, 0), dst, v), Lg.St.set(st, dst, v), e3, e4)))

# the HSt view has the cells, next, first and image of st
def rb.ok_hst(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +ho: RO.Out.OkCell(x, Lg.St.cells(SP.HSt(crg, st)), Lg.St.next(SP.HSt(crg, st)), Lg.St.first(SP.HSt(crg, st)),
    Lg.St.image(SP.HSt(crg, st)), U32.to_nat(Lg.St.next(SP.HSt(crg, st))), c, t)) ->
  RO.Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), U32.to_nat(Lg.St.next(st)), c, t):
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      ho

def rb.img_hst(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State,
  +hi: {Hp.ImgOK(x, Lg.St.cells(SP.HSt(crg, st))) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      hi

# LEMMA: M.read_bool(r, dst) on the head root c (term t) of a CgH sets dst to v;
# v < 2 means that t is the Bool v.
def rb.read_bool(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, -Q: Cr.Cir.State -> Type,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  hbd: SE.BdLe(x, 0n, bd),
  k: @+v: U32 -> PP.ppb.B(t, v) -> Q(Lg.St.set(st, dst, v))) ->
  SS.Exec(x, bd, funcs, Mc.M.read_bool(r, dst), st, Q):
  +crg = VM.CallerRegs(sp)
  +s1 = SP.HSt(crg, st)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  +ho = rb.ok_hst(x, crg, st, c, t, Ret.rt.tp.out_ok(x, s1, L, rs, fs, [], c, t, hH))
  +hi = rb.img_hst(x, crg, st, MvC.cl.fix_img(x, s1, Ret.rt.h.fix(x, s1, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, [], hH)))
  P : Cr.Cir.State -> Type = s => {Lg.St.set(s, dst, 0) == Lg.St.set(st, dst, 0) : Cr.Cir.State}
  tw = PP.ppb.read_bool_tot(funcs, x, st, r, dst, c, t, U32.to_nat(Lg.St.next(st)), 0n, Q, Lg.No, P,
    hr, hne, hlt, hi, ho, {==},
    +s => +v => hp => Equal.trans(Cr.Cir.State, Lg.St.set(Lg.St.set(s, dst, v), dst, 0), Lg.St.set(s, dst, 0), Lg.St.set(st, dst, 0),
      PP.ppb.set_set(s, dst, v, 0), hp),
    +v => +s2 => hp => +hv => +_ => +_ => hb =>
      (%Equal.sym(Cr.Cir.State, s2, Lg.St.set(st, dst, v), rb.end(st, s2, dst, v, hp, hv)) : Q(_); k(v, hb)))
  SE.se.exec.of_tot(x, bd, funcs, Mc.M.read_bool(r, dst), st, 0n, Q, hbd, rb.tot(funcs, r, dst, st, 0n, Q, tw))
