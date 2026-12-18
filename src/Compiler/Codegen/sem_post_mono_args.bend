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
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ../Machine/memory/impl.bend as MeI
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_mem_room.bend as MR
import ./sem_post_mono.bend as PM

# post monotonicity of the args posts (they live in sem_expr_main): split from sem_post_mono, so that
# sem_post_mono does not import sem_expr_main.

def pm.astuck.live(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, +t: Bk.Term, -rest: List<&2, Cg.Cg.Arg>,
  +bd: SS.Bound, +k: Nat,
  f: SX.sx.ArgsStuck(ds, env_ts, rest, SS.BdShrink(bd, k)) -> SX.sx.ArgsStuck(ds, env_ts, rest, bd),
  h: Or(SS.Eval.stuck(ds, El.Term.subst(t, env_ts, 0n)),
    &v:Bk.Term -> {El.Eval.vals(ds, v, False{}) == True{} : Bool} &
      SS.Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, SS.BdShrink(bd, k)) & SX.sx.ArgsStuck(ds, env_ts, rest, SS.BdShrink(bd, k)))) ->
  Or(SS.Eval.stuck(ds, El.Term.subst(t, env_ts, 0n)),
    &v:Bk.Term -> {El.Eval.vals(ds, v, False{}) == True{} : Bool} &
      SS.Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, bd) & SX.sx.ArgsStuck(ds, env_ts, rest, bd)):
  match h:
    case Inl{s}:
      Inl{s}
    case Inr{p}:
      (+v, p1) = p
      (hb, p2) = p1
      (hs, hr) = p2
      Inr{(v, (hb, (MR.mr.s0.wk(ds, El.Term.subst(t, env_ts, 0n), v, bd, k, hs), f(hr))))}

def pm.astuck(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +k: Nat,
  h: SX.sx.ArgsStuck(ds, env_ts, args, SS.BdShrink(bd, k))) -> SX.sx.ArgsStuck(ds, env_ts, args, bd):
  match args:
    case Nil{}:
      h
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, _}, +rest}:
      pm.astuck(ds, env_ts, rest, bd, k, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}:
      pm.astuck.live(ds, env_ts, t, rest, bd, k, hr => pm.astuck(ds, env_ts, rest, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}:
      pm.astuck.live(ds, env_ts, t, rest, bd, k, hr => pm.astuck(ds, env_ts, rest, bd, k, hr), h)

def pm.ap.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>,
  +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, SS.BdShrink(bd, k), st2)
) -> SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+vargs, h2) = h1
      (hb, hsk) = h2
      (hs, hk) = hsk
      (L2, (vargs, (PM.pm.last(
        Nat.is_eq(List.length(&2, Nat, rs_out), List.length(&2, El.Arg, vargs)) &&
          SS.CgH(x, meta, nregs, st2, L2,
            List.append(&2, Hp.Rt, SS.ArgsRts(st2, rs_out, vargs), SX.sx.Roots(st, os, p_args, rs_caller)),
            sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, SS.Scratch(ar)),
        x, st, st2, L2, bd, k, hb),
        (PM.pm.asteps(Hp.Cx.ds(x), env_ts, args, vargs, bd, k, hs), hk))))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, PM.pm.last(
                can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                  SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
                x, st, st2, L2, bd, k, hb))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, hs) = h1
                  (L2, (PM.pm.last(
                    can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                      SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                    x, st, st2, L2, bd, k, hb), pm.astuck(Hp.Cx.ds(x), env_ts, args, bd, k, hs)))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      (L2, PM.pm.last(
                        can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        x, st, st2, L2, bd, k, hb))
                    case 1n+_:
                      h

def pm.ap(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>,
  +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, SS.BdShrink(bd, k), st2)
) -> SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, bd, st2):
  (hf, ho) = h
  (hf, pm.ap.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in,
    st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, k, st2, ho))

# Room for n new cells
# --------------------

