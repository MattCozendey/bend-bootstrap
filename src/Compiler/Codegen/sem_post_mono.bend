# compiler: posts are monotone in the cap of Bound.fin (postmono)
# ===============================================================
#
# A child that runs under SS.BdShrink(bd, k) gives its post under bd. Only
# MemOk and the Steps0B parts mention bd; sem_mem_room weakens each one.
# pm.bd_room gives SE.BdRoom from SS.ERoom.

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

# Bool conjunction with MemOk last
def pm.last(+a: Bool, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L2: List<&2, U32>, +bd: SS.Bound, +k: Nat,
  +h: {a && SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, k)) == True{} : Bool}) ->
  {a && SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}:
  K.bool.and_i(a, SS.MemOk(x, st, st2, L2, bd),
    K.bool.and_l(a, SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, k)), h),
    MR.mr.mem.wk(x, st, st2, L2, bd, k, K.bool.and_r(a, SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, k)), h)))

def pm.or_s0(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +bd: SS.Bound, +k: Nat, -B: Type,
  h: Or(SS.Steps0B(ds, t, u, SS.BdShrink(bd, k)), B)) -> Or(SS.Steps0B(ds, t, u, bd), B):
  match h:
    case Inl{s}:
      Inl{MR.mr.s0.wk(ds, t, u, bd, k, s)}
    case Inr{b}:
      Inr{b}

def pm.or2_s0(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +bd: SS.Bound, +k: Nat, -B: Type, -D: Type,
  h: Or(Or(SS.Steps0B(ds, t, u, SS.BdShrink(bd, k)), B), D)) -> Or(Or(SS.Steps0B(ds, t, u, bd), B), D):
  match h:
    case Inl{o1}:
      Inl{pm.or_s0(ds, t, u, bd, k, B, o1)}
    case Inr{o2}:
      Inr{o2}

# NonTailPost
# -----------

def pm.ntp.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    target, SS.BdShrink(bd, k), st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    target, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+v, h2) = h1
      (hb, hs) = h2
      (L2, (v, (pm.last(
        SS.CgH(x, meta, nregs, st2, L2,
          Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
            List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
          sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), x, st, st2, L2, bd, k, hb),
        MR.mr.s0.wk(Hp.Cx.ds(x), target, v, bd, k, hs))))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, pm.last(
                can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                  SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
                x, st, st2, L2, bd, k, hb))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, hs) = h1
                  (L2, (pm.last(
                    can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                      SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                    x, st, st2, L2, bd, k, hb), hs))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      (L2, pm.last(
                        can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        x, st, st2, L2, bd, k, hb))
                    case 1n+_:
                      h

def pm.ntp(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    target, SS.BdShrink(bd, k), st2)
) -> SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs,
    target, bd, st2):
  (hf, ho) = h
  (hf, pm.ntp.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
    st, os, p_args, rs_caller, sp, fs, target, bd, k, st2, ho))

# TailPost
# --------

def pm.tp.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs,
    target, SS.BdShrink(bd, k), st2)
) -> SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs,
    target, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+p_args2, h2) = h1
      (hb, ho) = h2
      (L2, (p_args2, (pm.last(
        uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), p_args2) &&
          SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args2) &&
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, p_args2), rs_caller), sp, fs, []),
        x, st, st2, L2, bd, k, hb),
        pm.or_s0(Hp.Cx.ds(x), target, SS.CallTerm(self_k, p_args2), bd, k,
          SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args2)), ho))))
    case 1n+c1:
      match c1:
        case 0n:
          (+L2, h1) = h
          (+v, h2) = h1
          (hb, hs) = h2
          (L2, (v, (pm.last(
            U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
              SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
              El.Eval.vals(Hp.Cx.ds(x), v, False{}),
            x, st, st2, L2, bd, k, hb),
            MR.mr.s0.wk(Hp.Cx.ds(x), target, v, bd, k, hs))))
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, h1) = h
              (+u, h2) = h1
              (hb, ho) = h2
              ho2 = pm.or2_s0(Hp.Cx.ds(x), target, u, bd, k,
                SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), u),
                {loop_in && C.Term.is_eq(u, SS.CallTerm(self_k, p_args)) == True{} : Bool}, ho)
              (L2, (u, (pm.last(
                U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                  SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
                x, st, st2, L2, bd, k, hb), ho2)))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, hs) = h1
                  (L2, (pm.last(
                    U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                      SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                    x, st, st2, L2, bd, k, hb), hs))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      (L2, pm.last(
                        Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        x, st, st2, L2, bd, k, hb))
                    case 1n+_:
                      h

def pm.tp(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs,
    target, SS.BdShrink(bd, k), st2)
) -> SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs,
    target, bd, st2):
  (hf, ho) = h
  (hf, pm.tp.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
    st, p_args, rs_caller, sp, fs, target, bd, k, st2, ho))

# ExprPost
# --------

def pm.ep(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +can_fail: Bool, +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  h: SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, can_fail, uses_loop, loop_in, st, os, p_args,
    rs_caller, sp, fs, target, SS.BdShrink(bd, k), st2)
) -> SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, can_fail, uses_loop, loop_in, st, os, p_args,
    rs_caller, sp, fs, target, bd, st2):
  match tail:
    case False{}:
      pm.ntp(x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, k, st2, h)
    case True{}:
      pm.tp(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, k, st2, h)

# ArgsPost
# --------

def pm.astep.live(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, +q1: Bk.Quan, +t: Bk.Term, +q2: Bk.Quan, +v: Bk.Term,
  -r1: List<&2, Cg.Cg.Arg>, -r2: List<&2, El.Arg>, +bd: SS.Bound, +k: Nat,
  f: SS.ArgsSteps(ds, env_ts, r1, r2, SS.BdShrink(bd, k)) -> SS.ArgsSteps(ds, env_ts, r1, r2, bd),
  h: {C.Quan.is_eq(q1, q2) && El.Quan.live(q1) && El.Eval.vals(ds, v, False{}) == True{} : Bool} &
    SS.Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, SS.BdShrink(bd, k)) &
    SS.ArgsSteps(ds, env_ts, r1, r2, SS.BdShrink(bd, k))) ->
  {C.Quan.is_eq(q1, q2) && El.Quan.live(q1) && El.Eval.vals(ds, v, False{}) == True{} : Bool} &
    SS.Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, bd) &
    SS.ArgsSteps(ds, env_ts, r1, r2, bd):
  (hb, hp) = h
  (hs, hr) = hp
  (hb, (MR.mr.s0.wk(ds, El.Term.subst(t, env_ts, 0n), v, bd, k, hs), f(hr)))

def pm.asteps(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>,
  +bd: SS.Bound, +k: Nat, h: SS.ArgsSteps(ds, env_ts, args, vargs, SS.BdShrink(bd, k))) ->
  SS.ArgsSteps(ds, env_ts, args, vargs, bd):
  match args vargs:
    case Nil{} Nil{}:
      h
    case Nil{} Con{_, _}:
      h
    case Con{_, _} Nil{}:
      h
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      (he, hr) = h
      (he, pm.asteps(ds, env_ts, r1, r2, bd, k, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q0{}, t, Bk.Quan.Q1{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q0{}, t, Bk.Quan.Q2{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q1{}, t, Bk.Quan.Q0{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q1{}, t, Bk.Quan.Q1{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q1{}, t, Bk.Quan.Q2{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q2{}, t, Bk.Quan.Q0{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q2{}, t, Bk.Quan.Q1{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      pm.astep.live(ds, env_ts, Bk.Quan.Q2{}, t, Bk.Quan.Q2{}, v, r1, r2, bd, k, hr => pm.asteps(ds, env_ts, r1, r2, bd, k, hr), h)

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
      (hb, hs) = h2
      (L2, (vargs, (pm.last(
        Nat.is_eq(List.length(&2, Nat, rs_out), List.length(&2, El.Arg, vargs)) &&
          SS.CgH(x, meta, nregs, st2, L2,
            List.append(&2, Hp.Rt, SS.ArgsRts(st2, rs_out, vargs), SX.sx.Roots(st, os, p_args, rs_caller)),
            sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, SS.Scratch(ar)),
        x, st, st2, L2, bd, k, hb),
        pm.asteps(Hp.Cx.ds(x), env_ts, args, vargs, bd, k, hs))))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, pm.last(
                can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                  SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
                x, st, st2, L2, bd, k, hb))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, hs) = h1
                  (L2, (pm.last(
                    can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                      SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                    x, st, st2, L2, bd, k, hb), pm.astuck(Hp.Cx.ds(x), env_ts, args, bd, k, hs)))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      (L2, pm.last(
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

def pm.size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}: N.le_zero(0n)
    case Bk.Term.Ref{_}: N.le_zero(0n)
    case Bk.Term.Ann{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Min{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.App{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Enu{_}: N.le_zero(0n)
    case Bk.Term.Lab{_}: N.le_zero(0n)
    case Bk.Term.Mat{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}: N.le_zero(0n)
    case Bk.Term.Eql{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
    case Bk.Term.Rfl{}: N.le_zero(0n)
    case Bk.Term.Rwt{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))

def pm.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+ap:
      +ap0 = ap
      Equal.trans(Nat, 1n+Nat.add(ap0, b), 1n+Nat.add(b, ap0), Nat.add(b, 1n+ap0),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap0, b), Nat.add(b, ap0), pm.add_comm(ap0, b)),
        Equal.sym(Nat, Nat.add(b, 1n+ap0), 1n+Nat.add(b, ap0), N.add_succ_r(b, ap0)))

# n new cells fit when n is at most 4 cells per node of the source term e
def pm.bd_room.le(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound,
  hn: N.Le(n, Nat.mul(4n, Pg.Term.size(e))), her: SS.ERoom(L, e, bd)) -> SE.BdRoom(x, n, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l = List.length(&2, U32, L)
      +m = Nat.mul(4n, Pg.Term.size(e))
      +h1 = N.add_mono(n, m, l, l, hn, N.le_refl(l))
      +h2 = N.le_rw_r(Nat.add(n, l), Nat.add(m, l), Nat.add(l, m), pm.add_comm(m, l), h1)
      MeI.me.fromT(Nat.is_le(Nat.add(n, l), cap), N.le_trans(Nat.add(n, l), Nat.add(l, m), cap, h2, N.toLe(Nat.add(l, m), cap, her)))

# the restated sx.bd_room: n <= 4 new cells, with SS.ERoom for the source term e
def pm.bd_room(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound,
  hn: {Nat.is_le(n, 4n) == True{} : Bool}, her: SS.ERoom(L, e, bd)) -> SE.BdRoom(x, n, L, bd):
  pm.bd_room.le(x, n, L, e, bd,
    N.le_trans(n, 4n, Nat.mul(4n, Pg.Term.size(e)), N.toLe(n, 4n, hn),
      N.le_rw_l(Nat.mul(4n, 1n), 4n, Nat.mul(4n, Pg.Term.size(e)), {==}, N.mul_mono_r(4n, 1n, Pg.Term.size(e), pm.size_pos(e)))),
    her)

# ERoom for the children of a node
# --------------------------------

def pm.le_sub(+a: Nat, k: Nat, c: Nat, h: N.Le(Nat.add(k, a), c)) -> N.Le(a, Nat.sub(c, k)):
  match k c:
    case 0n 0n:
      h
    case 0n 1n+cp:
      h
    case 1n+kp 0n:
      Empty.absurd(N.Le(a, 0n), h)
    case 1n+kp 1n+cp:
      pm.le_sub(a, kp, cp, h)

def pm.sub_add(+a: Nat, k: Nat, c: Nat, h: N.Le(a, Nat.sub(c, k)), hk: N.Le(k, c)) -> N.Le(Nat.add(k, a), c):
  match k c:
    case 0n 0n:
      h
    case 0n 1n+cp:
      h
    case 1n+kp 0n:
      Empty.absurd(N.Le(1n+Nat.add(kp, a), 0n), hk)
    case 1n+kp 1n+cp:
      pm.sub_add(a, kp, cp, h, hk)

def pm.rearr(+k: Nat, +l: Nat, +m: Nat) -> {Nat.add(k, Nat.add(l, m)) == Nat.add(l, Nat.add(k, m)) : Nat}:
  Equal.trans(Nat, Nat.add(k, Nat.add(l, m)), Nat.add(Nat.add(k, l), m), Nat.add(l, Nat.add(k, m)),
    Equal.sym(Nat, Nat.add(Nat.add(k, l), m), Nat.add(k, Nat.add(l, m)), MR.mr.add_assoc(k, l, m)),
    Equal.trans(Nat, Nat.add(Nat.add(k, l), m), Nat.add(Nat.add(l, k), m), Nat.add(l, Nat.add(k, m)),
      Equal.cong(Nat, Nat, z => Nat.add(z, m), Nat.add(k, l), Nat.add(l, k), pm.add_comm(k, l)),
      MR.mr.add_assoc(l, k, m)))

# a child c of e, with k cells kept for the rest of e, gets ERoom under BdShrink(bd, k)
def pm.eroom.child(+L: List<&2, U32>, +e: Bk.Term, +c: Bk.Term, bd: SS.Bound, +k: Nat, her: SS.ERoom(L, e, bd),
  hk: N.Le(Nat.add(k, Nat.mul(4n, Pg.Term.size(c))), Nat.mul(4n, Pg.Term.size(e)))) -> SS.ERoom(L, c, SS.BdShrink(bd, k)):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l = List.length(&2, U32, L)
      +mc = Nat.mul(4n, Pg.Term.size(c))
      +me = Nat.mul(4n, Pg.Term.size(e))
      +h1 = N.le_trans(Nat.add(l, Nat.add(k, mc)), Nat.add(l, me), cap,
        N.add_mono(l, l, Nat.add(k, mc), me, N.le_refl(l), hk), N.toLe(Nat.add(l, me), cap, her))
      +h2 = N.le_rw_l(Nat.add(l, Nat.add(k, mc)), Nat.add(k, Nat.add(l, mc)), cap,
        Equal.sym(Nat, Nat.add(k, Nat.add(l, mc)), Nat.add(l, Nat.add(k, mc)), pm.rearr(k, l, mc)), h1)
      MeI.me.fromT(Nat.is_le(Nat.add(l, mc), Nat.sub(cap, k)), pm.le_sub(Nat.add(l, mc), k, cap, h2))

# ERoom under BdShrink(bd, k) gives ERoom under bd
def pm.eroom.wk(+L: List<&2, U32>, +c: Bk.Term, bd: SS.Bound, +k: Nat, h: SS.ERoom(L, c, SS.BdShrink(bd, k))) ->
  SS.ERoom(L, c, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +a = Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(c)))
      MeI.me.fromT(Nat.is_le(a, cap), N.le_trans(a, Nat.sub(cap, k), cap, N.toLe(a, Nat.sub(cap, k), h), MR.mr.sub_le(cap, k)))

# after a child that ran under BdShrink(bd, k1) (k1 cells kept for the rest of e),
# the next child c, with k2 cells kept after it, gets ERoom under BdShrink(bd, k2)
def pm.eroom.next(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L0: List<&2, U32>, +L1: List<&2, U32>,
  +e: Bk.Term, +c: Bk.Term, bd: SS.Bound, +k1: Nat, +k2: Nat,
  her: SS.ERoom(L0, e, bd), hk1: N.Le(k1, Nat.mul(4n, Pg.Term.size(e))),
  +hm: {SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, k1)) == True{} : Bool},
  hk: N.Le(Nat.add(k2, Nat.mul(4n, Pg.Term.size(c))), k1)) -> SS.ERoom(L1, c, SS.BdShrink(bd, k2)):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l0 = List.length(&2, U32, L0)
      +l1 = List.length(&2, U32, L1)
      +mc = Nat.mul(4n, Pg.Term.size(c))
      +me = Nat.mul(4n, Pg.Term.size(e))
      +fi = Hp.Cx.fi(x)
      +c1 = Nat.sub(cap, k1)
      +hl1 = K.bool.and_l(Nat.is_le(l1, c1), R.Hw(st, st1, fi, c1),
        K.bool.and_l(Nat.is_le(l1, c1) && R.Hw(st, st1, fi, c1), Nat.is_le(R.Stat(st1), R.Stat(st)), hm))
      +hkc = N.le_trans(k1, me, cap, hk1,
        N.le_trans(me, Nat.add(l0, me), cap, N.le_add_l(l0, me), N.toLe(Nat.add(l0, me), cap, her)))
      +h0 = pm.sub_add(l1, k1, cap, N.toLe(l1, c1, hl1), hkc)
      +h1 = N.le_trans(Nat.add(l1, Nat.add(k2, mc)), Nat.add(l1, k1), cap,
        N.add_mono(l1, l1, Nat.add(k2, mc), k1, N.le_refl(l1), hk),
        N.le_rw_l(Nat.add(k1, l1), Nat.add(l1, k1), cap, pm.add_comm(k1, l1), h0))
      +h2 = N.le_rw_l(Nat.add(l1, Nat.add(k2, mc)), Nat.add(k2, Nat.add(l1, mc)), cap,
        Equal.sym(Nat, Nat.add(k2, Nat.add(l1, mc)), Nat.add(l1, Nat.add(k2, mc)), pm.rearr(k2, l1, mc)), h1)
      MeI.me.fromT(Nat.is_le(Nat.add(l1, mc), Nat.sub(cap, k2)), pm.le_sub(Nat.add(l1, mc), k2, cap, h2))
