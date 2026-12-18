# The simulation theorem of Cg.expr: the dispatch over the cases, whose proofs live in
# sem_expr_main (SX), sem_expr_main2 (S2) and sem_expr_main3 (S3).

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
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_expr_mr.bend as MR
import ./sem_expr_main.bend as SX
import ./sem_expr_ops3.bend as OPS3
import ./sem_expr_ops2.bend as OPS2
import ./sem_img_root.bend as SIR
import ./sem_expr_main2.bend as S2
import ./sem_expr_main3.bend as S3
import ./sem_expr_args.bend as SXA
import ./sem_expr_app.bend as SXP

def sxt.main(
  fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, task: Cg.Cg.ETask,
  hres: SX.sx.Res(fuel, x, meta, extra, m0, ctx)
) -> SX.sx.ResOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, task, Cg.Cg.expr(fuel, ctx, env, owned, nr, task)):
  match fuel task:
    case 0n Cg.Cg.ETask.expr{_, _, _}:
      Unit{}
    case 0n Cg.Cg.ETask.args{_}:
      Unit{}
    case 1n++f Cg.Cg.ETask.args{Nil{}}:
      S2.sx2.case.args_nil(x, meta, extra, nregs, m0, ctx, env, owned, nr)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      SXA.sxa.case.args_q0(x, meta, extra, nregs, m0, ctx, env, owned, nr, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      SXA.sxa.case.args_live(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Quan.Q1{}, {==}, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      SXA.sxa.case.args_live(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Quan.Q2{}, {==}, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Var{+i}, +dst}:
      (kit, _) = hres
      SX.sx.case.var(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, i, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      (kit, _) = hres
      S2.sx2.case.lab(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, lk, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      (kit, _) = hres
      S2.sx2.case.ref(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, rk, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      (kit, _) = hres
      S2.sx2.case.rfl(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ann{+a, T}, +dst}:
      (_, p1) = hres
      (r1, _) = p1
      SX.sx.case.ann(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, T, dst, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, a, dst})),
        sxt.main(f, x, meta, extra, nregs, m0, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, a, dst}, r1))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      SX.sx.case.let(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, v, body, dst, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      S3.sx3.case.tup(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.App{+aq, +af, +ax}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      SXP.sxp.case.app(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, f,
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sxt.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Typ{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Min{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.All{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Lam{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Sig{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Prj{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Enu{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Mat{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Efq{}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Eql{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Rwt{_, _, _}, _}:
      Unit{}
