# compiler: the codegen's dispatch contract gives the VM round's dispatch premise
# ==============================================================================
#
# SS.DispatchOk (FN.cg_dispatch's contract, Codegen/sem_spec.bend) gives
# Mv.Dispatch (Machine/moves/spec.bend), the premise of round.sim, in fin mode.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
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
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ../Machine/moves/prim_paths.bend as PP
import ../Machine/routines/copy_slow.bend as RCS
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_vm_dec.bend as VD
import ./sem_round.bend as SR
import ../need_big.bend as N
import ../Machine/prims/impl.bend as PrP

# =============================================================================
# 1. The call of FN.cg_dispatch from the VM (caller side, in_func False)
# =============================================================================

# the arguments of Disp.call, as values
def rdp.vals(+sd: Cr.Cir.State) -> List<&2, U32>:
  [Lg.St.reg(sd, Mc.R.t1()), Lg.St.reg(sd, Mc.R.cs()), Lg.St.reg(sd, Mc.R.csrc()), Lg.St.reg(sd, Mc.R.cnew()), Lg.St.reg(sd, Mc.R.cj())]

# the callee's registers
def rdp.cregs(+sd: Cr.Cir.State, +nregs: Nat) -> List<&2, U32>:
  List.append(&2, U32, rdp.vals(sd), List.replicate(U32, Nat.sub(nregs, 5n), 0))

# the callee's first state
def rdp.callee(+sd: Cr.Cir.State, +nregs: Nat) -> Cr.Cir.State:
  SP.HSt(rdp.cregs(sd, nregs), sd)

# the caller's state after the call: the callee's last state st2 with the
# caller's registers, wok and n set from st2's registers 5 and 6
def rdp.after(+sregs: List<&2, U32>, +st2: Cr.Cir.State) -> Cr.Cir.State:
  SP.HSt(List.set(&2, U32, List.set(&2, U32, sregs, Mc.R.n(), Lg.St.reg(st2, 6n)), Mc.R.wok(), Lg.St.reg(st2, 5n)), st2)

def rdp.many_cons(+st: Cr.Cir.State, +r: Nat, +es: List<&2, Cr.Cir.Expr>, +vs: List<&2, U32>,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +he: {Cr.Cir.eval.many(False{}, es, st) == Some{vs} : Maybe<&2, List<&2, U32>>}) ->
  {Cr.Cir.eval.many(False{}, Con{Mc.M.g(r), es}, st) == Some{Con{Lg.St.reg(st, r), vs}} : Maybe<&2, List<&2, U32>>}:
  +er = ST.st.reg_some(st, r, hr)
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{Lg.St.reg(st, r)}, er) :
    {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many(False{}, es, st)) == Some{Con{Lg.St.reg(st, r), vs}} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(False{}, es, st), Some{vs}, he) :
    {Cr.Cir.eval.many.cons(Some{Lg.St.reg(st, r)}, _) == Some{Con{Lg.St.reg(st, r), vs}} : Maybe<&2, List<&2, U32>>}
  {==}

def rdp.lt55(+st: Cr.Cir.State, +r: Nat, +hsd: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}:
  (%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hsd) : {Nat.is_lt(r, _) == True{} : Bool}; h)

def rdp.eval_args(+st: Cr.Cir.State, +hsd: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Cr.Cir.eval.many(False{}, [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())], st) ==
    Some{rdp.vals(st)} : Maybe<&2, List<&2, U32>>}:
  rdp.many_cons(st, Mc.R.t1(), [Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())],
    [Lg.St.reg(st, Mc.R.cs()), Lg.St.reg(st, Mc.R.csrc()), Lg.St.reg(st, Mc.R.cnew()), Lg.St.reg(st, Mc.R.cj())],
    rdp.lt55(st, Mc.R.t1(), hsd, {==}),
    rdp.many_cons(st, Mc.R.cs(), [Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())],
      [Lg.St.reg(st, Mc.R.csrc()), Lg.St.reg(st, Mc.R.cnew()), Lg.St.reg(st, Mc.R.cj())],
      rdp.lt55(st, Mc.R.cs(), hsd, {==}),
      rdp.many_cons(st, Mc.R.csrc(), [Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())],
        [Lg.St.reg(st, Mc.R.cnew()), Lg.St.reg(st, Mc.R.cj())],
        rdp.lt55(st, Mc.R.csrc(), hsd, {==}),
        rdp.many_cons(st, Mc.R.cnew(), [Mc.M.g(Mc.R.cj())], [Lg.St.reg(st, Mc.R.cj())],
          rdp.lt55(st, Mc.R.cnew(), hsd, {==}),
          rdp.many_cons(st, Mc.R.cj(), [], [], rdp.lt55(st, Mc.R.cj(), hsd, {==}), {==})))))

def rdp.ret_eq(+sregs: List<&2, U32>, st2: Cr.Cir.State,
  +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat},
  +hn2: {Nat.is_le(7n, Lg.St.nregs(st2)) == True{} : Bool}) ->
  {Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, [Mc.M.g(5n), Mc.M.g(6n)], st2), sregs, [Mc.R.wok(), Mc.R.n()], True{}, st2) ==
    Cr.Cir.exec.call.oom_check(U32.is_zero(Lg.St.reg(st2, 5n)), rdp.after(sregs, st2)) : Cr.Cir.Out}:
  match st2:
    case Cr.Cir.State{+regs2, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s2 : Cr.Cir.State = Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}
      +v0 = Lg.St.reg(s2, 5n)
      +v1 = Lg.St.reg(s2, 6n)
      +h5 : {Nat.is_lt(5n, Lg.St.nregs(s2)) == True{} : Bool} = ST.st.nat_lt_le(5n, 7n, Lg.St.nregs(s2), {==}, hn2)
      +h6 : {Nat.is_lt(6n, Lg.St.nregs(s2)) == True{} : Bool} = ST.st.nat_lt_le(6n, 7n, Lg.St.nregs(s2), {==}, hn2)
      +er0 = ST.st.reg_some(s2, 5n, h5)
      +er1 = ST.st.reg_some(s2, 6n, h6)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(5n), Mc.M.g(6n)], s2) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, 5n), Some{v0}, er0) :
          {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(s2, 6n), Some{Nil{}})) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, 6n), Some{v1}, er1) :
          {Cr.Cir.eval.many.cons(Some{v0}, Cr.Cir.eval.many.cons(_, Some{Nil{}})) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>}
        {==}
      +r1 = List.set(&2, U32, sregs, Mc.R.n(), v1)
      +hc1 : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, sregs)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, sregs), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +hc0p : {Nat.is_lt(Mc.R.wok(), List.length(&2, U32, r1)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, r1), List.length(&2, U32, sregs), ST.st.regs_set_len(sregs, Mc.R.n(), v1)) :
          {Nat.is_lt(Mc.R.wok(), _) == True{} : Bool}
        (%Equal.sym(Nat, List.length(&2, U32, sregs), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.wok(), _) == True{} : Bool}; {==})
      +r2 = List.set(&2, U32, r1, Mc.R.wok(), v0)
      +eset : {Cr.Cir.regs.set_many(sregs, [Mc.R.wok(), Mc.R.n()], [v0, v1]) == Some{r2} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Bool, Nat.is_lt(Mc.R.n(), List.length(&2, U32, sregs)), True{}, hc1) :
          {Cr.Cir.regs.set_many.then(Cr.Cir.regs.set.if(_, sregs, Mc.R.n(), v1), Mc.R.wok(), v0) == Some{r2} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Bool, Nat.is_lt(Mc.R.wok(), List.length(&2, U32, r1)), True{}, hc0p) :
          {Cr.Cir.regs.set.if(_, r1, Mc.R.wok(), v0) == Some{r2} : Maybe<&2, List<&2, U32>>}
        {==}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, [Mc.M.g(5n), Mc.M.g(6n)], s2), Some{[v0, v1]}, em) :
        {Cr.Cir.exec.call.ret(_, sregs, [Mc.R.wok(), Mc.R.n()], True{}, s2) == Cr.Cir.exec.call.oom_check(U32.is_zero(v0), rdp.after(sregs, s2)) : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(sregs, [Mc.R.wok(), Mc.R.n()], [v0, v1]), Some{r2}, eset) :
        {Cr.Cir.exec.call.store(_, True{}, [v0, v1], s2) == Cr.Cir.exec.call.oom_check(U32.is_zero(v0), rdp.after(sregs, s2)) : Cr.Cir.Out}
      {==}

def rdp.done_ok(o: Cr.Cir.Out, +sregs: List<&2, U32>, +s_cal: Cr.Cir.State, +B: Nat, +ws: List<&2, Nat>, +no_em: Bool,
  -Qb: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat},
  +hn_cal: {Nat.is_le(7n, Lg.St.nregs(s_cal)) == True{} : Bool},
  hfr: LgP.lg.out.st(o, st2 => LgP.lg.Frame(s_cal, st2, ws, no_em)),
  ho: Lg.Ok(o, Lg.Lim(s_cal), B, Qb, Lg.No),
  hpost: @+st2:Cr.Cir.State -> Qb(st2) ->
    ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), {Nat.is_lt(Lg.Lim(s_cal), B) == True{} : Bool}, Q(rdp.after(sregs, st2)))
) -> Lg.Ok(Cr.Cir.exec.call.done(o, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0], sregs, [Mc.R.wok(), Mc.R.n()], True{}),
       Lg.Lim(s_cal), B, Q, Lg.No):
  match o:
    case Cr.Cir.Out.next{+st2}:
      +hn2 : {Nat.is_le(7n, Lg.St.nregs(st2)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(s_cal), ST.st.frame_nregs(s_cal, st2, ws, no_em, hfr)) :
          {Nat.is_le(7n, _) == True{} : Bool}
        hn_cal
      +v0 = Lg.St.reg(st2, 5n)
      +ecall = rdp.ret_eq(sregs, st2, hlen, hn2)
      %Equal.sym(Cr.Cir.Out,
        Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, [Mc.M.g(5n), Mc.M.g(6n)], st2), sregs, [Mc.R.wok(), Mc.R.n()], True{}, st2),
        Cr.Cir.exec.call.oom_check(U32.is_zero(v0), rdp.after(sregs, st2)), ecall) :
        Lg.Ok(_, Lg.Lim(s_cal), B, Q, Lg.No)
      ST.st.bool_case_r(U32.is_zero(v0),
        ST.st.With(U32.is_zero(v0), {Nat.is_lt(Lg.Lim(s_cal), B) == True{} : Bool}, Q(rdp.after(sregs, st2))), hpost(st2, ho),
        Lg.Ok(Cr.Cir.exec.call.oom_check(U32.is_zero(v0), rdp.after(sregs, st2)), Lg.Lim(s_cal), B, Q, Lg.No),
        hw => hz =>
          %Equal.sym(Bool, U32.is_zero(v0), True{}, hz) :
            Lg.Ok(Cr.Cir.exec.call.oom_check(_, rdp.after(sregs, st2)), Lg.Lim(s_cal), B, Q, Lg.No)
          %hz : ST.st.With(_, {Nat.is_lt(Lg.Lim(s_cal), B) == True{} : Bool}, Q(rdp.after(sregs, st2)))
          hw,
        hw => hnz =>
          %Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) :
            Lg.Ok(Cr.Cir.exec.call.oom_check(_, rdp.after(sregs, st2)), Lg.Lim(s_cal), B, Q, Lg.No)
          %hnz : ST.st.With(_, {Nat.is_lt(Lg.Lim(s_cal), B) == True{} : Bool}, Q(rdp.after(sregs, st2)))
          hw)
    case Cr.Cir.Out.out_of_memory{}:
      %Equal.sym(Nat, List.length(&2, U32, sregs), Mc.Mach.regs(), hlen) :
        Lg.Ok(Cr.Cir.exec.call.oom_ok(True{} && Nat.is_eq(2n, 2n) && Cr.Cir.call.is_oom_vals(True{}, [0, 0]) &&
          Cr.Cir.regs.all_in(_, [Mc.R.wok(), Mc.R.n()])), Lg.Lim(s_cal), B, Q, Lg.No)
      ho
    case Cr.Cir.Out.not_done{}:
      ho
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.trap{}:
      ho

# the frame rule of Disp.call: the callee's body runs from rdp.callee, and
# each of its ends gives the caller's post (or out of memory below B)
def rdp.call(+funcs: List<&2, Cr.Cir.Func>, sd: Cr.Cir.State, +B: Nat, -Q: Cr.Cir.State -> Type,
  +nregs: Nat, +body: Cr.Cir.Stmt, -Qb: Cr.Cir.State -> Type,
  +hfn: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) ==
    Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +hn7: {Nat.is_le(7n, nregs) == True{} : Bool},
  +hsd: {Lg.St.nregs(sd) == Mc.Mach.regs() : Nat},
  tbody: Lg.Tot.go(funcs, True{}, body, rdp.callee(sd, nregs), B, Qb, Lg.No),
  hpost: @+st2:Cr.Cir.State -> Qb(st2) ->
    ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), {Nat.is_lt(Lg.Lim(sd), B) == True{} : Bool}, Q(rdp.after(Lg.St.regs(sd), st2)))
) -> Lg.Tot.with(funcs, Mv.Disp.call(), sd, B, Q, Lg.No):
  match sd:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (+fp, hfp) = tbody
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +vals = rdp.vals(s0)
      +cregs = rdp.cregs(s0, nregs)
      +s_cal : Cr.Cir.State = Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}
      +heval = rdp.eval_args(s0, hsd)
      +h5 : {Nat.is_le(5n, nregs) == True{} : Bool} = ST.st.nat_le_trans(5n, 7n, nregs, {==}, hn7)
      +hn_cal : {Nat.is_le(7n, Lg.St.nregs(s_cal)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, cregs), nregs, ST.st.cal_regs_len(vals, 5n, nregs, {==}, h5)) :
          {Nat.is_le(7n, _) == True{} : Bool}
        hn7
      (1n+fp,
        %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())),
          Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}}, hfn) :
          Lg.Ok(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(False{}, [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())], s0),
            [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), B, Q, Lg.No)
        %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(False{}, [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())], s0),
          Some{vals}, heval) :
          Lg.Ok(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}}, _,
            [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), B, Q, Lg.No)
        %Equal.sym(Bool, Nat.is_le(5n, nregs), True{}, h5) :
          Lg.Ok(Cr.Cir.exec.call.run(True{} && _ && True{}, 5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0], vals,
            [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), B, Q, Lg.No)
        rdp.done_ok(Cr.Cir.exec.go(fp, funcs, True{}, body, s_cal), regs, s_cal, B,
          Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || True{}, Qb, Q, hsd, hn_cal,
          LgP.lg.frame.go(fp, funcs, True{}, body, s_cal), hfp, hpost))

# =============================================================================
# 2. The redex: its call term, its arguments, their mask and count
# =============================================================================

# the mask that Disp.ck builds for the arguments ys (the first is bit 0)
def rdp.mask(ys: List<&2, A.Ag>) -> U32:
  match ys:
    case Nil{}:
      0
    case Con{A.Ag{q, _, _}, rest}:
      U32.or(U32.shln(rdp.mask(rest), 1n), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)))

# the count that Disp.cd builds for the arguments ys
def rdp.cnt(ys: List<&2, A.Ag>) -> U32:
  match ys:
    case Nil{}:
      0
    case Con{_, rest}:
      U32.add(rdp.cnt(rest), 1)

def rdp.ck_mask(g: Bk.Term, +xs: List<&2, A.Ag>) ->
  {Mv.Disp.ck(g, rdp.mask(xs)) == rdp.mask(A.AM.args(g, xs)) : U32}:
  match g:
    case Bk.Term.App{+p, f, x}:
      rdp.ck_mask(f, Con{A.Ag{p, El.Quan.live(p), x}, xs})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def rdp.cd_cnt(g: Bk.Term, +xs: List<&2, A.Ag>) ->
  {Mv.Disp.cd(g, rdp.cnt(xs)) == rdp.cnt(A.AM.args(g, xs)) : U32}:
  match g:
    case Bk.Term.App{+p, f, x}:
      rdp.cd_cnt(f, Con{A.Ag{p, El.Quan.live(p), x}, xs})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def rdp.mask1(q: Bk.Quan, +a: Bk.Term) ->
  {rdp.mask([A.Ag{q, El.Quan.live(q), a}]) == Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)) : U32}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rdp.spine(g: Bk.Term, +xs: List<&2, A.Ag>) ->
  {El.Term.spine(A.Ag.args(A.AM.args(g, xs)), El.Term.head(g)) == El.Term.spine(A.Ag.args(xs), g) : Bk.Term}:
  match g:
    case Bk.Term.App{+p, +f, +x}:
      rdp.spine(f, Con{A.Ag{p, El.Quan.live(p), x}, xs})
    case Bk.Term.Var{_}:
      {==}

# the live arguments are values
    case Bk.Term.Ref{_}:
      {==}

# the live arguments are values
    case Bk.Term.Ann{_, _}:
      {==}

# the live arguments are values
    case Bk.Term.Let{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Typ{_}:
      {==}

# the live arguments are values
    case Bk.Term.Min{_, _}:
      {==}

# the live arguments are values
    case Bk.Term.All{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Lam{_, _}:
      {==}

# the live arguments are values
    case Bk.Term.Sig{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Tup{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Prj{_}:
      {==}

# the live arguments are values
    case Bk.Term.Enu{_}:
      {==}

# the live arguments are values
    case Bk.Term.Lab{_}:
      {==}

# the live arguments are values
    case Bk.Term.Mat{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Efq{}:
      {==}

# the live arguments are values
    case Bk.Term.Eql{_, _, _}:
      {==}

# the live arguments are values
    case Bk.Term.Rfl{}:
      {==}

# the live arguments are values
    case Bk.Term.Rwt{_, _, _}:
      {==}

# the live arguments are values

def rdp.LV(+ds: List<&2, Bk.Def>, args: List<&2, El.Arg>) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{El.Arg{q, t}, rest}:
      (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, t, False{})) && rdp.LV(ds, rest)

# the bits of qm, from bit i, are the liveness of the arguments
def rdp.Bits(args: List<&2, El.Arg>, +qm: U32, +i: Nat) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{El.Arg{q, _}, rest}:
      Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)) && rdp.Bits(rest, qm, 1n+i)

def rdp.amm(+ds: List<&2, Bk.Def>, args: List<&2, El.Arg>, +qm: U32, +i: Nat,
  +hb: {rdp.Bits(args, qm, i) == True{} : Bool}, +hl: {rdp.LV(ds, args) == True{} : Bool}) ->
  {SS.ArgsMatchMask(ds, args, qm, i) == True{} : Bool}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +t}, rest}:
      +b = Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0))
      +v = Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, t, False{})
      K.bool.and_i(b && v, SS.ArgsMatchMask(ds, rest, qm, 1n+i),
        K.bool.and_i(b, v, K.bool.and_l(b, rdp.Bits(rest, qm, 1n+i), hb), K.bool.and_l(v, rdp.LV(ds, rest), hl)),
        rdp.amm(ds, rest, qm, 1n+i, K.bool.and_r(b, rdp.Bits(rest, qm, 1n+i), hb), K.bool.and_r(v, rdp.LV(ds, rest), hl)))

def rdp.lv_t(+ds: List<&2, Bk.Def>, g: Bk.Term, +xs: List<&2, A.Ag>,
  +hg: {El.Eval.vals(ds, g, True{}) == True{} : Bool}, +hx: {rdp.LV(ds, A.Ag.args(xs)) == True{} : Bool}) ->
  {rdp.LV(ds, A.Ag.args(A.AM.args(g, xs))) == True{} : Bool}:
  match g:
    case Bk.Term.App{+p, +f, +x}:
      +v = Bool.not(El.Quan.live(p)) || El.Eval.vals(ds, x, False{})
      rdp.lv_t(ds, f, Con{A.Ag{p, El.Quan.live(p), x}, xs},
        K.bool.and_l(El.Eval.vals(ds, f, True{}), v, hg),
        K.bool.and_i(v, rdp.LV(ds, A.Ag.args(xs)), K.bool.and_r(El.Eval.vals(ds, f, True{}), v, hg), hx))
    case Bk.Term.Var{_}:
      hx
    case Bk.Term.Ref{_}:
      hx
    case Bk.Term.Ann{_, _}:
      hx
    case Bk.Term.Let{_, _, _}:
      hx
    case Bk.Term.Typ{_}:
      hx
    case Bk.Term.Min{_, _}:
      hx
    case Bk.Term.All{_, _, _}:
      hx
    case Bk.Term.Lam{_, _}:
      hx
    case Bk.Term.Sig{_, _, _}:
      hx
    case Bk.Term.Tup{_, _, _}:
      hx
    case Bk.Term.Prj{_}:
      hx
    case Bk.Term.Enu{_}:
      hx
    case Bk.Term.Lab{_}:
      hx
    case Bk.Term.Mat{_, _, _}:
      hx
    case Bk.Term.Efq{}:
      hx
    case Bk.Term.Eql{_, _, _}:
      hx
    case Bk.Term.Rfl{}:
      hx
    case Bk.Term.Rwt{_, _, _}:
      hx

def rdp.lv(+ds: List<&2, Bk.Def>, +q: Bk.Quan, g: Bk.Term, +a: Bk.Term,
  +hv: {El.Eval.vals(ds, g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}) == True{} : Bool}) ->
  {rdp.LV(ds, A.Ag.args(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))) == True{} : Bool}:
  match g:
    case Bk.Term.App{+p, +f, +x}:
      +hx0 = K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})
      +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(p)) || El.Eval.vals(ds, x, False{}))
      rdp.lv_t(ds, Bk.Term.App{p, f, x}, [A.Ag{q, El.Quan.live(q), a}],
        K.bool.and_l(ok, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{p, f, x})), hv), hx0)
    case Bk.Term.Var{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Ref{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Ann{_, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Let{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Typ{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Min{_, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.All{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Lam{_, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Sig{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Tup{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Prj{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Enu{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Lab{_}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Mat{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Efq{}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Eql{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Rfl{}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right
    case Bk.Term.Rwt{_, _, _}:
      K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), True{}, ha, {==})

# with at most 4 arguments, the count and the mask are right

def rdp.bits(ys0: List<&2, A.Ag>) ->
  @+hl:{Nat.is_le(List.length(&2, A.Ag, ys0), 4n) == True{} : Bool} ->
  {Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}:
  match ys0:
    case Nil{}:
      +_hl => {==}
    case Con{A.Ag{q0, _, _}, ys1}:
      match q0:
        case Bk.Quan.Q0{}:
          match ys1:
            case Nil{}:
              +_hl => {==}
            case Con{A.Ag{q1, _, _}, ys2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q1{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q2{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
        case Bk.Quan.Q1{}:
          match ys1:
            case Nil{}:
              +_hl => {==}
            case Con{A.Ag{q1, _, _}, ys2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q1{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q2{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
        case Bk.Quan.Q2{}:
          match ys1:
            case Nil{}:
              +_hl => {==}
            case Con{A.Ag{q1, _, _}, ys2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q1{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                case Bk.Quan.Q2{}:
                  match ys2:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{q2, _, _}, ys3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q1{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                        case Bk.Quan.Q2{}:
                          match ys3:
                            case Nil{}:
                              +_hl => {==}
                            case Con{A.Ag{q3, _, _}, ys4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q1{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)
                                case Bk.Quan.Q2{}:
                                  match ys4:
                                    case Nil{}:
                                      +_hl => {==}
                                    case Con{A.Ag{q4, _, _}, ys5}:
                                      +hl => K.bool.ff({Nat.is_eq(List.length(&2, El.Arg, A.Ag.args(ys0)), U32.to_nat(rdp.cnt(ys0))) && rdp.Bits(A.Ag.args(ys0), rdp.mask(ys0), 0n) == True{} : Bool}, hl)

# the callee's parameter roots are the caller's Disp.rts
def rdp.rts(sd: Cr.Cir.State, +nregs: Nat, ys0: List<&2, A.Ag>) ->
  @+hl:{Nat.is_le(List.length(&2, A.Ag, ys0), 4n) == True{} : Bool} ->
  {List.append(&2, Hp.Rt, SS.ParamRts.go(rdp.callee(sd, nregs), A.Ag.args(ys0), 1n), []) == Mv.Disp.rts(sd, ys0, 0n) : List<&2, Hp.Rt>}:
  match sd:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match ys0:
        case Nil{}:
          +_hl => {==}
        case Con{A.Ag{_, _, _}, ys1}:
          match ys1:
            case Nil{}:
              +_hl => {==}
            case Con{A.Ag{_, _, _}, ys2}:
              match ys2:
                case Nil{}:
                  +_hl => {==}
                case Con{A.Ag{_, _, _}, ys3}:
                  match ys3:
                    case Nil{}:
                      +_hl => {==}
                    case Con{A.Ag{_, _, _}, ys4}:
                      match ys4:
                        case Nil{}:
                          +_hl => {==}
                        case Con{A.Ag{_, _, _}, ys5}:
                          +hl => K.bool.ff({List.append(&2, Hp.Rt, SS.ParamRts.go(rdp.callee(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, nregs), A.Ag.args(ys0), 1n), []) == Mv.Disp.rts(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, ys0, 0n) : List<&2, Hp.Rt>}, hl)

# =============================================================================
# 3. Facts of the heap, the registers and the terms
# =============================================================================

def rdp.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +p6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +p5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), p6)
  +p4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), p5)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), p4)

def rdp.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  +p6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +p5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), p6)
  +p4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), p5)
  +p3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), p4)
  +p2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), p3)
  +p1 = K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), p2)
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), p1)

def rdp.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  +p9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)), (U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))), h)
  +p8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p9)
  +p7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p8)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p7)

def rdp.fix_img(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +p9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)), (U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))), h)
  +p8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p9)
  +p7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p8)
  +p6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p7)
  +p5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), p6)
  +p4 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p5)
  +p3 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), p4)
  +p2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), p3)
  +p1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), p2)
  p1

def rdp.bodies_cg(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +at: U32,
  +h: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) -> {Hp.ImgOK.cg(x, m) == True{} : Bool}:
  match dl:
    case Nil{}:
      h
    case Con{Bk.Def{_, _, +v, _}, rest}:
      rdp.bodies_cg(rest, g, x, m, U32.add(at, Mc.Img.size(v)),
        K.bool.and_r(Bool.not(U32.is_zero(at)) && U32.is_le(at, Hp.Cx.im(x)) && Hp.ImgOK.at(g, x, m, at, v),
          Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))), h))

def rdp.img_cg(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) -> {Hp.ImgOK.cg(x, m) == True{} : Bool}:
  rdp.bodies_cg(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book(),
    K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) && Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
      Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h))

def rdp.u32_rel_zero_ok(c: Cmp, +v: U32, r: N.Rel(c, U32.to_nat(v), 0n),
  +e: {U32.to_nat(v) == 0n : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n+_, 0n); r)
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n, _); r)

def rdp.u32_to_nat_zero_ok(+v: U32, +e: {U32.to_nat(v) == 0n : Nat}) -> {U32.is_zero(v) == True{} : Bool}:
  rdp.u32_rel_zero_ok(U32.cmp(v, 0), v, N.U32.rel(v, 0), e)

# registers of rdp.after
def rdp.r1(+sregs: List<&2, U32>, +st2: Cr.Cir.State) -> List<&2, U32>:
  List.set(&2, U32, sregs, Mc.R.n(), Lg.St.reg(st2, 6n))

def rdp.r2(+sregs: List<&2, U32>, +st2: Cr.Cir.State) -> List<&2, U32>:
  List.set(&2, U32, rdp.r1(sregs, st2), Mc.R.wok(), Lg.St.reg(st2, 5n))

def rdp.len55(+sregs: List<&2, U32>, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}, +r: Nat,
  +h: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) -> {Nat.is_lt(r, List.length(&2, U32, sregs)) == True{} : Bool}:
  (%Equal.sym(Nat, List.length(&2, U32, sregs), Mc.Mach.regs(), hlen) : {Nat.is_lt(r, _) == True{} : Bool}; h)

def rdp.r1_len(+sregs: List<&2, U32>, +st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}) ->
  {List.length(&2, U32, rdp.r1(sregs, st2)) == Mc.Mach.regs() : Nat}:
  Equal.trans(Nat, List.length(&2, U32, rdp.r1(sregs, st2)), List.length(&2, U32, sregs), Mc.Mach.regs(),
    ST.st.regs_set_len(sregs, Mc.R.n(), Lg.St.reg(st2, 6n)), hlen)

def rdp.r2_len(+sregs: List<&2, U32>, +st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}) ->
  {List.length(&2, U32, rdp.r2(sregs, st2)) == Mc.Mach.regs() : Nat}:
  Equal.trans(Nat, List.length(&2, U32, rdp.r2(sregs, st2)), List.length(&2, U32, rdp.r1(sregs, st2)), Mc.Mach.regs(),
    ST.st.regs_set_len(rdp.r1(sregs, st2), Mc.R.wok(), Lg.St.reg(st2, 5n)), rdp.r1_len(sregs, st2, hlen))

# the register j of r2, for j other than wok
def rdp.r2_get(+sregs: List<&2, U32>, +st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}, +j: Nat,
  +hj: {Nat.is_eq(Mc.R.wok(), j) == False{} : Bool}) ->
  {List.get(&2, U32, rdp.r2(sregs, st2), j) == List.get(&2, U32, rdp.r1(sregs, st2), j) : Maybe<&2, U32>}:
  +e = K.list.get_set(U32, rdp.r1(sregs, st2), Mc.R.wok(), Lg.St.reg(st2, 5n), j,
    rdp.len55(rdp.r1(sregs, st2), rdp.r1_len(sregs, st2, hlen), Mc.R.wok(), {==}))
  (%Equal.sym(Bool, Nat.is_eq(Mc.R.wok(), j), False{}, hj) :
    {List.get(&2, U32, rdp.r2(sregs, st2), j) == Bool.pick(Maybe<&2, U32>, _, Some{Lg.St.reg(st2, 5n)}, List.get(&2, U32, rdp.r1(sregs, st2), j)) : Maybe<&2, U32>}; e)

def rdp.reg_after_wok(+sregs: List<&2, U32>, st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.reg(rdp.after(sregs, st2), Mc.R.wok()) == Lg.St.reg(st2, 5n) : U32}:
  match st2:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s2 : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +e = K.list.get_set(U32, rdp.r1(sregs, s2), Mc.R.wok(), Lg.St.reg(s2, 5n), Mc.R.wok(),
        rdp.len55(rdp.r1(sregs, s2), rdp.r1_len(sregs, s2, hlen), Mc.R.wok(), {==}))
      Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, rdp.r2(sregs, s2), Mc.R.wok()), Some{Lg.St.reg(s2, 5n)}, e)

def rdp.reg_after_n(+sregs: List<&2, U32>, st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.reg(rdp.after(sregs, st2), Mc.R.n()) == Lg.St.reg(st2, 6n) : U32}:
  match st2:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s2 : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +e1 = rdp.r2_get(sregs, s2, hlen, Mc.R.n(), {==})
      +e2 = K.list.get_set(U32, sregs, Mc.R.n(), Lg.St.reg(s2, 6n), Mc.R.n(), rdp.len55(sregs, hlen, Mc.R.n(), {==}))
      Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, rdp.r2(sregs, s2), Mc.R.n()), Some{Lg.St.reg(s2, 6n)},
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rdp.r2(sregs, s2), Mc.R.n()), List.get(&2, U32, rdp.r1(sregs, s2), Mc.R.n()), Some{Lg.St.reg(s2, 6n)}, e1, e2))

def rdp.get_after_sp(+sregs: List<&2, U32>, +st2: Cr.Cir.State, +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat}) ->
  {List.get(&2, U32, rdp.r2(sregs, st2), Mc.R.sp()) == List.get(&2, U32, sregs, Mc.R.sp()) : Maybe<&2, U32>}:
  +e1 = rdp.r2_get(sregs, st2, hlen, Mc.R.sp(), {==})
  +e2 = K.list.get_set(U32, sregs, Mc.R.n(), Lg.St.reg(st2, 6n), Mc.R.sp(), rdp.len55(sregs, hlen, Mc.R.n(), {==}))
  Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rdp.r2(sregs, st2), Mc.R.sp()), List.get(&2, U32, rdp.r1(sregs, st2), Mc.R.sp()),
    List.get(&2, U32, sregs, Mc.R.sp()), e1, e2)

def rdp.kept2(+sregs: List<&2, U32>, +st2: Cr.Cir.State) ->
  {Lg.Regs.kept(sregs, rdp.r2(sregs, st2), [Mc.R.wok(), Mc.R.n()], 0n) == True{} : Bool}:
  +k1 = LgP.lg.regs.kept_set(sregs, Mc.R.n(), Lg.St.reg(st2, 6n), 0n)
  +k2 = LgP.lg.regs.kept_set(rdp.r1(sregs, st2), Mc.R.wok(), Lg.St.reg(st2, 5n), 0n)
  LgP.lg.regs.kept_trans(sregs, rdp.r1(sregs, st2), rdp.r2(sregs, st2), [Mc.R.wok(), Mc.R.n()], 0n,
    LgP.lg.regs.kept_app_r(sregs, rdp.r1(sregs, st2), [Mc.R.wok()], [Mc.R.n()], 0n, k1),
    LgP.lg.regs.kept_app_l(rdp.r1(sregs, st2), rdp.r2(sregs, st2), [Mc.R.wok()], [Mc.R.n()], 0n, k2))

# the term of a root of H is canonical
def rdp.canon_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +v: Bk.Term, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, [Hp.Rt{c, 0n, v}], fs, chs) == True{} : Bool}) -> {C.Canon.term(v, 0n) == v : Bk.Term}:
  +hr = rdp.h_rts(x, st, L, [Hp.Rt{c, 0n, v}], fs, chs, h)
  +a = (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h3 = K.bool.and_l(a && Hp.V.held.at(x, st, c, 0n, v), True{}, hr)
  +hh = K.bool.and_r(a, Hp.V.held.at(x, st, c, 0n, v), h3)
  RCS.s.canon_term_id(v, 0n, RCS.s.canon_of_held_at(x, st, c, 0n, v, hh))

# a stuck term stays stuck in the frames fs
def rdp.stuck_plugs(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  h: SS.Eval.stuck(ds, t)) -> Mv.Stuck(ds, A.AF.plugs(fs, t)):
  (+k, hk) = h
  (+u, hu) = hk
  (+es, hr) = hu
  (+hv, +hs) = hr
  +er = PP.pp.run_plugs(k, ds, fs, Some{t}, u, hfs, es)
  (+hs2, +hv2) = AP.am.ev.stuck(ds, fs, u, hfs, hs, hv)
  (k, (A.AF.plugs(fs, u), (er, (hv2, hs2))))

# a stuck term of s0 is a halt with 2
def rdp.halt2(+ds: List<&2, Bk.Def>, +s0: A.AS, +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  h: Mv.Stuck(ds, A.AS.term(s0))) -> A.AO.ok_multi(ds, s0, A.AO.halt{2, []}):
  (+k, hk) = h
  (+u, hu) = hk
  (+es, hr) = hu
  (+hv, +hs) = hr
  +t = A.AS.term(s0)
  +hcan = K.bool.and_r(A.AFs.ok(ds, A.AS.fs(s0)) && (Bool.not(A.AS.ret(s0)) || El.Eval.vals(ds, A.AS.focus(s0), False{})), C.Canon.is(t), ok)
  +hcf = C.term.is_eq_ok(C.Canon.term(t, 0n), t, hcan)
  +ecs : {C.CSteps(k, ds, Some{t}) == Some{C.Canon.term(u, 0n)} : Maybe<Bk.Term>} =
    %hcf : {C.CSteps(k, ds, Some{_}) == Some{C.Canon.term(u, 0n)} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, C.CSteps(k, ds, Some{C.Canon.term(t, 0n)}), C.Canon.opt(El.Eval.steps(k, ds, t)), C.canon.steps(k, ds, t)) :
      {_ == Some{C.Canon.term(u, 0n)} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, El.Eval.steps(k, ds, t), Some{u}, es) : {C.Canon.opt(_) == Some{C.Canon.term(u, 0n)} : Maybe<Bk.Term>}
    {==}
  +est : {C.CStep(ds, C.Canon.term(u, 0n)) == None{} : Maybe<Bk.Term>} =
    %Equal.sym(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(u, 0n)), C.CStep(ds, u), C.canon.step(ds, u)) : {_ == None{} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, hs) : {C.Canon.opt(_) == None{} : Maybe<Bk.Term>}
    {==}
  +evf : {El.Eval.vals(ds, C.Canon.term(u, 0n), False{}) == False{} : Bool} =
    Equal.trans(Bool, El.Eval.vals(ds, C.Canon.term(u, 0n), False{}), El.Eval.vals(ds, u, False{}), False{},
      C.canon.vals(ds, u, 0n, False{}), hv)
  (k,
    %Equal.sym(Maybe<Bk.Term>, C.CSteps(k, ds, Some{t}), Some{C.Canon.term(u, 0n)}, ecs) : {A.AO.halt_at(ds, 2, [], _) == True{} : Bool}
    %Equal.sym(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(u, 0n)), None{}, est) :
      {C.Tm.none(_) && A.AO.res(2, Pg.Program.result(ds, Some{C.Canon.term(u, 0n)}), []) == True{} : Bool}
    %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(u, 0n), False{}), False{}, evf) :
      {A.AO.res(2, Pg.Program.result.if(_, C.Canon.term(u, 0n)), []) == True{} : Bool}
    {==})

# a valid multi-step move to AS{False, r, fs} from Steps of the focus u (as pp.multi)
def rdp.multi_f(+ds: List<&2, Bk.Def>, +s0: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, +r: Bk.Term,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, u) : Bk.Term},
  +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  hst: Pr.Steps(ds, u, r),
  +hcr: {C.Canon.term(r, 0n) == r : Bk.Term}) ->
  A.AO.ok_multi(ds, s0, A.AO.next{A.AS{False{}, r, fs}}):
  PrP.e.steps_elim(ds, u, r, A.AO.ok_multi(ds, s0, A.AO.next{A.AS{False{}, r, fs}}), hst, +k => +ek =>
      +hcan0 = K.bool.and_r(A.AFs.ok(ds, A.AS.fs(s0)) && (Bool.not(A.AS.ret(s0)) || El.Eval.vals(ds, A.AS.focus(s0), False{})),
        C.Canon.is(A.AS.term(s0)), ok)
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(fs, u), 0n), A.AF.plugs(fs, u),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(fs, u)), C.Canon.is(A.AS.term(s0)), True{},
          AP.am.cong.canon_is(A.AF.plugs(fs, u), A.AS.term(s0), Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, u), et)),
          hcan0))
      +he = AP.am.p2.snd({C.Canon.term(u, 0n) == u : Bk.Term},
        {C.Canon.term(A.AF.plugs(fs, r), 0n) == A.AF.plugs(fs, C.Canon.term(r, 0n)) : Bk.Term},
        AP.am.plugs.canon(fs, u, r, hcf))
      +hcr2 : {C.Canon.term(A.AF.plugs(fs, r), 0n) == A.AF.plugs(fs, r) : Bk.Term} =
        Equal.trans(Bk.Term, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, C.Canon.term(r, 0n)), A.AF.plugs(fs, r),
          he, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), C.Canon.term(r, 0n), r, hcr))
      +hcan2 : {C.Canon.is(A.AF.plugs(fs, r)) == True{} : Bool} =
        (%Equal.sym(Bk.Term, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, r), hcr2) :
          {C.Term.is_eq(_, A.AF.plugs(fs, r)) == True{} : Bool}; C.term.is_eq_refl(A.AF.plugs(fs, r)))
      +hrun = PP.pp.run_plugs(1n+k, ds, fs, Some{u}, r, hfs, ek)
      +hcs : {C.CSteps(1n+k, ds, Some{A.AS.term(s0)}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>} =
        (%Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, u), et) : {C.CSteps(1n+k, ds, Some{_}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
          (%hcf : {C.CSteps(1n+k, ds, Some{_}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
            (%Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+k, ds, Some{C.Canon.term(A.AF.plugs(fs, u), 0n)}), C.Canon.opt(El.Eval.steps(1n+k, ds, A.AF.plugs(fs, u))),
                C.canon.steps(1n+k, ds, A.AF.plugs(fs, u))) : {_ == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+k, ds, Some{A.AF.plugs(fs, u)}), Some{A.AF.plugs(fs, r)}, hrun) :
                {C.Canon.opt(_) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
                Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, r), hcr2)))))
      +htm : {C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r)) == True{} : Bool} =
        (%Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), Some{A.AF.plugs(fs, r)}, hcs) :
          {C.Tm.is(_, A.AF.plugs(fs, r)) == True{} : Bool}; C.term.is_eq_refl(A.AF.plugs(fs, r)))
      +hok2 = AP.am.and.i(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, r)),
        AP.am.and.i(A.AFs.ok(ds, fs), True{}, hfs, {==}), hcan2)
      (k, AP.am.and.i(A.AS.ok0(ds, A.AS{False{}, r, fs}),
        Bool.or(A.AO.adm(s0, A.AS{False{}, r, fs}), C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r))),
        hok2, AP.am.or.r(A.AO.adm(s0, A.AS{False{}, r, fs}), C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r)), htm))))
