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
import ./sem_vm_dec.bend as VD
import ./sem_round.bend as SR
import ../need_big.bend as N
import ../Machine/prims/impl.bend as PrP
import ../Machine/canon/impl.bend as CP
import ../Machine/routines/prims.bend as RP
import ./sem_image.bend as Img
import ./sem_loop.bend as SL
import ./sem_mem_room.bend as MR
import ./spec.bend as CgS
import ./sem_imgcg.bend as SIC
import ../Machine/moves/round_any.bend as RA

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
# 2b. Copies of sem_expr lemmas (sem_expr is not imported)
# =============================================================================

def rdp.se.g.agree(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +hsa: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_r(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hsa)

def rdp.se.dc.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def rdp.se.hic.cellf(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +c: U32, +a0: U32, +a2: U32, +a3: U32) -> Bool:
  U32.is_eq(a0, Hp.Fd(0n, m0, c)) && U32.is_eq(a2, Hp.Fd(2n, m0, c)) &&
    Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
      meta, a3, Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c))

def rdp.se.u32_eq_ok(a: U32, b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, CP.canon.word.cmp.ok(32n, wa, wb, h))

def rdp.se.hic.cell(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c) == True{} : Bool},
  +ha: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c) == True{} : Bool}:
  +a01 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), ha)
  +q3 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), ha)
  +q0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), a01)
  +q2 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), a01)
  +e0 = Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), rdp.se.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), q0))
  +e2 = Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), rdp.se.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), q2))
  +e3 = Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), rdp.se.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), q3))
  %e0 : {rdp.se.hic.cellf(rq, x, meta, m0, c, _, Hp.Fd(2n, m2, c), Hp.Fd(3n, m2, c)) == True{} : Bool}
  %e2 : {rdp.se.hic.cellf(rq, x, meta, m0, c, Hp.Fd(0n, m, c), _, Hp.Fd(3n, m2, c)) == True{} : Bool}
  %e3 : {rdp.se.hic.cellf(rq, x, meta, m0, c, Hp.Fd(0n, m, c), Hp.Fd(2n, m, c), _) == True{} : Bool}
  hs

def rdp.se.hic.go(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hs: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool},
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      K.bool.and_i(Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m2),
        rdp.se.hic.cell(rq, x, meta, m0, m, m2, c,
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), hs),
          K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)),
        rdp.se.hic.go(j, U32.inc(c), rq, x, meta, m0, m, m2,
          K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), hs),
          K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)))

# 307 <= im, from RefMetaOk

def rdp.se.hic.agree_w(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hic: {Hp.ImgOK.cgw(x, meta, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}:
  +m0 = Hp.ImgOK.img0(x)
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +p = I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) && I.ImgOK.agree.go(n2, Mc.I.book(), m, m2)
  rdp.se.dc.or_elim(U32.is_lt(Hp.Cx.im(x), 307), p, {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}, hag,
    hlt => K.bool.ff({Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool},
      Equal.trans(Bool, False{}, U32.is_le(307, Hp.Cx.im(x)), True{},
        Equal.sym(Bool, U32.is_le(307, Hp.Cx.im(x)), False{}, RP.pr.u32_lt_not_le(Hp.Cx.im(x), 307, hlt)), h307)),
    ha => (
      +ha12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m, m2), ha)
      +ha3 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m, m2), ha)
      +ha1 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), ha12)
      +s1 = K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m), hic)
      +s2 = K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m), hic)
      K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m2),
        rdp.se.hic.go(282n, 1, True{}, x, meta, m0, m, m2, s1, ha1),
        rdp.se.hic.go(n2, Mc.I.book(), True{}, x, meta, m0, m, m2, s2, ha3))))

def rdp.se.hic.agree(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.cg(x, m2) == True{} : Bool}:
  rdp.se.hic.agree_w(x, Hp.CgMeta(Hp.Cx.ds(x)), m, m2, h307, hic, hag)

# the three facts, moved from m to m2

def rdp.se.hic.im307(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rm: VM.RefMetaOk(x, meta, m)) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), VM.TblF3Low(25n, Mc.I.table(), m),
    K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && VM.TblF3Low(25n, Mc.I.table(), m), VM.RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm))

def rdp.se.g.ic(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hsa: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}:
  rdp.se.hic.agree(x, Lg.St.cells(st0), Lg.St.cells(st), rdp.se.hic.im307(x, meta, Lg.St.cells(st0), rm0), hic0, rdp.se.g.agree(x, st0, st, hsa))

def rdp.se.eval_peak.steps.go(m: Maybe<Bk.Term>, +p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {El.Eval.steps(p, ds, t2) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(p, ds, m) == Some{u} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      K.bool.ff({El.Eval.run(p, ds, None{}) == Some{u} : Maybe<Bk.Term>}, h)
    case Some{t2}:
      rec(t2, h)

def rdp.se.eval_peak.steps(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {El.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h))
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, t, u, eq)
    case 1n++p:
      +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s),
        SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h)
      rdp.se.eval_peak.steps.go(El.Eval.step(ds, t), p, ds, u, s, hs, t2 => ht2 => rdp.se.eval_peak.steps(p, ds, t2, u, s, ht2))

def rdp.se.steps1.to_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  h: SS.Steps1B(ds, t, u, bd)) -> Pr.Steps(ds, t, u):
  match bd h:
    case SS.Bound.any{} hs:
      hs
    case SS.Bound.fin{+n, +s, _} Tuple{+k, hk}:
      (k, rdp.se.eval_peak.steps(1n+k, ds, t, u, s, K.bool.and_r(Nat.is_le(1n+k, n), SS.Eval.peak(ds, 1n+k, t, u, s), hk)))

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
  (%hj :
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
  (hv0, hs0) = hr
  +hv : {El.Eval.vals(ds, u, False{}) == False{} : Bool} = hv0
  +hs : {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>} = hs0
  +er = PP.pp.run_plugs(k, ds, fs, Some{t}, u, hfs, es)
  +pst = AP.am.ev.stuck(ds, fs, u, hfs, hs, hv)
  +hs2 = AP.am.p2.fst({El.Eval.step(ds, A.AF.plugs(fs, u)) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, A.AF.plugs(fs, u), False{}) == False{} : Bool}, pst)
  +hv2 = AP.am.p2.snd({El.Eval.step(ds, A.AF.plugs(fs, u)) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, A.AF.plugs(fs, u), False{}) == False{} : Bool}, pst)
  (k, (A.AF.plugs(fs, u), (er, (hv2, hs2))))

# a stuck term of s0 is a halt with 2
def rdp.halt2(+ds: List<&2, Bk.Def>, +s0: A.AS, +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  h: Mv.Stuck(ds, A.AS.term(s0))) -> A.AO.ok_multi(ds, s0, A.AO.halt{2, []}):
  (+k, hk) = h
  (+u, hu) = hk
  (+es, hr) = hu
  (hv0, hs0) = hr
  +hv : {El.Eval.vals(ds, u, False{}) == False{} : Bool} = hv0
  +hs : {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>} = hs0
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

# =============================================================================
# 4. The dispatch's post, code by code
# =============================================================================

# the arguments of the redex App q g a (M.redex's spine args)
def rdp.ys(+q: Bk.Quan, +g: Bk.Term, +a: Bk.Term) -> List<&2, A.Ag>:
  A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])

def rdp.fin(+kk: Nat, +S: Nat, +cap: Nat) -> SS.Bound:
  SS.Bound.fin{kk, S, cap}

# H after the call, and Disp.keep, from the codegen's CgH and MemOk
def rdp.hk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, sd: Cr.Cir.State, st2: Cr.Cir.State, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +kk: Nat, +S: Nat, +cap: Nat,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +hsf: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st2, L2, rs, Lg.St.reg(sd, Mc.R.sp()), fs, []) == True{} : Bool},
  +hmo: {SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, SS.Bound.fin{kk, S, cap}) == True{} : Bool}) ->
  {Hp.H(x, rdp.after(Lg.St.regs(sd), st2), L2, rs, fs, []) &&
    Mv.Disp.keep(x, sd, rdp.after(Lg.St.regs(sd), st2), L2, cap) == True{} : Bool}:
  match sd st2:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}
         Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
      +s0d : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +s2 : Cr.Cir.State = Cr.Cir.State{rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2}
      +cal = rdp.callee(s0d, nregs)
      +A2 = rdp.after(rg, s2)
      +hic2 = rdp.se.g.ic(x, meta, cal, s2, rm, hic, hsf)
      +hsp : {List.get(&2, U32, rdp.r2(rg, s2), Mc.R.sp()) == Some{Lg.St.reg(s0d, Mc.R.sp())} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rdp.r2(rg, s2), Mc.R.sp()), List.get(&2, U32, rg, Mc.R.sp()),
          Some{Lg.St.reg(s0d, Mc.R.sp())}, rdp.get_after_sp(rg, s2, hlen),
          ST.st.reg_some(s0d, Mc.R.sp(), rdp.len55(rg, hlen, Mc.R.sp(), {==})))
      +hH = VD.vmd.cgh.of_ss(x, meta, nregs, s2, rdp.r2(rg, s2), L2, rs, Lg.St.reg(s0d, Mc.R.sp()), fs, [], mp, hic2,
        rdp.r2_len(rg, s2, hlen), hsp, hcg)
      +sfx = SS.SameFixed(cal, s2)
      +agr = I.ImgOK.agree(x, Lg.St.cells(cal), Lg.St.cells(s2))
      +hkept = rdp.kept2(rg, s2)
      +same : {R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) == True{} : Bool} =
        %Equal.sym(Bool, Lg.Regs.kept(rg, rdp.r2(rg, s2), [Mc.R.wok(), Mc.R.n()], 0n), True{}, hkept) :
          {_ && U32.is_eq(Lg.St.limit(A2), Lg.St.limit(s0d)) &&
            Sd.Name.is_eq(Lg.St.input(A2), Lg.St.input(s0d)) && U32.is_eq(Lg.St.first(A2), Lg.St.first(s0d)) &&
            U32.is_eq(Lg.St.image(A2), Lg.St.image(s0d)) && U32.is_eq(Lg.St.outn(A2), Lg.St.outn(s0d)) &&
            Sd.Name.is_eq(Lg.St.out(A2), Lg.St.out(s0d)) == True{} : Bool}
        K.bool.and_l(sfx, agr, hsf)
      +hag = K.bool.and_r(sfx, agr, hsf)
      +le = Nat.is_le(List.length(&2, U32, L2), cap)
      +hw = R.Hw(s0d, A2, Hp.Cx.fi(x), cap)
      +stt = Nat.is_le(R.Stat(A2), R.Stat(s0d))
      +m12 = K.bool.and_l(le && hw, stt, hmo)
      +hkeep = K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) && agr && le && hw, stt,
        K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) && agr && le, hw,
          K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) && agr, le,
            K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]), agr, same, hag),
            K.bool.and_l(le, hw, m12)),
          K.bool.and_r(le, hw, m12)),
        K.bool.and_r(le && hw, stt, hmo))
      K.bool.and_i(Hp.H(x, A2, L2, rs, fs, []), Mv.Disp.keep(x, s0d, A2, L2, cap), hH, hkeep)

# code 2's alternative: more steps, or both stuck
def rdp.code2.or(+ds: List<&2, Bk.Def>, +s0: A.AS, +fs: List<&2, A.AF>, +app: Bk.Term, +u: Bk.Term, +ct: Bk.Term,
  +kk: Nat, +S: Nat, +cap: Nat,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, app) : Bk.Term},
  +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +ect: {ct == app : Bk.Term},
  +hcan: {C.Canon.term(u, 0n) == u : Bk.Term},
  hor: Or(SS.Steps1B(ds, ct, u, SS.Bound.fin{kk, S, cap}), SS.Eval.stuck(ds, ct) & SS.Eval.stuck(ds, u))) ->
  Or(A.AO.ok_multi(ds, s0, A.AO.next{A.AS{False{}, u, fs}}),
    Mv.Stuck(ds, A.AS.term(s0)) & Mv.Stuck(ds, A.AS.term(A.AS{False{}, u, fs}))):
  match hor:
    case Inl{hs}:
      Inl{rdp.multi_f(ds, s0, fs, app, u, et, ok, hfs,
        (%ect : Pr.Steps(ds, _, u); rdp.se.steps1.to_steps(ds, ct, u, SS.Bound.fin{kk, S, cap}, hs)), hcan)}
    case Inr{hss}:
      (h_ct, h_u) = hss
      Inr{((%Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et) : Mv.Stuck(ds, _);
          rdp.stuck_plugs(ds, fs, app, hfs, (%ect : SS.Eval.stuck(ds, _); h_ct))),
        rdp.stuck_plugs(ds, fs, u, hfs, h_u))}

# =============================================================================
# 8. The BAILOUT (code 4)
# =============================================================================

def rdp.is_ref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

# the redex of a spine with the head Ref k is the call of k's body
def rdp.redex_body(+ds: List<&2, Bk.Def>, +q: Bk.Quan, g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term}) ->
  {A.AM.redex(ds, q, g, a, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}:
  match g:
    case Bk.Term.Var{+i}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Ref{+kk}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Ann{+x0, +t0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Let{+q0, +v0, +f0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Typ{+t0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Min{+a0, +b0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.All{+q0, +a0, +b0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Lam{+q0, +f0}:
      K.bool.ff({A.AM.redex(ds, q, g, a, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
        Equal.cong(Bk.Term, Bool, rdp.is_ref, El.Term.head(g), Bk.Term.Ref{k}, eh))
    case Bk.Term.App{+q0, +f0, +x0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Sig{+q0, +a0, +b0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Tup{+q0, +a0, +b0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Prj{+h0}:
      K.bool.ff({A.AM.redex(ds, q, g, a, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
        Equal.cong(Bk.Term, Bool, rdp.is_ref, El.Term.head(g), Bk.Term.Ref{k}, eh))
    case Bk.Term.Enu{+ks}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Lab{+kk}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Mat{+kk, +h0, +m0}:
      K.bool.ff({A.AM.redex(ds, q, g, a, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
        Equal.cong(Bk.Term, Bool, rdp.is_ref, El.Term.head(g), Bk.Term.Ref{k}, eh))
    case Bk.Term.Efq{}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Eql{+a0, +b0, +t0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Rfl{}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      (%Equal.sym(Bk.Term, El.Term.head(g), Bk.Term.Ref{k}, eh) :
        {A.AM.head(ds, _, rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) == A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO}; {==})

# the static fact of a BAILOUT: for a def k with a meta id (a compiled def),
# on arguments that fit its arity and mask, the machine's walk of k's body on
# the rebuilt arguments (Q2 read as Q1) does not wait and gives the same call
def rdp.BailOk(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> -> @+ys:List<&2, A.Ag> -> @+p:A.AS -> @+fs:List<&2, A.AF> ->
  @+hi:{U32.is_ne(Mv.Disp.id(Mc.Img.trie.find(meta, k)), 0) == True{} : Bool} ->
  @+hp:{SS.ParamsOk(ds, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k)), A.Ag.args(ys)) == True{} : Bool} ->
  Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(ys), p, fs, A.AM.body(ds, El.Book.get(ds, k), ys, p, fs))

# the BAILOUT's term fact at the redex
def rdp.bail_at(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  h: Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs))) ->
  Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(ds, q, g, a, fs)):
  (%Equal.sym(A.AO, A.AM.redex(ds, q, g, a, fs), A.AM.body(ds, El.Book.get(ds, k), rdp.ys(q, g, a), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs), rdp.redex_body(ds, q, g, a, fs, k, eh)) :
    Mv.Disp.bail(ds, El.Book.get(ds, k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, _); h)


# OPEN (contract): a BAILOUT's live cells are at most the caller's. Not provable:
# SS.DispatchPost.of's code 4 does not carry it (it has no L); see the report
def rdp.ll4(+L: List<&2, U32>, +L2: List<&2, U32>) ->
  {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool}:
  ?TODO

# the post of the codegen, for the status code != 0, gives Disp.post.of
def rdp.post.map(code: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s0: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +k: List<&2, Word(8n)>, +st2: Cr.Cir.State,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +ect: {SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a))) == Bk.Term.App{q, g, a} : Bk.Term},
  +hsf: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, A.Ag, rdp.ys(q, g, a)), 4n) == True{} : Bool},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +hnz: {Nat.is_eq(code, 0n) == False{} : Bool},
  hpo: SS.DispatchPost.of(code, x, meta, nregs, k, Lg.St.reg(st2, 6n), rdp.callee(sd, nregs), A.Ag.args(rdp.ys(q, g, a)), [],
    Lg.St.reg(sd, Mc.R.sp()), fs, SS.Bound.fin{kk, S, cap}, st2)
) -> Mv.Disp.post.of(code, x, s0, cap, sd, L, fs, q, g, a, k, rdp.after(Lg.St.regs(sd), st2)):
  match code:
    case 0n:
      K.bool.ff(Empty, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, hnz))
    case 1n+c1:
      match c1:
        case 0n:
          (+L2, h1) = hpo
          (+v, h2) = h1
          (+hb, hs) = h2
          +ds = Hp.Cx.ds(x)
          +app : Bk.Term = Bk.Term.App{q, g, a}
          +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
          +A2 = rdp.after(Lg.St.regs(sd), st2)
          +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
          +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
          +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
          +cgv = SS.CgH(x, meta, nregs, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, v}], Lg.St.reg(sd, Mc.R.sp()), fs, [])
          +vv = El.Eval.vals(ds, v, False{})
          +mo = SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, bd)
          +hcv = K.bool.and_l(cgv && vv, mo, hb)
          +hk0 = rdp.hk(x, meta, nregs, sd, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, v}], fs, kk, S, cap, mp, rm, hic, hlen, hsf,
            K.bool.and_l(cgv, vv, hcv), K.bool.and_r(cgv && vv, mo, hb))
          +hk : {Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, v}], fs, []) && Mv.Disp.keep(x, sd, A2, L2, cap) == True{} : Bool} =
            (%eret : {Hp.H(x, A2, L2, [Hp.Rt{_, 0n, v}], fs, []) && Mv.Disp.keep(x, sd, A2, L2, cap) == True{} : Bool}; hk0)
          +hcan = rdp.canon_root(x, A2, L2, Lg.St.reg(A2, Mc.R.n()), v, fs, [],
            K.bool.and_l(Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, v}], fs, []), Mv.Disp.keep(x, sd, A2, L2, cap), hk))
          hst : Pr.Steps(ds, app, v) = (%ect : Pr.Steps(ds, _, v); rdp.se.steps1.to_steps(ds, ct, v, bd, hs))
          (L2, (v, (hk, PP.pp.multi(ds, s0, fs, app, v, et, ok, hfs, hst, K.bool.and_r(cgv, vv, hcv), hcan))))
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, h1) = hpo
              (+u, h2) = h1
              (+hb, hor) = h2
              +ds = Hp.Cx.ds(x)
              +app : Bk.Term = Bk.Term.App{q, g, a}
              +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
              +A2 = rdp.after(Lg.St.regs(sd), st2)
              +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
              +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
              +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
              +cgu = SS.CgH(x, meta, nregs, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, u}], Lg.St.reg(sd, Mc.R.sp()), fs, [])
              +mo = SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, bd)
              +hk0 = rdp.hk(x, meta, nregs, sd, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, u}], fs, kk, S, cap, mp, rm, hic, hlen, hsf,
                K.bool.and_l(cgu, mo, hb), K.bool.and_r(cgu, mo, hb))
              +hk : {Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, u}], fs, []) && Mv.Disp.keep(x, sd, A2, L2, cap) == True{} : Bool} =
                (%eret : {Hp.H(x, A2, L2, [Hp.Rt{_, 0n, u}], fs, []) && Mv.Disp.keep(x, sd, A2, L2, cap) == True{} : Bool}; hk0)
              +hcan = rdp.canon_root(x, A2, L2, Lg.St.reg(A2, Mc.R.n()), u, fs, [],
                K.bool.and_l(Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, u}], fs, []), Mv.Disp.keep(x, sd, A2, L2, cap), hk))
              (L2, (u, (hk,
                rdp.code2.or(ds, s0, fs, app, u, ct, kk, S, cap, et, ok, hfs, ect, hcan, hor))))
            case 1n+c3:
              match c3:
                case 0n:
                  (_, h1) = hpo
                  (_, hst) = h1
                  +ds = Hp.Cx.ds(x)
                  +app : Bk.Term = Bk.Term.App{q, g, a}
                  +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
                  +A2 = rdp.after(Lg.St.regs(sd), st2)
                  +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
                  +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
                  +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
                  rdp.halt2(ds, s0, ok, (%ets : Mv.Stuck(ds, _); rdp.stuck_plugs(ds, fs, app, hfs, (%ect : SS.Eval.stuck(ds, _); hst))))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb0) = hpo
                      +hb : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts.go(rdp.callee(sd, nregs), A.Ag.args(rdp.ys(q, g, a)), 1n), []), Lg.St.reg(sd, Mc.R.sp()), fs, []) &&
                        SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, SS.Bound.fin{kk, S, cap}) == True{} : Bool} = hb0
                      +ys = rdp.ys(q, g, a)
                      +A2 = rdp.after(Lg.St.regs(sd), st2)
                      +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
                      +callee = rdp.callee(sd, nregs)
                      +prts = List.append(&2, Hp.Rt, SS.ParamRts.go(callee, A.Ag.args(ys), 1n), [])
                      +rs = Mv.Disp.rts(sd, ys, 0n)
                      +sp0 = Lg.St.reg(sd, Mc.R.sp())
                      +cg4 = SS.CgH(x, meta, nregs, st2, L2, prts, sp0, fs, [])
                      +mo = SS.MemOk(x, callee, st2, L2, bd)
                      +hcg : {SS.CgH(x, meta, nregs, st2, L2, rs, sp0, fs, []) == True{} : Bool} =
                        (%rdp.rts(sd, nregs, ys, hl) : {SS.CgH(x, meta, nregs, st2, L2, _, sp0, fs, []) == True{} : Bool}; K.bool.and_l(cg4, mo, hb))
                      +hk0 = rdp.hk(x, meta, nregs, sd, st2, L2, rs, fs, kk, S, cap, mp, rm, hic, hlen, hsf, hcg, K.bool.and_r(cg4, mo, hb))
                      # OPEN: |L2| <= |L| is not in SS.DispatchPost.of's code 4
                      +HK = Hp.H(x, A2, L2, rs, fs, []) && Mv.Disp.keep(x, sd, A2, L2, cap)
                      (L2, (K.bool.and_i(HK, Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hk0, rdp.ll4(L, L2)), hbl))
                    case 1n+c5:
                      Empty.absurd(Mv.Disp.post.of(1n+1n+1n+1n+1n+c5, x, s0, cap, sd, L, fs, q, g, a, k, rdp.after(Lg.St.regs(sd), st2)), hpo)

# =============================================================================
# 5. Dispatch: DispatchOk gives Mv.Dispatch
# =============================================================================

# the static facts of the image: a Ref meta with an id names k's codegen info
# (its id, arity and mask), with an arity of at most 4
def rdp.MetaCg(+meta: Mc.Img.Trie, +cg: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> ->
  @+hi:{U32.is_ne(Mv.Disp.id(Mc.Img.trie.find(meta, k)), 0) == True{} : Bool} ->
  {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(meta, k)), Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
    Nat.is_eq(U32.to_nat(Mv.Disp.ar(Mc.Img.trie.find(meta, k))), Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
    U32.is_eq(Mv.Disp.qm(Mc.Img.trie.find(meta, k)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
    U32.is_le(Mv.Disp.ar(Mc.Img.trie.find(meta, k)), 4) == True{} : Bool}

# the image's Ref cells keep their codegen meta (Hp.ImgOK gives RefMetaOk)
def rdp.ImgRm(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Type:
  @+m:Cr.Cir.Cells -> @+h:{Hp.ImgOK(x, m) == True{} : Bool} -> VM.RefMetaOk(x, meta, m)

# room for the codegen's frames at each redex of s0 (the bound tb passes through)
def rdp.FR(+x: Hp.Cx, +s0: A.AS, +kk: Nat, +S: Nat, +cap: Nat) -> Type:
  @+fs:List<&2, A.AF> -> @+q:Bk.Quan -> @+g:Bk.Term -> @+a:Bk.Term ->
  @+et:{A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term} ->
  @-G:Type -> SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap}) ->
  (SS.FRoom(x, [], fs, SS.Bound.fin{kk, S, cap}) -> SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap}) -> G) -> G

def rdp.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      rdp.le_refl(p)

# a Ref cell's field 3 with an id is k's meta
def rdp.f3_eq(+meta: Mc.Img.Trie, +cm: U32, +k: List<&2, Word(8n)>,
  +hm: {SS.V.ref.meta(meta, cm, k) == True{} : Bool},
  +hi: {U32.is_ne(Mv.Disp.id(cm), 0) == True{} : Bool}) -> {cm == Mc.Img.trie.find(meta, k) : U32}:
  ST.st.bool_case_r(U32.is_zero(cm), Unit, Unit{}, {cm == Mc.Img.trie.find(meta, k) : U32},
    _ => hz =>
      +e0 = K.u32.is_zero_t(cm, hz)
      K.bool.ff({cm == Mc.Img.trie.find(meta, k) : U32},
        (%e0 : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hi)),
    _ => hnz =>
      VM.vm.u32_eq_ok(cm, Mc.Img.trie.find(meta, k),
        (%hnz : {_ || U32.is_eq(cm, Mc.Img.trie.find(meta, k)) == True{} : Bool}; hm)))

def rdp.small(+x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta)) ->
  Mv.Disp.Small(x):
  +sd => +L => +rs => +fs => +chs => +cr => +k => +hh => +hr => +hi =>
    +m = Lg.St.cells(sd)
    +cm = Hp.Fd(3n, m, cr)
    +rm = imf(m, rdp.fix_img(x, sd, rdp.h_fix(x, sd, L, rs, fs, chs, hh)))
    +ef = rdp.f3_eq(meta, cm, k, VD.vmd.ref_f3(x, meta, sd, L, rs, fs, chs, cr, k, rm, hh, hr), hi)
    +fm = Mc.Img.trie.find(meta, k)
    +hs = mc(k, (%ef : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hi))
    %Equal.sym(U32, cm, fm, ef) : {U32.is_le(Mv.Disp.ar(_), 4) == True{} : Bool}
    K.bool.and_r(U32.is_eq(Mv.Disp.id(fm), Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
      Nat.is_eq(U32.to_nat(Mv.Disp.ar(fm)), Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
      U32.is_eq(Mv.Disp.qm(fm), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))), U32.is_le(Mv.Disp.ar(fm), 4), hs)

# CallTerm of the redex's arguments is the redex
def rdp.ect(+q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term}) ->
  {SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a))) == Bk.Term.App{q, g, a} : Bk.Term}:
  (%eh : {El.Term.spine(A.Ag.args(rdp.ys(q, g, a)), _) == Bk.Term.App{q, g, a} : Bk.Term};
    rdp.spine(g, [A.Ag{q, El.Quan.live(q), a}]))

# ParamsOk of the redex's arguments, with the arity and mask of the Ref meta
def rdp.params(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cm: U32, +ar: Nat, +qm: U32,
  +hv: {El.Eval.vals(ds, g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}) == True{} : Bool},
  +hcd: {U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm)) == True{} : Bool},
  +hck: {U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm)) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, A.Ag, rdp.ys(q, g, a)), 4n) == True{} : Bool},
  +har: {Nat.is_eq(U32.to_nat(Mv.Disp.ar(cm)), ar) == True{} : Bool},
  +hqm: {U32.is_eq(Mv.Disp.qm(cm), qm) == True{} : Bool}) ->
  {SS.ParamsOk(ds, ar, qm, A.Ag.args(rdp.ys(q, g, a))) == True{} : Bool}:
  +ys = rdp.ys(q, g, a)
  +y1 : List<&2, A.Ag> = [A.Ag{q, El.Quan.live(q), a}]
  +args = A.Ag.args(ys)
  +hb = rdp.bits(ys, hl)
  +hlen0 = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, args), U32.to_nat(rdp.cnt(ys))), rdp.Bits(args, rdp.mask(ys), 0n), hb)
  +hbits0 = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, args), U32.to_nat(rdp.cnt(ys))), rdp.Bits(args, rdp.mask(ys), 0n), hb)
  +ecnt : {rdp.cnt(ys) == Mv.Disp.ar(cm) : U32} =
    Equal.trans(U32, rdp.cnt(ys), Mv.Disp.cd(g, 1), Mv.Disp.ar(cm),
      Equal.sym(U32, Mv.Disp.cd(g, rdp.cnt(y1)), rdp.cnt(ys), rdp.cd_cnt(g, y1)),
      VM.vm.u32_eq_ok(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm), hcd))
  +ear = K.nat.is_eq_ok(U32.to_nat(Mv.Disp.ar(cm)), ar, har)
  +hlen : {Nat.is_eq(List.length(&2, El.Arg, args), ar) == True{} : Bool} =
    %ear : {Nat.is_eq(List.length(&2, El.Arg, args), _) == True{} : Bool}
    %ecnt : {Nat.is_eq(List.length(&2, El.Arg, args), U32.to_nat(_)) == True{} : Bool}
    hlen0
  +emask : {rdp.mask(ys) == qm : U32} =
    Equal.trans(U32, rdp.mask(ys), Mv.Disp.ck(g, rdp.mask(y1)), qm,
      Equal.sym(U32, Mv.Disp.ck(g, rdp.mask(y1)), rdp.mask(ys), rdp.ck_mask(g, y1)),
      Equal.trans(U32, Mv.Disp.ck(g, rdp.mask(y1)), Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), qm,
        Equal.cong(U32, U32, z => Mv.Disp.ck(g, z), rdp.mask(y1), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), rdp.mask1(q, a)),
        Equal.trans(U32, Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm), qm,
          VM.vm.u32_eq_ok(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm), hck),
          VM.vm.u32_eq_ok(Mv.Disp.qm(cm), qm, hqm))))
  +hbits : {rdp.Bits(args, qm, 0n) == True{} : Bool} =
    (%emask : {rdp.Bits(args, _, 0n) == True{} : Bool}; hbits0)
  K.bool.and_i(Nat.is_eq(List.length(&2, El.Arg, args), ar), SS.ArgsMatchMask(ds, args, qm, 0n), hlen,
    rdp.amm(ds, args, qm, 0n, hbits, rdp.lv(ds, q, g, a, hv, ha)))

# from is_zero(v) == False, the status code to_nat(v) is not 0
def rdp.nz_code(+v: U32, +hnz: {U32.is_zero(v) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool}:
  ST.st.bool_case_r(Nat.is_eq(U32.to_nat(v), 0n), Unit, Unit{}, {Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool},
    _ => h0 =>
      K.bool.ff({Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool},
        Equal.trans(Bool, False{}, U32.is_zero(v), True{}, Equal.sym(Bool, U32.is_zero(v), False{}, hnz),
          rdp.u32_to_nat_zero_ok(v, K.nat.is_eq_ok(U32.to_nat(v), 0n, h0)))),
    _ => h1 => h1)

# the call's post, by the status in register 5: 0 is out of memory
def rdp.run.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s0: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +ect: {SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a))) == Bk.Term.App{q, g, a} : Bk.Term},
  +hl: {Nat.is_le(List.length(&2, A.Ag, rdp.ys(q, g, a)), 4n) == True{} : Bool},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +st2: Cr.Cir.State,
  hq: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool} &
    SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, nregs, k, Lg.St.reg(st2, 6n), rdp.callee(sd, nregs),
      A.Ag.args(rdp.ys(q, g, a)), [], Lg.St.reg(sd, Mc.R.sp()), fs, SS.Bound.fin{kk, S, cap}, st2)) ->
  ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), {Nat.is_lt(Lg.Lim(sd), I.Cells.bytes(Hp.Cx.fi(x), cap)) == True{} : Bool},
    Mv.Disp.post.of(U32.to_nat(Lg.St.reg(rdp.after(Lg.St.regs(sd), st2), Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k,
      rdp.after(Lg.St.regs(sd), st2))):
  (+hsf, hpo) = hq
  +v0 = Lg.St.reg(st2, 5n)
  +B = I.Cells.bytes(Hp.Cx.fi(x), cap)
  +callee = rdp.callee(sd, nregs)
  +args = A.Ag.args(rdp.ys(q, g, a))
  +sp0 = Lg.St.reg(sd, Mc.R.sp())
  +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
  +A2 = rdp.after(Lg.St.regs(sd), st2)
  -Gq : Type = Mv.Disp.post.of(U32.to_nat(Lg.St.reg(A2, Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k, A2)
  ST.st.bool_case_r(U32.is_zero(v0),
    SS.DispatchPost.of(U32.to_nat(v0), x, meta, nregs, k, Lg.St.reg(st2, 6n), callee, args, [], sp0, fs, bd, st2), hpo,
    ST.st.With(U32.is_zero(v0), {Nat.is_lt(Lg.Lim(sd), B) == True{} : Bool}, Gq),
    hpo0 => hz =>
      %Equal.sym(Bool, U32.is_zero(v0), True{}, hz) : ST.st.With(_, {Nat.is_lt(Lg.Lim(sd), B) == True{} : Bool}, Gq)
      (%SP.sp.hst_lim(rdp.cregs(sd, nregs), sd) : {Nat.is_lt(_, B) == True{} : Bool};
        (%K.u32.is_zero_t(v0, hz) : SS.DispatchPost.of(U32.to_nat(_), x, meta, nregs, k, Lg.St.reg(st2, 6n), callee, args, [], sp0, fs, bd, st2); hpo0)),
    hpo1 => hnz =>
      %Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) : ST.st.With(_, {Nat.is_lt(Lg.Lim(sd), B) == True{} : Bool}, Gq)
      (%Equal.sym(U32, Lg.St.reg(A2, Mc.R.wok()), v0, rdp.reg_after_wok(Lg.St.regs(sd), st2, hlen)) :
        Mv.Disp.post.of(U32.to_nat(_), x, s0, cap, sd, L, fs, q, g, a, k, A2);
      rdp.post.map(U32.to_nat(v0), x, meta, nregs, s0, kk, S, cap, sd, L, fs, q, g, a, k, st2, mp, rm, hic, hlen,
        ok, et, hfs, ect, hsf, hl, hbl, rdp.nz_code(v0, hnz), hpo1)))

def rdp.run.at(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  +kk: Nat, +S: Nat, +cap: Nat,
  sd: Cr.Cir.State, df: Cr.Cir.Func,
  +hget: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(Mc.FN.cg_dispatch())) == Some{df} : Maybe<&2, Cr.Cir.Func>},
  hspec: SS.DispatchSpec(x, meta, extra, cg, df),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg), hfr: rdp.FR(x, s0, kk, S, cap),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap}),
  +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>, +cr: U32,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  +hr: {Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hdat: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), cr)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mv.Disp.call(), sd, I.Cells.bytes(Hp.Cx.fi(x), cap),
    sd2 => Mv.Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k, sd2), Lg.No):
  match sd df:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on} Cr.Cir.Func{+p, +nregs, +body, +ret, +oom}:
      (+hpn, h1) = hspec
      (+hret, h2) = h1
      (+hoom, F) = h2
      +s : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +ds = Hp.Cx.ds(x)
      +funcs = R.Funcs(extra)
      +app : Bk.Term = Bk.Term.App{q, g, a}
      +ys = rdp.ys(q, g, a)
      +args = A.Ag.args(ys)
      +cm = Hp.Fd(3n, cl, cr)
      +B = I.Cells.bytes(Hp.Cx.fi(x), cap)
      +bd : SS.Bound = SS.Bound.fin{kk, S, cap}
      +sp0 = Lg.St.reg(s, Mc.R.sp())
      +hp5 = K.nat.is_eq_ok(p, 5n, K.bool.and_l(Nat.is_eq(p, 5n), Nat.is_le(7n, nregs), hpn))
      +hn7 = K.bool.and_r(Nat.is_eq(p, 5n), Nat.is_le(7n, nregs), hpn)
      +hfn : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} =
        %hp5 : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{_, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %hret : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{p, nregs, body, _, [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %hoom : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{p, nregs, body, ret, _}} : Maybe<&2, Cr.Cir.Func>}
        hget
      # the facts at the call (Disp.at)
      +hH0 = Hp.H(x, s, L, Mv.Disp.rts(s, ys, 0n), fs, [])
      +c2 = U32.is_eq(Lg.St.reg(s, Mc.R.t1()), Mv.Disp.id(cm))
      +c3 = U32.is_ne(Mv.Disp.id(cm), 0)
      +c4 = U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm))
      +c5 = U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm))
      +c6 = Nat.is_le(List.length(&2, A.Ag, ys), 4n)
      +d5 = K.bool.and_l(hH0 && c2 && c3 && c4 && c5, c6, hdat)
      +hl = K.bool.and_r(hH0 && c2 && c3 && c4 && c5, c6, hdat)
      +d4 = K.bool.and_l(hH0 && c2 && c3 && c4, c5, d5)
      +hck = K.bool.and_r(hH0 && c2 && c3 && c4, c5, d5)
      +d3 = K.bool.and_l(hH0 && c2 && c3, c4, d4)
      +hcd = K.bool.and_r(hH0 && c2 && c3, c4, d4)
      +d2 = K.bool.and_l(hH0 && c2, c3, d3)
      +hid = K.bool.and_r(hH0 && c2, c3, d3)
      +hH = K.bool.and_l(hH0, c2, d2)
      +ht1 = K.bool.and_r(hH0, c2, d2)
      # heap and image facts
      +hfx = rdp.h_fix(x, s, L, Mv.Disp.rts(s, ys, 0n), fs, [], hH)
      +himg = rdp.fix_img(x, s, hfx)
      +rm = imf(cl, himg)
      +hic = rdp.img_cg(x, cl, himg)
      +hsd = K.nat.is_eq_ok(Lg.St.nregs(s), Mc.Mach.regs(), rdp.fix_nregs(x, s, hfx))
      # the meta of the Ref cell
      +fm = Mc.Img.trie.find(meta, k)
      +fc = Mc.Img.trie.find(cg, k)
      +ef = rdp.f3_eq(meta, cm, k, VD.vmd.ref_f3(x, meta, s, L, Mv.Disp.rts(s, ys, 0n), fs, [], cr, k, rm, hH, hr), hid)
      +efs = Equal.sym(U32, cm, fm, ef)
      +ar = Cg.Cg.info.arity(fc)
      +qmk = Cg.Cg.info.qmask(fc)
      +mA = U32.is_eq(Mv.Disp.id(fm), Cg.Cg.info.id(fc))
      +mB = Nat.is_eq(U32.to_nat(Mv.Disp.ar(fm)), ar)
      +mC = U32.is_eq(Mv.Disp.qm(fm), qmk)
      +mD = U32.is_le(Mv.Disp.ar(fm), 4)
      +hs = mc(k, (%ef : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hid))
      +hABC = K.bool.and_l(mA && mB && mC, mD, hs)
      +hAB = K.bool.and_l(mA && mB, mC, hABC)
      +hA : {U32.is_eq(Mv.Disp.id(cm), Cg.Cg.info.id(fc)) == True{} : Bool} = (%efs : {U32.is_eq(Mv.Disp.id(_), Cg.Cg.info.id(fc)) == True{} : Bool}; K.bool.and_l(mA, mB, hAB))
      +hB : {Nat.is_eq(U32.to_nat(Mv.Disp.ar(cm)), ar) == True{} : Bool} = (%efs : {Nat.is_eq(U32.to_nat(Mv.Disp.ar(_)), ar) == True{} : Bool}; K.bool.and_r(mA, mB, hAB))
      +hC : {U32.is_eq(Mv.Disp.qm(cm), qmk) == True{} : Bool} = (%efs : {U32.is_eq(Mv.Disp.qm(_), qmk) == True{} : Bool}; K.bool.and_r(mA && mB, mC, hABC))
      +cid = Mv.Disp.id(cm)
      +callee = rdp.callee(s, nregs)
      +P1 = U32.is_ne(cid, 0)
      +P2 = U32.is_eq(cid, Cg.Cg.info.id(fc))
      +P3 = Nat.is_eq(ar, ar)
      +P4 = U32.is_eq(qmk, qmk)
      +P5 = U32.is_eq(Lg.St.reg(callee, 0n), cid)
      +P6 = SS.ParamsOk(ds, ar, qmk, args)
      +hpre = K.bool.and_i(P1 && P2 && P3 && P4 && P5, P6,
        K.bool.and_i(P1 && P2 && P3 && P4, P5,
          K.bool.and_i(P1 && P2 && P3, P4,
            K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hid, hA), K.nat.is_eq_refl(ar)),
            VM.vm.u32_eq_refl(qmk)),
          ht1),
        rdp.params(ds, q, g, a, cm, ar, qmk, hv, ha, hcd, hck, hl, hB, hC))
      # CgH at the callee's first state
      +cregs = rdp.cregs(s, nregs)
      +h5 : {Nat.is_le(5n, nregs) == True{} : Bool} = ST.st.nat_le_trans(5n, 7n, nregs, {==}, hn7)
      +elen = ST.st.cal_regs_len(rdp.vals(s), 5n, nregs, {==}, h5)
      +hn : {Nat.is_le(nregs, List.length(&2, U32, cregs)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, cregs), nregs, elen) : {Nat.is_le(nregs, _) == True{} : Bool}; rdp.le_refl(nregs))
      +hto = VD.vmd.cgh.to_ss(x, meta, nregs, s, cregs, L, Mv.Disp.rts(s, ys, 0n), fs, [], rm, hn, hH)
      +erts = rdp.rts(s, nregs, ys, hl)
      +prts = List.append(&2, Hp.Rt, SS.ParamRts.go(callee, args, 1n), [])
      +hcgh : {SS.CgH(x, meta, nregs, callee, L, prts, sp0, fs, []) == True{} : Bool} =
        (%Equal.sym(List<&2, Hp.Rt>, prts, Mv.Disp.rts(s, ys, 0n), erts) : {SS.CgH(x, meta, nregs, callee, L, _, sp0, fs, []) == True{} : Bool}; hto)
      # the call term's bound
      +hP6 = rdp.params(ds, q, g, a, cm, ar, qmk, hv, ha, hcd, hck, hl, hB, hC)
      hbl = rdp.bail_at(ds, q, g, a, fs, k, eh,
        bo(k, ys, A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, (%ef : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hid), hP6))
      +ect = rdp.ect(q, g, a, k, eh)
      hfr(fs, q, g, a, et, Lg.Tot.with(funcs, Mv.Disp.call(), s, B, sd2 => Mv.Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, s, L, fs, q, g, a, k, sd2), Lg.No), tb, hfrm => tb0 =>
        tb1 : SS.TermBound(ds, A.AF.plugs(fs, app), bd) = (%et : SS.TermBound(ds, _, bd); tb0)
        tb2 : SS.TermBound(ds, app, bd) = SR.sr.tb.plugs(ds, fs, app, kk, S, cap, hfs, tb1)
        tb3 : SS.TermBound(ds, SS.CallTerm(k, args), bd) = (%Equal.sym(Bk.Term, SS.CallTerm(k, args), app, ect) : SS.TermBound(ds, _, bd); tb2)
        exec = F(callee, L, k, cid, ar, qmk, args, [], sp0, fs, bd, hpre, hcgh, tb3, hfrm)
        rdp.call(funcs, s, B,
          sd2 => Mv.Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, s, L, fs, q, g, a, k, sd2),
          nregs, body,
          st2 => {SS.SameFixed(callee, st2) && I.ImgOK.agree(x, Lg.St.cells(callee), Lg.St.cells(st2)) == True{} : Bool} &
            SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, nregs, k, Lg.St.reg(st2, 6n), callee, args, [], sp0, fs, bd, st2),
          hfn, hn7, hsd, exec,
          +st2 => hq => rdp.run.post(x, meta, nregs, s0, kk, S, cap, s, L, fs, q, g, a, k, mp, rm, hic, hsd, ok, et, hfs, ect, hl, hbl, st2, hq)))

def rdp.run(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  +kk: Nat, +S: Nat, +cap: Nat,
  hd: SS.DispatchOk(x, meta, extra, cg),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg), hfr: rdp.FR(x, s0, kk, S, cap),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap})) -> Mv.Disp.Run(extra, x, s0, cap):
  (+df, hdp) = hd
  (+hget, hspec) = hdp
  +sd => +L => +fs => +q => +g => +a => +k => +cr => +et => _ => +eh => +hfs => +hv => +ha => +hr => +hdat =>
    rdp.run.at(extra, x, meta, cg, s0, kk, S, cap, sd, df, hget, hspec, mp, mc, imf, bo, hfr, ok, tb, L, fs, q, g, a, k, cr, et, eh, hfs, hv, ha, hr, hdat)

# THEOREM: the codegen's dispatch contract gives the VM round's dispatch premise
def rdp.disp(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  +kk: Nat, +S: Nat, +cap: Nat,
  hd: SS.DispatchOk(x, meta, extra, cg),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg), hfr: rdp.FR(x, s0, kk, S, cap),
  mc1: rdp.MetaCg(meta, cg), imf1: rdp.ImgRm(x, meta),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap})) -> Mv.Dispatch(extra, x, s0, cap):
  (rdp.small(x, meta, cg, mc1, imf1), rdp.run(extra, x, meta, cg, s0, kk, S, cap, hd, mp, mc, imf, bo, hfr, ok, tb))

# =============================================================================
# 6. On the codegen's book (runs_as_eval's cg.round.disp)
# =============================================================================

# OPEN (image, from SIC.static): the static facts of the book's image
def rdp.st.mp(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) -> VM.MetaPrimOk(I.Cx.of(ds, k, first), Img.SI.meta(ds)):
  Img.si.metaprim.ok(ds, k, first)

def rdp.st.mc(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) -> rdp.MetaCg(Img.SI.meta(ds), SL.sl.cg(ds)):
  SIC.SIC.mc(ds)

def rdp.st.imf(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  rdp.ImgRm(I.Cx.of(ds, k, first), Img.SI.meta(ds)):
  SIC.SIC.imf(p, ds, i, m, k, len, pg, lim, first, rd, small, hs)

# OPEN (static, codegen): the BAILOUT fact of every compiled def (Cg.sig.go
# and Cg.tree against A.AM.walk)
def rdp.st.bail(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) -> rdp.BailOk(ds, Img.SI.meta(ds), SL.sl.cg(ds)):
  ?TODO

# the room of the frames at a redex; the bound is copied, one copy for each
def rdp.st.fr.go(+x: Hp.Cx, +s0: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +hpk: {Nat.is_le(Me.Peak(Hp.Cx.ds(x), 6144n, S), cap) == True{} : Bool},
  +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  -G: Type, tb: SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap}),
  f: SS.FRoom(x, [], fs, SS.Bound.fin{kk, S, cap}) -> SS.TermBound(Hp.Cx.ds(x), A.AS.term(s0), SS.Bound.fin{kk, S, cap}) -> G) -> G:
  (+n, r) = tb
  (+u, h0) = r
  +h : {Nat.is_le(n, kk) && SS.Eval.peak(Hp.Cx.ds(x), n, A.AS.term(s0), u, S) && El.Eval.vals(Hp.Cx.ds(x), u, False{}) == True{} : Bool} = h0
  tbp : SS.TermBound(Hp.Cx.ds(x), A.AF.plugs(fs, Bk.Term.App{q, g, a}), SS.Bound.fin{kk, S, cap}) = (%et : SS.TermBound(Hp.Cx.ds(x), _, SS.Bound.fin{kk, S, cap}); (n, (u, h)))
  +hF = MR.mr.frs.disp(Hp.Cx.ds(x), fs, q, g, a, kk, S, cap, tbp)
  f(MR.mr.froom.disp(x, fs, kk, S, cap, hpk, hF), (n, (u, h)))

# the room of the frames at a redex (memroom's mr.froom.disp and mr.frs.disp)
def rdp.st.fr(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +s: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +hpk: {Nat.is_le(Me.Peak(ds, 6144n, S), cap) == True{} : Bool}) ->
  rdp.FR(I.Cx.of(ds, k, first), s, kk, S, cap):
  +fs => +q => +g => +a => +et => G => tb => f =>
    rdp.st.fr.go(I.Cx.of(ds, k, first), s, kk, S, cap, hpk, fs, q, g, a, et, G, tb, f)

# cg.round.disp, with its premises
def rdp.round_disp(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool},
  hd: SS.DispatchOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.extra(ds), SL.sl.cg(ds)),
  +s: A.AS, +kk: Nat, +S: Nat, +cap: Nat,
  +ok: {A.AS.ok0(ds, s) == True{} : Bool},
  tb: SS.TermBound(ds, A.AS.term(s), SS.Bound.fin{kk, S, cap}),
  +hpk: {Nat.is_le(Me.Peak(ds, 6144n, S), cap) == True{} : Bool}
) -> Mv.Dispatch(SL.sl.extra(ds), I.Cx.of(ds, k, first), s, cap):
  rdp.disp(SL.sl.extra(ds), I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.cg(ds), s, kk, S, cap, hd,
    rdp.st.mp(p, ds, k, first, rd, small), rdp.st.mc(p, ds, rd, small),
    rdp.st.imf(p, ds, i, m, k, len, pg, lim, first, rd, small, hs), rdp.st.bail(p, ds, rd, small),
    rdp.st.fr(ds, k, first, s, kk, S, cap, hpk),
    rdp.st.mc(p, ds, rd, small), rdp.st.imf(p, ds, i, m, k, len, pg, lim, first, rd, small, hs), ok, tb)

# =============================================================================
# 7. The dispatch at any fuel (Bound.any): RA.ra.DispatchA
# =============================================================================

def rdp.hk_any(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, sd: Cr.Cir.State, st2: Cr.Cir.State, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +hsf: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st2, L2, rs, Lg.St.reg(sd, Mc.R.sp()), fs, []) == True{} : Bool},
  +hmo: {SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, SS.Bound.any{}) == True{} : Bool}) ->
  {Hp.H(x, rdp.after(Lg.St.regs(sd), st2), L2, rs, fs, []) &&
    RA.ra.keep(x, sd, rdp.after(Lg.St.regs(sd), st2)) == True{} : Bool}:
  match sd st2:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}
         Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
      +s0d : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +s2 : Cr.Cir.State = Cr.Cir.State{rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2}
      +cal = rdp.callee(s0d, nregs)
      +A2 = rdp.after(rg, s2)
      +hic2 = rdp.se.g.ic(x, meta, cal, s2, rm, hic, hsf)
      +hsp : {List.get(&2, U32, rdp.r2(rg, s2), Mc.R.sp()) == Some{Lg.St.reg(s0d, Mc.R.sp())} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, rdp.r2(rg, s2), Mc.R.sp()), List.get(&2, U32, rg, Mc.R.sp()),
          Some{Lg.St.reg(s0d, Mc.R.sp())}, rdp.get_after_sp(rg, s2, hlen),
          ST.st.reg_some(s0d, Mc.R.sp(), rdp.len55(rg, hlen, Mc.R.sp(), {==})))
      +hH = VD.vmd.cgh.of_ss(x, meta, nregs, s2, rdp.r2(rg, s2), L2, rs, Lg.St.reg(s0d, Mc.R.sp()), fs, [], mp, hic2,
        rdp.r2_len(rg, s2, hlen), hsp, hcg)
      +sfx = SS.SameFixed(cal, s2)
      +agr = I.ImgOK.agree(x, Lg.St.cells(cal), Lg.St.cells(s2))
      +hkept = rdp.kept2(rg, s2)
      +same : {R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) == True{} : Bool} =
        %Equal.sym(Bool, Lg.Regs.kept(rg, rdp.r2(rg, s2), [Mc.R.wok(), Mc.R.n()], 0n), True{}, hkept) :
          {_ && U32.is_eq(Lg.St.limit(A2), Lg.St.limit(s0d)) &&
            Sd.Name.is_eq(Lg.St.input(A2), Lg.St.input(s0d)) && U32.is_eq(Lg.St.first(A2), Lg.St.first(s0d)) &&
            U32.is_eq(Lg.St.image(A2), Lg.St.image(s0d)) && U32.is_eq(Lg.St.outn(A2), Lg.St.outn(s0d)) &&
            Sd.Name.is_eq(Lg.St.out(A2), Lg.St.out(s0d)) == True{} : Bool}
        K.bool.and_l(sfx, agr, hsf)
      +hag = K.bool.and_r(sfx, agr, hsf)
      +stt = Nat.is_le(R.Stat(A2), R.Stat(s0d))
      +hkeep = K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]) && agr, stt,
        K.bool.and_i(R.Same(s0d, A2, [Mc.R.wok(), Mc.R.n()]), agr, same, hag), hmo)
      K.bool.and_i(Hp.H(x, A2, L2, rs, fs, []), RA.ra.keep(x, s0d, A2), hH, hkeep)

def rdp.code2.or_any(+ds: List<&2, Bk.Def>, +s0: A.AS, +fs: List<&2, A.AF>, +app: Bk.Term, +u: Bk.Term, +ct: Bk.Term,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, app) : Bk.Term},
  +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +ect: {ct == app : Bk.Term},
  +hcan: {C.Canon.term(u, 0n) == u : Bk.Term},
  hor: Or(Pr.Steps(ds, ct, u), SS.Eval.stuck(ds, ct) & SS.Eval.stuck(ds, u))) ->
  Or(A.AO.ok_multi(ds, s0, A.AO.next{A.AS{False{}, u, fs}}),
    Mv.Stuck(ds, A.AS.term(s0)) & Mv.Stuck(ds, A.AS.term(A.AS{False{}, u, fs}))):
  match hor:
    case Inl{hs}:
      Inl{rdp.multi_f(ds, s0, fs, app, u, et, ok, hfs,
        (%ect : Pr.Steps(ds, _, u); hs), hcan)}
    case Inr{hss}:
      (h_ct, h_u) = hss
      Inr{((%Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et) : Mv.Stuck(ds, _);
          rdp.stuck_plugs(ds, fs, app, hfs, (%ect : SS.Eval.stuck(ds, _); h_ct))),
        rdp.stuck_plugs(ds, fs, u, hfs, h_u))}

def rdp.post.map_any(code: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s0: A.AS,
  +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +k: List<&2, Word(8n)>, +st2: Cr.Cir.State,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +ect: {SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a))) == Bk.Term.App{q, g, a} : Bk.Term},
  +hsf: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, A.Ag, rdp.ys(q, g, a)), 4n) == True{} : Bool},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +hnz: {Nat.is_eq(code, 0n) == False{} : Bool},
  hpo: SS.DispatchPost.of(code, x, meta, nregs, k, Lg.St.reg(st2, 6n), rdp.callee(sd, nregs), A.Ag.args(rdp.ys(q, g, a)), [],
    Lg.St.reg(sd, Mc.R.sp()), fs, SS.Bound.any{}, st2)
) -> RA.ra.post.of(code, x, s0, sd, L, fs, q, g, a, k, rdp.after(Lg.St.regs(sd), st2)):
  match code:
    case 0n:
      K.bool.ff(Empty, Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, hnz))
    case 1n+c1:
      match c1:
        case 0n:
          (+L2, h1) = hpo
          (+v, h2) = h1
          (+hb, hs) = h2
          +ds = Hp.Cx.ds(x)
          +app : Bk.Term = Bk.Term.App{q, g, a}
          +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
          +A2 = rdp.after(Lg.St.regs(sd), st2)
          +bd : SS.Bound = SS.Bound.any{}
          +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
          +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
          +cgv = SS.CgH(x, meta, nregs, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, v}], Lg.St.reg(sd, Mc.R.sp()), fs, [])
          +vv = El.Eval.vals(ds, v, False{})
          +mo = SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, bd)
          +hcv = K.bool.and_l(cgv && vv, mo, hb)
          +hk0 = rdp.hk_any(x, meta, nregs, sd, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, v}], fs, mp, rm, hic, hlen, hsf,
            K.bool.and_l(cgv, vv, hcv), K.bool.and_r(cgv && vv, mo, hb))
          +hk : {Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, v}], fs, []) && RA.ra.keep(x, sd, A2) == True{} : Bool} =
            (%eret : {Hp.H(x, A2, L2, [Hp.Rt{_, 0n, v}], fs, []) && RA.ra.keep(x, sd, A2) == True{} : Bool}; hk0)
          +hcan = rdp.canon_root(x, A2, L2, Lg.St.reg(A2, Mc.R.n()), v, fs, [],
            K.bool.and_l(Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, v}], fs, []), RA.ra.keep(x, sd, A2), hk))
          hst : Pr.Steps(ds, app, v) = (%ect : Pr.Steps(ds, _, v); hs)
          (L2, (v, (hk, PP.pp.multi(ds, s0, fs, app, v, et, ok, hfs, hst, K.bool.and_r(cgv, vv, hcv), hcan))))
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, h1) = hpo
              (+u, h2) = h1
              (+hb, hor) = h2
              +ds = Hp.Cx.ds(x)
              +app : Bk.Term = Bk.Term.App{q, g, a}
              +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
              +A2 = rdp.after(Lg.St.regs(sd), st2)
              +bd : SS.Bound = SS.Bound.any{}
              +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
              +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
              +cgu = SS.CgH(x, meta, nregs, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, u}], Lg.St.reg(sd, Mc.R.sp()), fs, [])
              +mo = SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, bd)
              +hk0 = rdp.hk_any(x, meta, nregs, sd, st2, L2, [Hp.Rt{Lg.St.reg(st2, 6n), 0n, u}], fs, mp, rm, hic, hlen, hsf,
                K.bool.and_l(cgu, mo, hb), K.bool.and_r(cgu, mo, hb))
              +hk : {Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, u}], fs, []) && RA.ra.keep(x, sd, A2) == True{} : Bool} =
                (%eret : {Hp.H(x, A2, L2, [Hp.Rt{_, 0n, u}], fs, []) && RA.ra.keep(x, sd, A2) == True{} : Bool}; hk0)
              +hcan = rdp.canon_root(x, A2, L2, Lg.St.reg(A2, Mc.R.n()), u, fs, [],
                K.bool.and_l(Hp.H(x, A2, L2, [Hp.Rt{Lg.St.reg(A2, Mc.R.n()), 0n, u}], fs, []), RA.ra.keep(x, sd, A2), hk))
              (L2, (u, (hk,
                rdp.code2.or_any(ds, s0, fs, app, u, ct, et, ok, hfs, ect, hcan, hor))))
            case 1n+c3:
              match c3:
                case 0n:
                  (_, h1) = hpo
                  (_, hst) = h1
                  +ds = Hp.Cx.ds(x)
                  +app : Bk.Term = Bk.Term.App{q, g, a}
                  +ct = SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a)))
                  +A2 = rdp.after(Lg.St.regs(sd), st2)
                  +bd : SS.Bound = SS.Bound.any{}
                  +eret = Equal.sym(U32, Lg.St.reg(A2, Mc.R.n()), Lg.St.reg(st2, 6n), rdp.reg_after_n(Lg.St.regs(sd), st2, hlen))
                  +ets = Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, app), et)
                  rdp.halt2(ds, s0, ok, (%ets : Mv.Stuck(ds, _); rdp.stuck_plugs(ds, fs, app, hfs, (%ect : SS.Eval.stuck(ds, _); hst))))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb0) = hpo
                      +hb : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts.go(rdp.callee(sd, nregs), A.Ag.args(rdp.ys(q, g, a)), 1n), []), Lg.St.reg(sd, Mc.R.sp()), fs, []) &&
                        SS.MemOk(x, rdp.callee(sd, nregs), st2, L2, SS.Bound.any{}) == True{} : Bool} = hb0
                      +ys = rdp.ys(q, g, a)
                      +A2 = rdp.after(Lg.St.regs(sd), st2)
                      +bd : SS.Bound = SS.Bound.any{}
                      +callee = rdp.callee(sd, nregs)
                      +prts = List.append(&2, Hp.Rt, SS.ParamRts.go(callee, A.Ag.args(ys), 1n), [])
                      +rs = Mv.Disp.rts(sd, ys, 0n)
                      +sp0 = Lg.St.reg(sd, Mc.R.sp())
                      +cg4 = SS.CgH(x, meta, nregs, st2, L2, prts, sp0, fs, [])
                      +mo = SS.MemOk(x, callee, st2, L2, bd)
                      +hcg : {SS.CgH(x, meta, nregs, st2, L2, rs, sp0, fs, []) == True{} : Bool} =
                        (%rdp.rts(sd, nregs, ys, hl) : {SS.CgH(x, meta, nregs, st2, L2, _, sp0, fs, []) == True{} : Bool}; K.bool.and_l(cg4, mo, hb))
                      +hk0 = rdp.hk_any(x, meta, nregs, sd, st2, L2, rs, fs, mp, rm, hic, hlen, hsf, hcg, K.bool.and_r(cg4, mo, hb))
                      (L2, (hk0, hbl))
                    case 1n+c5:
                      Empty.absurd(RA.ra.post.of(1n+1n+1n+1n+1n+c5, x, s0, sd, L, fs, q, g, a, k, rdp.after(Lg.St.regs(sd), st2)), hpo)

# Disp.call's return at one fuel: the callee's end gives ra.Safe
def rdp.done_any(o: Cr.Cir.Out, +sregs: List<&2, U32>, +s_cal: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  -Qb: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hlen: {List.length(&2, U32, sregs) == Mc.Mach.regs() : Nat},
  +hn_cal: {Nat.is_le(7n, Lg.St.nregs(s_cal)) == True{} : Bool},
  hfr: LgP.lg.out.st(o, st2 => LgP.lg.Frame(s_cal, st2, ws, no_em)),
  ho: SS.Safe.ok(o, Qb),
  hpost: @+st2:Cr.Cir.State -> Qb(st2) -> ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), Unit, Q(rdp.after(sregs, st2)))
) -> RA.ra.Safe(Cr.Cir.exec.call.done(o, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0], sregs, [Mc.R.wok(), Mc.R.n()], True{}), Q, Lg.No):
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
        RA.ra.Safe(_, Q, Lg.No)
      ST.st.bool_case_r(U32.is_zero(v0),
        ST.st.With(U32.is_zero(v0), Unit, Q(rdp.after(sregs, st2))), hpost(st2, ho),
        RA.ra.Safe(Cr.Cir.exec.call.oom_check(U32.is_zero(v0), rdp.after(sregs, st2)), Q, Lg.No),
        hw => hz =>
          (%Equal.sym(Bool, U32.is_zero(v0), True{}, hz) :
            RA.ra.Safe(Cr.Cir.exec.call.oom_check(_, rdp.after(sregs, st2)), Q, Lg.No); Unit{}),
        hw => hnz =>
          (%Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) :
            RA.ra.Safe(Cr.Cir.exec.call.oom_check(_, rdp.after(sregs, st2)), Q, Lg.No);
          (%hnz : ST.st.With(_, Unit, Q(rdp.after(sregs, st2))); hw)))
    case Cr.Cir.Out.out_of_memory{}:
      (%Equal.sym(Nat, List.length(&2, U32, sregs), Mc.Mach.regs(), hlen) :
        RA.ra.Safe(Cr.Cir.exec.call.oom_ok(True{} && Nat.is_eq(2n, 2n) && Cr.Cir.call.is_oom_vals(True{}, [0, 0]) &&
          Cr.Cir.regs.all_in(_, [Mc.R.wok(), Mc.R.n()])), Q, Lg.No); Unit{})
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{+c, +st2}:
      Empty.absurd(RA.ra.Safe(Cr.Cir.Out.trap{}, Q, Lg.No), ho)
    case Cr.Cir.Out.br{+c, +st2}:
      Empty.absurd(RA.ra.Safe(Cr.Cir.Out.trap{}, Q, Lg.No), ho)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(RA.ra.Safe(Cr.Cir.Out.trap{}, Q, Lg.No), ho)

# Disp.call at one fuel
def rdp.call_any.at(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, sd: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +nregs: Nat, +body: Cr.Cir.Stmt, -Qb: Cr.Cir.State -> Type,
  +hfn: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) ==
    Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +hn7: {Nat.is_le(7n, nregs) == True{} : Bool},
  +hsd: {Lg.St.nregs(sd) == Mc.Mach.regs() : Nat},
  tbody: @+fu:Nat -> SS.Safe.ok(Cr.Cir.exec.go(fu, funcs, True{}, body, rdp.callee(sd, nregs)), Qb),
  hpost: @+st2:Cr.Cir.State -> Qb(st2) ->
    ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), Unit, Q(rdp.after(Lg.St.regs(sd), st2)))
) -> RA.ra.Safe(Cr.Cir.exec.go(f, funcs, False{}, Mv.Disp.call(), sd), Q, Lg.No):
  match f sd:
    case 0n Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Unit{}
    case 1n+fp Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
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
      %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())),
        Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}}, hfn) :
        RA.ra.Safe(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(False{}, [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())], s0),
          [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q, Lg.No)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(False{}, [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())], s0),
        Some{vals}, heval) :
        RA.ra.Safe(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}}, _,
          [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q, Lg.No)
      %Equal.sym(Bool, Nat.is_le(5n, nregs), True{}, h5) :
        RA.ra.Safe(Cr.Cir.exec.call.run(True{} && _ && True{}, 5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0], vals,
          [Mc.R.wok(), Mc.R.n()], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q, Lg.No)
      rdp.done_any(Cr.Cir.exec.go(fp, funcs, True{}, body, s_cal), regs, s_cal,
        Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || True{}, Qb, Q, hsd, hn_cal,
        LgP.lg.frame.go(fp, funcs, True{}, body, s_cal), tbody(fp), hpost)

def rdp.call_any(+funcs: List<&2, Cr.Cir.Func>, sd: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +nregs: Nat, +body: Cr.Cir.Stmt, -Qb: Cr.Cir.State -> Type,
  +hfn: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) ==
    Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +hn7: {Nat.is_le(7n, nregs) == True{} : Bool},
  +hsd: {Lg.St.nregs(sd) == Mc.Mach.regs() : Nat},
  tbody: @+fu:Nat -> SS.Safe.ok(Cr.Cir.exec.go(fu, funcs, True{}, body, rdp.callee(sd, nregs)), Qb),
  hpost: @+st2:Cr.Cir.State -> Qb(st2) ->
    ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), Unit, Q(rdp.after(Lg.St.regs(sd), st2)))
) -> RA.ra.PF(funcs, False{}, Mv.Disp.call(), sd, Q, Lg.No):
  +f => rdp.call_any.at(f, funcs, sd, Q, nregs, body, Qb, hfn, hn7, hsd, tbody, hpost)

def rdp.run.post_any(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s0: A.AS,
  +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>,
  mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(sd)) == True{} : Bool},
  +hlen: {List.length(&2, U32, Lg.St.regs(sd)) == Mc.Mach.regs() : Nat},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +ect: {SS.CallTerm(k, A.Ag.args(rdp.ys(q, g, a))) == Bk.Term.App{q, g, a} : Bk.Term},
  +hl: {Nat.is_le(List.length(&2, A.Ag, rdp.ys(q, g, a)), 4n) == True{} : Bool},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(rdp.ys(q, g, a)), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +st2: Cr.Cir.State,
  hq: {SS.SameFixed(rdp.callee(sd, nregs), st2) && I.ImgOK.agree(x, Lg.St.cells(rdp.callee(sd, nregs)), Lg.St.cells(st2)) == True{} : Bool} &
    SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, nregs, k, Lg.St.reg(st2, 6n), rdp.callee(sd, nregs),
      A.Ag.args(rdp.ys(q, g, a)), [], Lg.St.reg(sd, Mc.R.sp()), fs, SS.Bound.any{}, st2)) ->
  ST.st.With(U32.is_zero(Lg.St.reg(st2, 5n)), Unit,
    RA.ra.post.of(U32.to_nat(Lg.St.reg(rdp.after(Lg.St.regs(sd), st2), Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k,
      rdp.after(Lg.St.regs(sd), st2))):
  (+hsf, hpo) = hq
  +v0 = Lg.St.reg(st2, 5n)
  +callee = rdp.callee(sd, nregs)
  +args = A.Ag.args(rdp.ys(q, g, a))
  +sp0 = Lg.St.reg(sd, Mc.R.sp())
  +bd : SS.Bound = SS.Bound.any{}
  +A2 = rdp.after(Lg.St.regs(sd), st2)
  -Gq : Type = RA.ra.post.of(U32.to_nat(Lg.St.reg(A2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, A2)
  ST.st.bool_case_r(U32.is_zero(v0),
    SS.DispatchPost.of(U32.to_nat(v0), x, meta, nregs, k, Lg.St.reg(st2, 6n), callee, args, [], sp0, fs, bd, st2), hpo,
    ST.st.With(U32.is_zero(v0), Unit, Gq),
    hpo0 => hz =>
      (%Equal.sym(Bool, U32.is_zero(v0), True{}, hz) : ST.st.With(_, Unit, Gq); Unit{}),
    hpo1 => hnz =>
      (%Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) : ST.st.With(_, Unit, Gq);
      (%Equal.sym(U32, Lg.St.reg(A2, Mc.R.wok()), v0, rdp.reg_after_wok(Lg.St.regs(sd), st2, hlen)) :
        RA.ra.post.of(U32.to_nat(_), x, s0, sd, L, fs, q, g, a, k, A2);
      rdp.post.map_any(U32.to_nat(v0), x, meta, nregs, s0, sd, L, fs, q, g, a, k, st2, mp, rm, hic, hlen,
        ok, et, hfs, ect, hsf, hl, hbl, rdp.nz_code(v0, hnz), hpo1))))

def rdp.run.at_any(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  sd: Cr.Cir.State, df: Cr.Cir.Func,
  +hget: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(Mc.FN.cg_dispatch())) == Some{df} : Maybe<&2, Cr.Cir.Func>},
  hspec: SS.DispatchSpec(x, meta, extra, cg, df),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>, +cr: U32,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  +hr: {Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hdat: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), cr)) == True{} : Bool}) ->
  RA.ra.PF(R.Funcs(extra), False{}, Mv.Disp.call(), sd,
    sd2 => RA.ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2), Lg.No):
  match sd df:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on} Cr.Cir.Func{+p, +nregs, +body, +ret, +oom}:
      (+hpn, h1) = hspec
      (+hret, h2) = h1
      (+hoom, F) = h2
      +s : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +ds = Hp.Cx.ds(x)
      +funcs = R.Funcs(extra)
      +app : Bk.Term = Bk.Term.App{q, g, a}
      +ys = rdp.ys(q, g, a)
      +args = A.Ag.args(ys)
      +cm = Hp.Fd(3n, cl, cr)
      +bd : SS.Bound = SS.Bound.any{}
      +sp0 = Lg.St.reg(s, Mc.R.sp())
      +hp5 = K.nat.is_eq_ok(p, 5n, K.bool.and_l(Nat.is_eq(p, 5n), Nat.is_le(7n, nregs), hpn))
      +hn7 = K.bool.and_r(Nat.is_eq(p, 5n), Nat.is_le(7n, nregs), hpn)
      +hfn : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{5n, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} =
        %hp5 : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{_, nregs, body, [Mc.M.g(5n), Mc.M.g(6n)], [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %hret : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{p, nregs, body, _, [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %hoom : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(Mc.FN.cg_dispatch())) == Some{Cr.Cir.Func{p, nregs, body, ret, _}} : Maybe<&2, Cr.Cir.Func>}
        hget
      # the facts at the call (Disp.at)
      +hH0 = Hp.H(x, s, L, Mv.Disp.rts(s, ys, 0n), fs, [])
      +c2 = U32.is_eq(Lg.St.reg(s, Mc.R.t1()), Mv.Disp.id(cm))
      +c3 = U32.is_ne(Mv.Disp.id(cm), 0)
      +c4 = U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm))
      +c5 = U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm))
      +c6 = Nat.is_le(List.length(&2, A.Ag, ys), 4n)
      +d5 = K.bool.and_l(hH0 && c2 && c3 && c4 && c5, c6, hdat)
      +hl = K.bool.and_r(hH0 && c2 && c3 && c4 && c5, c6, hdat)
      +d4 = K.bool.and_l(hH0 && c2 && c3 && c4, c5, d5)
      +hck = K.bool.and_r(hH0 && c2 && c3 && c4, c5, d5)
      +d3 = K.bool.and_l(hH0 && c2 && c3, c4, d4)
      +hcd = K.bool.and_r(hH0 && c2 && c3, c4, d4)
      +d2 = K.bool.and_l(hH0 && c2, c3, d3)
      +hid = K.bool.and_r(hH0 && c2, c3, d3)
      +hH = K.bool.and_l(hH0, c2, d2)
      +ht1 = K.bool.and_r(hH0, c2, d2)
      # heap and image facts
      +hfx = rdp.h_fix(x, s, L, Mv.Disp.rts(s, ys, 0n), fs, [], hH)
      +himg = rdp.fix_img(x, s, hfx)
      +rm = imf(cl, himg)
      +hic = rdp.img_cg(x, cl, himg)
      +hsd = K.nat.is_eq_ok(Lg.St.nregs(s), Mc.Mach.regs(), rdp.fix_nregs(x, s, hfx))
      # the meta of the Ref cell
      +fm = Mc.Img.trie.find(meta, k)
      +fc = Mc.Img.trie.find(cg, k)
      +ef = rdp.f3_eq(meta, cm, k, VD.vmd.ref_f3(x, meta, s, L, Mv.Disp.rts(s, ys, 0n), fs, [], cr, k, rm, hH, hr), hid)
      +efs = Equal.sym(U32, cm, fm, ef)
      +ar = Cg.Cg.info.arity(fc)
      +qmk = Cg.Cg.info.qmask(fc)
      +mA = U32.is_eq(Mv.Disp.id(fm), Cg.Cg.info.id(fc))
      +mB = Nat.is_eq(U32.to_nat(Mv.Disp.ar(fm)), ar)
      +mC = U32.is_eq(Mv.Disp.qm(fm), qmk)
      +mD = U32.is_le(Mv.Disp.ar(fm), 4)
      +hs = mc(k, (%ef : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hid))
      +hABC = K.bool.and_l(mA && mB && mC, mD, hs)
      +hAB = K.bool.and_l(mA && mB, mC, hABC)
      +hA : {U32.is_eq(Mv.Disp.id(cm), Cg.Cg.info.id(fc)) == True{} : Bool} = (%efs : {U32.is_eq(Mv.Disp.id(_), Cg.Cg.info.id(fc)) == True{} : Bool}; K.bool.and_l(mA, mB, hAB))
      +hB : {Nat.is_eq(U32.to_nat(Mv.Disp.ar(cm)), ar) == True{} : Bool} = (%efs : {Nat.is_eq(U32.to_nat(Mv.Disp.ar(_)), ar) == True{} : Bool}; K.bool.and_r(mA, mB, hAB))
      +hC : {U32.is_eq(Mv.Disp.qm(cm), qmk) == True{} : Bool} = (%efs : {U32.is_eq(Mv.Disp.qm(_), qmk) == True{} : Bool}; K.bool.and_r(mA && mB, mC, hABC))
      +cid = Mv.Disp.id(cm)
      +callee = rdp.callee(s, nregs)
      +P1 = U32.is_ne(cid, 0)
      +P2 = U32.is_eq(cid, Cg.Cg.info.id(fc))
      +P3 = Nat.is_eq(ar, ar)
      +P4 = U32.is_eq(qmk, qmk)
      +P5 = U32.is_eq(Lg.St.reg(callee, 0n), cid)
      +P6 = SS.ParamsOk(ds, ar, qmk, args)
      +hpre = K.bool.and_i(P1 && P2 && P3 && P4 && P5, P6,
        K.bool.and_i(P1 && P2 && P3 && P4, P5,
          K.bool.and_i(P1 && P2 && P3, P4,
            K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hid, hA), K.nat.is_eq_refl(ar)),
            VM.vm.u32_eq_refl(qmk)),
          ht1),
        rdp.params(ds, q, g, a, cm, ar, qmk, hv, ha, hcd, hck, hl, hB, hC))
      # CgH at the callee's first state
      +cregs = rdp.cregs(s, nregs)
      +h5 : {Nat.is_le(5n, nregs) == True{} : Bool} = ST.st.nat_le_trans(5n, 7n, nregs, {==}, hn7)
      +elen = ST.st.cal_regs_len(rdp.vals(s), 5n, nregs, {==}, h5)
      +hn : {Nat.is_le(nregs, List.length(&2, U32, cregs)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, cregs), nregs, elen) : {Nat.is_le(nregs, _) == True{} : Bool}; rdp.le_refl(nregs))
      +hto = VD.vmd.cgh.to_ss(x, meta, nregs, s, cregs, L, Mv.Disp.rts(s, ys, 0n), fs, [], rm, hn, hH)
      +erts = rdp.rts(s, nregs, ys, hl)
      +prts = List.append(&2, Hp.Rt, SS.ParamRts.go(callee, args, 1n), [])
      +hcgh : {SS.CgH(x, meta, nregs, callee, L, prts, sp0, fs, []) == True{} : Bool} =
        (%Equal.sym(List<&2, Hp.Rt>, prts, Mv.Disp.rts(s, ys, 0n), erts) : {SS.CgH(x, meta, nregs, callee, L, _, sp0, fs, []) == True{} : Bool}; hto)
      # the call term's bound
      +hP6 = rdp.params(ds, q, g, a, cm, ar, qmk, hv, ha, hcd, hck, hl, hB, hC)
      hbl = rdp.bail_at(ds, q, g, a, fs, k, eh,
        bo(k, ys, A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, (%ef : {U32.is_ne(Mv.Disp.id(_), 0) == True{} : Bool}; hid), hP6))
      +ect = rdp.ect(q, g, a, k, eh)
      exec = F(callee, L, k, cid, ar, qmk, args, [], sp0, fs, bd, hpre, hcgh, Unit{}, {==})
      rdp.call_any(funcs, s,
        sd2 => RA.ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, s, L, fs, q, g, a, k, sd2),
        nregs, body,
        st2 => {SS.SameFixed(callee, st2) && I.ImgOK.agree(x, Lg.St.cells(callee), Lg.St.cells(st2)) == True{} : Bool} &
          SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, nregs, k, Lg.St.reg(st2, 6n), callee, args, [], sp0, fs, bd, st2),
        hfn, hn7, hsd, exec,
        +st2 => hq => rdp.run.post_any(x, meta, nregs, s0, s, L, fs, q, g, a, k, mp, rm, hic, hsd, ok, et, hfs, ect, hl, hbl, st2, hq))

def rdp.run_any(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  hd: SS.DispatchOk(x, meta, extra, cg),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}) -> RA.ra.Run(extra, x, s0):
  (+df, hdp) = hd
  (+hget, hspec) = hdp
  +sd => +L => +fs => +q => +g => +a => +k => +cr => +et => _ => +eh => +hfs => +hv => +ha => +hr => +hdat =>
    rdp.run.at_any(extra, x, meta, cg, s0, sd, df, hget, hspec, mp, mc, imf, bo, ok, L, fs, q, g, a, k, cr, et, eh, hfs, hv, ha, hr, hdat)

# THEOREM: the codegen's dispatch contract gives round_any's per-fuel dispatch premise
def rdp.dispa(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +s0: A.AS,
  hd: SS.DispatchOk(x, meta, extra, cg),
  mp: VM.MetaPrimOk(x, meta), mc: rdp.MetaCg(meta, cg), imf: rdp.ImgRm(x, meta), bo: rdp.BailOk(Hp.Cx.ds(x), meta, cg),
  mc1: rdp.MetaCg(meta, cg), imf1: rdp.ImgRm(x, meta),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}) -> RA.ra.DispatchA(extra, x, s0):
  (rdp.small(x, meta, cg, mc1, imf1), rdp.run_any(extra, x, meta, cg, s0, hd, mp, mc, imf, bo, ok))

# cg.round.dispa, with its premises
def rdp.round_dispa(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool},
  hd: SS.DispatchOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.extra(ds), SL.sl.cg(ds)),
  +s: A.AS,
  +ok: {A.AS.ok0(ds, s) == True{} : Bool}
) -> RA.ra.DispatchA(SL.sl.extra(ds), I.Cx.of(ds, k, first), s):
  rdp.dispa(SL.sl.extra(ds), I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.cg(ds), s, hd,
    rdp.st.mp(p, ds, k, first, rd, small), rdp.st.mc(p, ds, rd, small),
    rdp.st.imf(p, ds, i, m, k, len, pg, lim, first, rd, small, hs), rdp.st.bail(p, ds, rd, small),
    rdp.st.mc(p, ds, rd, small), rdp.st.imf(p, ds, i, m, k, len, pg, lim, first, rd, small, hs), ok)

