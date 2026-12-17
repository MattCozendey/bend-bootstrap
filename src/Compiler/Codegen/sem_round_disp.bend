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
    case _:
      {==}

def rdp.cd_cnt(g: Bk.Term, +xs: List<&2, A.Ag>) ->
  {Mv.Disp.cd(g, rdp.cnt(xs)) == rdp.cnt(A.AM.args(g, xs)) : U32}:
  match g:
    case Bk.Term.App{+p, f, x}:
      rdp.cd_cnt(f, Con{A.Ag{p, El.Quan.live(p), x}, xs})
    case _:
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
    case _:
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
    case _:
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
    case _:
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
