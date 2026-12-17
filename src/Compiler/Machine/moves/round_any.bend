# compiler: layer B7, the round at any fuel (Bound.any)
# =====================================================
#
# round.sim (moves/spec.bend) needs a Tot of the dispatch call (FN.cg_dispatch):
# the compiled function ends. In Bound.any the codegen only gives, at each
# fuel, that the call is not done or good. ra.round.sim.any says the same of the
# whole round: at each fuel f, the round is not done, out of memory, or good
# (as runs_as_eval's CgRoundOut).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ./spec.bend as Mv
import ../logic/impl.bend as LgP
import ./call.bend as MvC
import ./round.bend as MvRd
import ../../../Wasm/impl.bend as Wa
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as SB
import ../prims/spec.bend as Pr
import ./ev.bend as MvE
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ../routines/prims.bend as RP
import ../routines/dec.bend as RD
import ../memory/impl.bend as MeP
import ../routines/copy.bend as RC
import ../routines/copy_slow.bend as RCS
import ../routines/walk_go.bend as RW
import ./ret.bend as Ret
import ./prim_paths.bend as PP
import ./call_redex.bend as CR

# The judgment at any fuel
# ------------------------

# an outcome at some fuel: next with Q, a halt with H, out of memory or not
# done; never a trap or a stray br (as runs_as_eval's CgRoundOut)
def ra.Safe(o: Cr.Cir.Out, Q: Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{u}:
      Q(u)
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{k, st2}:
      H(k, st2)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Unit

# at every fuel, s runs from st to a Safe outcome
def ra.PF(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type) -> Type:
  @+f:Nat -> ra.Safe(Cr.Cir.exec.go(f, funcs, in_func, s, st), Q, H)

# The dispatch at any fuel
# ------------------------

# Mv.Disp.keep without the memory bounds (Bound.any's MemOk keeps only Stat)
def ra.keep(+x: Hp.Cx, +sd: Cr.Cir.State, +sd2: Cr.Cir.State) -> Bool:
  R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) &&
    Nat.is_le(R.Stat(sd2), R.Stat(sd))

# Mv.Disp.post.of with ra.keep, and no bound on the live cells after a BAILOUT
def ra.post.of(code: Nat, +x: Hp.Cx, +s0: A.AS, +sd: Cr.Cir.State, +L: List<&2, U32>,
  +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>, +sd2: Cr.Cir.State) -> Type:
  match code:
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, v}], fs, []) && ra.keep(x, sd, sd2) == True{} : Bool} &
        A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, v, fs}})
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, u}], fs, []) && ra.keep(x, sd, sd2) == True{} : Bool} &
        Or(A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{False{}, u, fs}}),
          Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s0)) & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(A.AS{False{}, u, fs})))
    case 3n:
      A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.halt{2, []})
    case 4n:
      &L2:List<&2, U32> ->
        {Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) && ra.keep(x, sd, sd2) == True{} : Bool} &
        Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
          A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs))
    case _:
      Empty

# Mv.Disp.Run at any fuel: the same premises; at each fuel the call is not
# done, out of memory, or ends with ra.post.of
def ra.Run(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s0: A.AS) -> Type:
  @+sd:Cr.Cir.State -> @+L:List<&2, U32> -> @+fs:List<&2, A.AF> ->
  @+q:Bk.Quan -> @+g:Bk.Term -> @+a:Bk.Term -> @+k:List<&2, Word(8n)> -> @+cr:U32 ->
  @+et:{A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term} ->
  @+em:{A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO} ->
  @+eh:{El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} ->
  @+hfs:{A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool} ->
  @+hv:{El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool} ->
  @+ha:{Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool} ->
  @+hr:{Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} ->
  @+hd:{Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), cr)) == True{} : Bool} ->
  ra.PF(R.Funcs(extra), False{}, Mv.Disp.call(), sd,
    sd2 => ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2), Lg.No)

def ra.DispatchA(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s0: A.AS) -> Type:
  Mv.Disp.Small(x) & ra.Run(extra, x, s0)

# The round at any fuel
# ---------------------

# the next state: a valid multi-step move to s2, or (a dispatch's EVAL on a
# stuck call) a state s2 whose term is stuck, from a stuck term
def ra.NextA(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS) -> Cr.Cir.State -> Type:
  st2 => Or(&s2:A.AS -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, st2, s2) == True{} : Bool},
    &s2:A.AS -> {R.MInv(x, st2, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) == True{} : Bool} &
      Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s2)) & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s)))


# The calculus at one fuel
# ------------------------

# s runs from st at the fuel f to a Safe outcome
def ra.At(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  Q: Cr.Cir.State -> Type, H: U32 -> Cr.Cir.State -> Type) -> Type:
  ra.Safe(Cr.Cir.exec.go(f, funcs, in_func, s, st), Q, H)

def ra.safe.wk(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type,
  hq: @x: Cr.Cir.State -> Q(x) -> Q2(x), hh: @k: U32 -> @x: Cr.Cir.State -> H(k, x) -> H2(k, x),
  h: ra.Safe(o, Q, H)) -> ra.Safe(o, Q2, H2):
  match o:
    case Cr.Cir.Out.next{st}:
      hq(st, h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{s, st}:
      hh(s, st, h)
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

def ra.safe.of_ok(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(o, lim, b, Q, H)) -> ra.Safe(o, Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      ok
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      Unit{}

def ra.safe.of_or(+o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: Or({o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(o, lim, b, Q, H))) -> ra.Safe(o, Q, H):
  match h:
    case Inl{e}:
      %Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.not_done{}, e) : ra.Safe(_, Q, H)
      Unit{}
    case Inr{ok}:
      ra.safe.of_ok(o, lim, b, Q, H, ok)

# a Tot run is Safe at every fuel
def ra.at.of_tot(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, t: Lg.Tot.go(funcs, in_func, s, st, b, Q, H)) ->
  ra.At(f, funcs, in_func, s, st, Q, H):
  ra.safe.of_or(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, Lg.tot.any.go(funcs, in_func, s, st, b, Q, H, t, f))

def ra.safe.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, h: ra.Safe(o, P, H), hk: @+u: Cr.Cir.State -> P(u) -> ra.Safe(k(u), Q, H)) ->
  ra.Safe(Cr.Cir.exec.then(o, k), Q, H):
  match o:
    case Cr.Cir.Out.next{+u}:
      hk(u, h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

def ra.safe.no_br(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.Safe(o, Q, H)) -> ra.Safe(Cr.Cir.exec.no_br(o), Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

# a sequence: a runs to states from which c runs
def ra.at.seq(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ha: ra.At(f, funcs, in_func, a, st, P, H),
  hc: @+u: Cr.Cir.State -> P(u) -> ra.At(f, funcs, in_func, c, u, Q, H)) ->
  ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, c, t)),
    LgP.lg.exec.seq.go(f, funcs, in_func, a, c, st)) : ra.Safe(_, Q, H)
  ra.safe.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, c, t), P, Q, H, ha, hc)

# a sequence with a Tot first part
def ra.at.seq_tot(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ta: Lg.Tot.go(funcs, in_func, a, st, b, P, H),
  hc: @+u: Cr.Cir.State -> P(u) -> ra.At(f, funcs, in_func, c, u, Q, H)) ->
  ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, Q, H):
  ra.at.seq(f, funcs, in_func, a, c, st, P, Q, H, ra.at.of_tot(f, funcs, in_func, a, st, b, P, H, ta), hc)

def ra.exec.if(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st) ==
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
      u => Cr.Cir.exec.go(f, funcs, in_func, y, st), u => Cr.Cir.exec.go(f, funcs, in_func, n, st))) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def ra.at.if.pick(z: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.At(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, z, n, y), st, Q, H)) ->
  ra.Safe(Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(f, funcs, in_func, y, st), u => Cr.Cir.exec.go(f, funcs, in_func, n, st))), Q, H):
  match z:
    case False{}:
      ra.safe.no_br(Cr.Cir.exec.go(f, funcs, in_func, y, st), Q, H, h)
    case True{}:
      ra.safe.no_br(Cr.Cir.exec.go(f, funcs, in_func, n, st), Q, H, h)

# an if whose condition is v
def ra.at.if(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  h: ra.At(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), n, y), st, Q, H)) ->
  ra.At(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st),
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
      u => Cr.Cir.exec.go(f, funcs, in_func, y, st), u => Cr.Cir.exec.go(f, funcs, in_func, n, st))),
    ra.exec.if(f, funcs, in_func, c, y, n, st)) : ra.Safe(_, Q, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, he) :
    ra.Safe(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(f, funcs, in_func, y, st), u => Cr.Cir.exec.go(f, funcs, in_func, n, st))), Q, H)
  ra.at.if.pick(U32.is_zero(v), f, funcs, in_func, y, n, st, Q, H, h)

def ra.at.if_t(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  h: ra.At(f, funcs, in_func, y, st, Q, H)) -> ra.At(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st, Q, H):
  ra.at.if(f, funcs, in_func, c, y, n, st, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) : ra.At(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, n, y), st, Q, H); h))

def ra.at.if_f(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool},
  h: ra.At(f, funcs, in_func, n, st, Q, H)) -> ra.At(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st, Q, H):
  ra.at.if(f, funcs, in_func, c, y, n, st, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : ra.At(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, n, y), st, Q, H); h))

def ra.at.nop(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) -> ra.At(f, funcs, in_func, Cr.Cir.Stmt.nop{}, st, Q, H):
  match f:
    case 0n:
      q
    case 1n+p:
      q

def ra.at.seq_nop(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, h: ra.At(f, funcs, in_func, a, st, Q, H)) ->
  ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.nop{}}, st, Q, H):
  ra.at.seq(f, funcs, in_func, a, Cr.Cir.Stmt.nop{}, st, Q, Q, H, h, +u => qu => ra.at.nop(f, funcs, in_func, u, Q, H, qu))

# call.bend's CPS steps at one fuel (outside a function), for the code on the
# path to the dispatch call
def ra.tif_t(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  h: ra.At(fu, funcs, False{}, y, st, Q, H)) -> ra.At(fu, funcs, False{}, Cr.Cir.Stmt.if{c, y, n}, st, Q, H):
  ra.at.if_t(fu, funcs, False{}, c, y, n, st, Q, H, v, he, hz, h)

def ra.tif_f(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool},
  h: ra.At(fu, funcs, False{}, n, st, Q, H)) -> ra.At(fu, funcs, False{}, Cr.Cir.Stmt.if{c, y, n}, st, Q, H):
  ra.at.if_f(fu, funcs, False{}, c, y, n, st, Q, H, v, he, hz, h)

def ra.tseq_set(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  tc: ra.At(fu, funcs, False{}, c, Lg.St.set(st, r, v), Q, H)) ->
  ra.At(fu, funcs, False{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, c}, st, Q, H):
  ra.at.seq_tot(fu, funcs, False{}, Cr.Cir.Stmt.set{r, e}, c, st, b, u => ra.At(fu, funcs, False{}, c, u, Q, H), Q, H,
    MvC.cl.tot_set(funcs, r, e, st, b, u => ra.At(fu, funcs, False{}, c, u, Q, H), H, v, he, hr, tc),
    +u => h => h)

def ra.tseq_nop(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ta: ra.At(fu, funcs, False{}, a, st, Q, H)) -> ra.At(fu, funcs, False{}, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.nop{}}, st, Q, H):
  ra.at.seq_nop(fu, funcs, False{}, a, st, Q, H, ta)

def ra.tbind_dup(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  ta: Lg.Tot.with(funcs, a, st, b1, P, Lg.No),
  tc: @+x: Cr.Cir.State -> P(x) -> ra.At(fu, funcs, False{}, c, x, Q, H)) -> ra.At(fu, funcs, False{}, Cr.Cir.Stmt.seq{a, c}, st, Q, H):
  ra.at.seq(fu, funcs, False{}, a, c, st, P, Q, H,
    ra.safe.wk(Cr.Cir.exec.go(fu, funcs, False{}, a, st), P, P, Lg.No, H, x => h => h, k => x => e => Empty.absurd(H(k, x), e),
      ra.at.of_tot(fu, funcs, False{}, a, st, b1, P, Lg.No, ta)),
    tc)

# a Tot (with any post) bound to an At rest
def ra.tbind(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ta: Lg.Tot.with(funcs, a, st, b, P, H),
  tc: @+u: Cr.Cir.State -> P(u) -> ra.At(fu, funcs, False{}, c, u, Q, H)) -> ra.At(fu, funcs, False{}, Cr.Cir.Stmt.seq{a, c}, st, Q, H):
  ra.at.seq_tot(fu, funcs, False{}, a, c, st, b, P, Q, H, ta, tc)

# The posts
# ---------

def ra.next.of_mc(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State, h: Mv.NextMC(x, st, s, cap, u)) ->
  ra.NextA(x, st, s, u):
  match h:
    case Inl{p}:
      (+s2, q) = p
      (okm, +hb) = q
      Inl{(s2, (okm, K.bool.and_l(R.MInv(x, u, s2), Mv.Next.memc(x, st, s, cap, u), hb)))}
    case Inr{p}:
      (+s2, q) = p
      (+hb, r) = q
      Inr{(s2, (K.bool.and_l(R.MInv(x, u, s2) && A.AS.ok0(Hp.Cx.ds(x), s2), Mv.Next.memc(x, st, s, cap, u), hb), r))}

def ra.next.of_m(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, h: Mv.NextM(x, st, s, u)) ->
  ra.NextA(x, st, s, u):
  (+s2, q) = h
  (okm, +hb) = q
  Inl{(s2, (okm, K.bool.and_l(R.MInv(x, u, s2), Mv.Next.mem(x, st, s, u), hb)))}

# a round's Tot (as round.sim's move laws give it) at the fuel f
def ra.at_mc(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat,
  t: Lg.Tot.with(R.Funcs(extra), stmt, st, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s))) ->
  ra.At(f, R.Funcs(extra), False{}, stmt, st, ra.NextA(x, st, s), Mv.HaltM(x, s)):
  ra.safe.wk(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, stmt, st), Mv.NextMC(x, st, s, cap), ra.NextA(x, st, s), Mv.HaltM(x, s), Mv.HaltM(x, s),
    u => h => MvC.cl.dup_st(u, w => Mv.NextMC(x, st, s, cap, w) -> ra.NextA(x, st, s, w), +w => hw => ra.next.of_mc(x, st, s, cap, w, hw), h),
    k => u => h => h,
    ra.at.of_tot(f, R.Funcs(extra), False{}, stmt, st, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s), t))

def ra.at_m(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS,
  t: Lg.Tot.with(R.Funcs(extra), stmt, st, Me.Budget(x, st, s), Mv.NextM(x, st, s), Mv.HaltM(x, s))) ->
  ra.At(f, R.Funcs(extra), False{}, stmt, st, ra.NextA(x, st, s), Mv.HaltM(x, s)):
  ra.safe.wk(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, stmt, st), Mv.NextM(x, st, s), ra.NextA(x, st, s), Mv.HaltM(x, s), Mv.HaltM(x, s),
    u => h => MvC.cl.dup_st(u, w => Mv.NextM(x, st, s, w) -> ra.NextA(x, st, s, w), +w => hw => ra.next.of_m(x, st, s, w, hw), h),
    k => u => h => h,
    ra.at.of_tot(f, R.Funcs(extra), False{}, stmt, st, Me.Budget(x, st, s), Mv.NextM(x, st, s), Mv.HaltM(x, s), t))

# At, from inside: un-then a sequence, and swap its tail
def ra.safe.unthen(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.Safe(Cr.Cir.exec.then(o, k), Q, H)) -> ra.Safe(o, u => ra.Safe(k(u), Q, H), H):
  match o:
    case Cr.Cir.Out.next{u}:
      h
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

def ra.at.unseq(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, Q, H)) ->
  ra.At(f, funcs, in_func, a, st, u => ra.At(f, funcs, in_func, c, u, Q, H), H):
  ra.safe.unthen(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, c, t), Q, H,
    (%LgP.lg.exec.seq.go(f, funcs, in_func, a, c, st) : ra.Safe(_, Q, H); h))

def ra.at.retail(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +r1: Cr.Cir.Stmt, +r2: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, r1}, st, P, H),
  k: @+u: Cr.Cir.State -> ra.At(f, funcs, in_func, r1, u, P, H) -> ra.At(f, funcs, in_func, r2, u, Q, H)) ->
  ra.At(f, funcs, in_func, Cr.Cir.Stmt.seq{a, r2}, st, Q, H):
  ra.at.seq(f, funcs, in_func, a, r2, st, u => ra.At(f, funcs, in_func, r1, u, P, H), Q, H,
    ra.at.unseq(f, funcs, in_func, a, r1, st, P, H, h), k)

def ra.at.nop_elim(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, h: ra.At(f, funcs, in_func, Cr.Cir.Stmt.nop{}, st, Q, H)) -> Q(st):
  match f:
    case 0n:
      h
    case 1n+p:
      h

# a when whose condition is false
def ra.at.when_no(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, b: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  +hb: {b == False{} : Bool}, q: Q(st)) -> ra.At(f, funcs, False{}, Mc.M.when(c, y), st, Q, H):
  match b:
    case False{}:
      ra.at.if_f(f, funcs, False{}, c, y, Cr.Cir.Stmt.nop{}, st, Q, H, 0, he, {==}, ra.at.nop(f, funcs, False{}, st, Q, H, q))
    case True{}:
      K.bool.tf(ra.At(f, funcs, False{}, Mc.M.when(c, y), st, Q, H), hb)

# a Tot from a state u of the round of s0 at st, with any cap
def ra.at_mcu(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, +cap: Nat,
  t: Lg.Tot.with(R.Funcs(extra), stmt, u, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s))) ->
  ra.At(f, R.Funcs(extra), False{}, stmt, u, ra.NextA(x, st, s), Mv.HaltM(x, s)):
  ra.safe.wk(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, stmt, u), Mv.NextMC(x, st, s, cap), ra.NextA(x, st, s), Mv.HaltM(x, s), Mv.HaltM(x, s),
    w => h => MvC.cl.dup_st(w, v => Mv.NextMC(x, st, s, cap, v) -> ra.NextA(x, st, s, v), +v => hv => ra.next.of_mc(x, st, s, cap, v, hv), h),
    k => w => h => h,
    ra.at.of_tot(f, R.Funcs(extra), False{}, stmt, u, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s), t))

# call.bend's and call_redex's code on the path to the call, at one fuel
# -------------------------------------------------------------------

def ra.ret_enter(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  cont: ra.At(fu, funcs, False{}, MvC.cl.ret_dispatch(), MvC.cl.ret_st4(st, A.FK.tag(kind), Mc.Img.quan(q)), Q, H)) ->
  ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hfix = MvC.cl.h_fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh)
  +hn = MvC.cl.fix_nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  MvC.cl.top_frame_elim(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], kind, q, k, a, b, fs, hh, ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H),
    +hown => +hcell => +etg => +eq => +_ =>
      +hsp_nz = MvC.cl.fix_own_nz(x, st, sp, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown))
      +hsp_reg = Lg.reg.some(st, Mc.R.sp(), MvC.cl.reg_lt(x, st, Mc.R.sp(), hfix, {==}))
      +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_zero(sp))}, Some{0},
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, sp, 0, hsp_reg, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(sp), False{}, hsp_nz))
      +s1 = MvC.cl.ret_st1(st)
      +s2 = MvC.cl.ret_st2(st, A.FK.tag(kind))
      +s3 = MvC.cl.ret_st3(st, A.FK.tag(kind), Mc.Img.quan(q))
      +lt_h = MvC.cl.reg_lt(x, st, Mc.R.h(), hfix, {==})
      +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), sp), hn)
      +lt_t = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(s1)) == True{} : Bool}}
      +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.tag(), A.FK.tag(kind)), hn1)
      +lt_q = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.q(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.q(), Lg.St.nregs(s2)) == True{} : Bool}}
      +hn3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), Lg.nregs.set(s2, Mc.R.q(), Mc.Img.quan(q)), hn2)
      +lt_i = {(%Equal.sym(Nat, Lg.St.nregs(s3), Mc.Mach.regs(), hn3) : {Nat.is_lt(Mc.R.ij(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.ij(), Lg.St.nregs(s3)) == True{} : Bool}}
      +hh1 = MvC.cl.reg_set_eq(st, Mc.R.h(), sp, lt_h)
      +hc1 = {(%Equal.sym(Bool, Lg.St.is_cell(s1, sp), Lg.St.is_cell(st, sp), MvC.cl.st_is_cell_set(st, Mc.R.h(), sp, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s1, sp) == True{} : Bool}}
      +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.h())), s1), Some{Hp.Tg(Lg.St.cells(s1), sp)}, Some{A.FK.tag(kind)},
        MvC.cl.eval_tag(Mc.M.g(Mc.R.h()), s1, sp, hh1, hc1),
        Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(s1), sp)}, Some{Hp.Tg(Lg.St.cells(st), sp)}, Some{A.FK.tag(kind)},
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, sp)}, Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(st, Mc.R.h(), sp)),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), sp), A.FK.tag(kind), etg)))
      +hh2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.h()), Lg.Reg(s1, Mc.R.h()), Some{sp},
        MvC.cl.reg_set_ne(s1, Mc.R.tag(), A.FK.tag(kind), Mc.R.h(), lt_t, {==}), hh1)
      +hc2 = {(%Equal.sym(Bool, Lg.St.is_cell(s2, sp), Lg.St.is_cell(s1, sp), MvC.cl.st_is_cell_set(s1, Mc.R.tag(), A.FK.tag(kind), sp)) : {_ == True{} : Bool}; hc1) : {Lg.St.is_cell(s2, sp) == True{} : Bool}}
      +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(s1, Mc.R.tag(), A.FK.tag(kind)), Lg.cells.set(st, Mc.R.h(), sp))
      +he_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.h())), s2), Some{Hp.Qn(Lg.St.cells(s2), sp)}, Some{Mc.Img.quan(q)},
        MvC.cl.eval_q(Mc.M.g(Mc.R.h()), s2, sp, hh2, hc2),
        Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(s2), sp)}, Some{Hp.Qn(Lg.St.cells(st), sp)}, Some{Mc.Img.quan(q)},
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, sp)}, Lg.St.cells(s2), Lg.St.cells(st), ec2),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(st), sp), Mc.Img.quan(q), eq)))
      ra.tif_f(fu, funcs, Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
        Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
          Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)),
          Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
          Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]),
        st, bud, Q, H, 0, he_cond, {==},
        ra.tseq_set(fu, funcs, Mc.R.h(), Mc.M.g(Mc.R.sp()),
          Mc.M.do([Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))),
            Mc.M.set(Mc.R.ij(), Mc.M.c(0)),
            Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
            Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]),
          st, bud, Q, H, sp, hsp_reg, lt_h,
          ra.tseq_set(fu, funcs, Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h())),
            Mc.M.do([Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)),
              Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
              Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]),
            s1, bud, Q, H, A.FK.tag(kind), he_tg, lt_t,
            ra.tseq_set(fu, funcs, Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h())),
              Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(0)),
                Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
                Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]),
              s2, bud, Q, H, Mc.Img.quan(q), he_q, lt_q,
              ra.tseq_set(fu, funcs, Mc.R.ij(), Mc.M.c(0), MvC.cl.ret_dispatch(), s3, bud, Q, H, 0, {==}, lt_i, cont))))))

def ra.redex_skip_lam(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  trest: ra.At(fu, funcs, False{}, MvC.cl.redex_after_lam(), sr, Q, H)) -> ra.At(fu, funcs, False{}, Mc.M.redex(), sr, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    MvC.cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.lam()))}, Some{0},
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam()), sr, tg, Mc.T.lam(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.lam()), False{}, hne))
  ra.tif_f(fu, funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam())),
    MvC.cl.redex_lam_stmt(), MvC.cl.redex_after_lam(), sr, bud, Q, H, 0, he_eq, {==}, trest)

def ra.redex_skip_prj(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne1: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  +hne2: {U32.is_eq(tg, Mc.T.prj()) == False{} : Bool},
  trest: ra.At(fu, funcs, False{}, MvC.cl.redex_after_prj(), sr, Q, H)) -> ra.At(fu, funcs, False{}, Mc.M.redex(), sr, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    MvC.cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.prj()))}, Some{0},
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj()), sr, tg, Mc.T.prj(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.prj()), False{}, hne2))
  ra.redex_skip_lam(fu, funcs, sr, bud, Q, H, cx, tg, hrx, hcell, etg, hne1,
    ra.tif_f(fu, funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
      MvC.cl.redex_prj_stmt(), MvC.cl.redex_after_prj(), sr, bud, Q, H, 0, he_eq, {==}, trest))

def ra.redex_skip_mat(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne1: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  +hne2: {U32.is_eq(tg, Mc.T.prj()) == False{} : Bool},
  +hne3: {U32.is_eq(tg, Mc.T.mat()) == False{} : Bool},
  trest: ra.At(fu, funcs, False{}, MvC.cl.redex_call_stmt(), sr, Q, H)) -> ra.At(fu, funcs, False{}, Mc.M.redex(), sr, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    MvC.cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.mat()))}, Some{0},
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat()), sr, tg, Mc.T.mat(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.mat()), False{}, hne3))
  ra.redex_skip_prj(fu, funcs, sr, bud, Q, H, cx, tg, hrx, hcell, etg, hne1, hne2,
    ra.tif_f(fu, funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      MvC.cl.redex_mat_stmt(), MvC.cl.redex_call_stmt(), sr, bud, Q, H, 0, he_eq, {==}, trest))

def ra.ret_app_to_redex(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +f: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool},
  +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    ra.At(fu, funcs, False{}, Mc.M.redex(), sr, Q, H)) ->
  ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, f, Con{fr, fs}} : A.AS}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +cx = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cy = Hp.Fd(2n, m, sp)
  +hmod0 = MvC.cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv)
  +hfix = MvC.cl.h_fix(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], hh)
  +hn = MvC.cl.fix_nregs(x, st, hfix)
  +s4 = MvC.cl.ret_st4(st, tg, qv)
  +hH4 = MvC.cl.ret_st4_h(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], tg, qv, hh)
  +hn4 = MvC.cl.ret_st4_nregs(st, tg, qv, hn)
  +em4 = MvC.cl.ret_st4_cells(st, tg, qv)
  MvC.cl.top_frame_elim(x, st, L, [Hp.Rt{cx, 0n, f}], kind, q, k, a, b, fs, hh, ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H),
    +_ => +hcell => +_ => +_ => +ekn =>
      MvC.cl.ret_st4_regs(st, tg, qv, hn, ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H), +hrh4 => +hrt4 => +hrq4 =>
        +hcell4 = {(%Equal.sym(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(st, sp), MvC.cl.ret_st4_is_cell(st, tg, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s4, sp) == True{} : Bool}}
        +he_sub = MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s4, tg, 32, hrt4, {==})
        +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s4),
          Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s4), sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
          MvC.cl.eval_flag(Mc.M.g(Mc.R.h()), Mc.F.known(), s4, sp, hrh4, hcell4),
          Equal.trans(Maybe<&2, U32>, Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s4), sp, Mc.F.known()))},
            Some{Bool.to_u32(Hp.Fl(m, sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
            Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Bool.to_u32(Hp.Fl(z, sp, Mc.F.known()))}, Lg.St.cells(s4), m, em4),
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(m, sp, Mc.F.known()), k, ekn)))
        +he_sw = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known())), s4,
          Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k))),
          MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s4, qv, 0, hrq4, {==}),
          MvC.cl.eval_eqz(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s4, Bool.to_u32(k), he_fl))
        +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cx},
          MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), MvC.cl.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
        +lt_x4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s4)) == True{} : Bool}}
        +s5 = Lg.St.set(s4, Mc.R.x(), cx)
        +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), Lg.nregs.set(s4, Mc.R.x(), cx), hn4)
        +lt_y5 = {(%Equal.sym(Nat, Lg.St.nregs(s5), Mc.Mach.regs(), hn5) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s5)) == True{} : Bool}}
        +hrh5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.h()), Lg.Reg(s4, Mc.R.h()), Some{sp}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.h(), lt_x4, {==}), hrh4)
        +hcell5 = {(%Equal.sym(Bool, Lg.St.is_cell(s5, sp), Lg.St.is_cell(s4, sp), MvC.cl.st_is_cell_set(s4, Mc.R.x(), cx, sp)) : {_ == True{} : Bool}; hcell4) : {Lg.St.is_cell(s5, sp) == True{} : Bool}}
        +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.x(), cx), em4)
        +he_y5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s5), Some{Hp.Fd(2n, Lg.St.cells(s5), sp)}, Some{cy},
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.h()), s5, sp, hrh5, hcell5),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s5), m, em5))
        +s6 = Lg.St.set(s5, Mc.R.y(), cy)
        +hH6 = Hp.h.set(x, s5, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s4, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.x(), cx, hH4, {==}), {==})
        +em6 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s6), Lg.St.cells(s5), m, Lg.cells.set(s5, Mc.R.y(), cy), em5)
        +esp6 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s6, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.sp()), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.sp(), lt_y5, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.sp(), lt_x4, {==}), MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))))
        +ecy6 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s6, Mc.R.sp())), cy,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s6, Mc.R.sp())), Lg.St.cells(s6), m, em6),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s6, Mc.R.sp()), sp, esp6))
        +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.x(), lt_y5, {==}), MvC.cl.reg_set_eq(s4, Mc.R.x(), cx, lt_x4))
        +hry6 = MvC.cl.reg_set_eq(s5, Mc.R.y(), cy, lt_y5)
        +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.q(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.q(), lt_x4, {==}), hrq4))
        +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.mode(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.mode(), lt_x4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.mode(), hn, {==}, {==}, {==}, {==}), hmod0)))
        +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), Lg.next.set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_next(st, tg, qv)))
        +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), MvC.cl.st_first_set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.st_first_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_first(st, tg, qv)))
        +estat6 = Equal.trans(Nat, Me.Stat(s6), Me.Stat(s5), Me.Stat(st), MvC.cl.st_stat_set(s5, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), MvC.cl.st_stat_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_stat(st, tg, qv)))
        -P_sw : Cr.Cir.State -> Type = sr => &Lr:List<&2, U32> -> {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
          Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
          U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
          Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool}
        tarm = MvC.cl.tot_if_f(funcs, Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
          Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
          Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
            Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          s4, 0n, P_sw, Lg.No, U32.and(Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k)))),
          he_sw, MvC.cl.swap_cond_zero(q, k, hs),
          MvC.cl.tot_seq_set(funcs, Mc.R.x(), Mc.M.g(Mc.R.focus()),
            Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
            s4, 0n, P_sw, Lg.No, cx, hrfoc4, lt_x4,
            MvC.cl.tot_seq_set(funcs, Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
              Mc.M.do([Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
              s5, 0n, P_sw, Lg.No, cy, he_y5, lt_y5,
              MvC.cl.tot_bind_dup(funcs, Mc.M.pop(), Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s6, 0n, 0n,
                s7 => &L7:List<&2, U32> -> {Hp.H(x, s7, L7, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
                  R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                P_sw, Lg.No, {==}, R.pop.spec(funcs, x, s6, L, [Hp.Rt{cx, 0n, f}], fr, fs, [], hH6),
                +s7 => hp => MvC.cl.ex_elim(List<&2, U32>,
                  L7 => {Hp.H(x, s7, L7, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
                    R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s7, 0n, P_sw, Lg.No), hp,
                  +L7 => p =>
                    +r_raw = R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}])
                    +p1 = Hp.H(x, s7, L7, r_raw, fs, [])
                    +p2 = R.Kept(s6, s7, L7, R.Pop.scr())
                    +p3 = R.Shrunk(L7, L)
                    +p4 = U32.is_eq(Lg.St.next(s7), Lg.St.next(s6))
                    +p5 = Nat.is_le(R.Stat(s7), R.Stat(s6))
                    +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
                    +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
                    +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
                    +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
                    +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
                    +h12 = K.bool.and_l(p1 && p2, p3, h13)
                    +h3 = K.bool.and_r(p1 && p2, p3, h13)
                    +h1 = K.bool.and_l(p1, p2, h12)
                    +h2 = K.bool.and_r(p1, p2, h12)
                    +er_raw = Equal.trans(List<&2, Hp.Rt>, r_raw,
                      [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, a}, Hp.Rt{cx, 0n, f}],
                      [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}],
                      MvC.cl.kind_app_push_rts(kind, q, k, a, b, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}], hk),
                      Equal.cong(U32, List<&2, Hp.Rt>, z => [Hp.Rt{z, 0n, a}, Hp.Rt{cx, 0n, f}], Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), cy, ecy6))
                    +hH7a = {(%er_raw : {Hp.H(x, s7, L7, _, fs, []) == True{} : Bool}; h1) : {Hp.H(x, s7, L7, [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}], fs, []) == True{} : Bool}}
                    +hH7 = Hp.h.rts_swap(x, s7, L7, [], Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}, [], fs, [], hH7a)
                    +hsame = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, R.Pop.scr()), h2)
                    +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Some{cx}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.x(), hsame, {==}), hrx6)
                    +hry7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.y()), Lg.Reg(s6, Mc.R.y()), Some{cy}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.y(), hsame, {==}), hry6)
                    +hrq7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.q()), Lg.Reg(s6, Mc.R.q()), Some{qv}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.q(), hsame, {==}), hrq6)
                    +hrm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6, Mc.R.mode()), Some{1}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.mode(), hsame, {==}), hrm6)
                    +hl7 = K.bool.and_r(R.Live.sub(L7, L), Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)), h3)
                    +enx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(st), MvC.cl.u32_eq_ok(Lg.St.next(s7), Lg.St.next(s6), h4), enx6)
                    +efi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), MvC.cl.same_first(s6, s7, R.Pop.scr(), hsame), efi6)
                    +hstat7 = {(%estat6 : {Nat.is_le(Me.Stat(s7), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}}
                    +hfix7 = MvC.cl.h_fix(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], hH7)
                    +lt_i7 = MvC.cl.reg_lt(x, s7, Mc.R.ij(), hfix7, {==})
                    +s8 = Lg.St.set(s7, Mc.R.ij(), 1)
                    +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.ij(), 1, hH7, {==})
                    +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.x(), lt_i7, {==}), hrx7)
                    +hry8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Lg.Reg(s7, Mc.R.y()), Some{cy}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.y(), lt_i7, {==}), hry7)
                    +hrq8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Lg.Reg(s7, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.q(), lt_i7, {==}), hrq7)
                    +hrm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Lg.Reg(s7, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.mode(), lt_i7, {==}), hrm7)
                    +hri8 = MvC.cl.reg_set_eq(s7, Mc.R.ij(), 1, lt_i7)
                    +enx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st), Lg.next.set(s7, Mc.R.ij(), 1), enx7)
                    +efi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), MvC.cl.st_first_set(s7, Mc.R.ij(), 1), efi7)
                    +hstat8 = {(%Equal.sym(Nat, Me.Stat(s8), Me.Stat(s7), MvC.cl.st_stat_set(s7, Mc.R.ij(), 1)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat7) : {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}}
                    +m1 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Some{cx}, hrx8) : {I.Mb.is(_, cx) == True{} : Bool}; MvC.cl.u32_eq_refl(cx)) : {I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) == True{} : Bool}}
                    +m2 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Some{cy}, hry8) : {I.Mb.is(_, cy) == True{} : Bool}; MvC.cl.u32_eq_refl(cy)) : {I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) == True{} : Bool}}
                    +m3 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Some{qv}, hrq8) : {I.Mb.is(_, qv) == True{} : Bool}; MvC.cl.u32_eq_refl(qv)) : {I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) == True{} : Bool}}
                    +m4 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Some{1}, hrm8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) == True{} : Bool}}
                    +m5 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.ij()), Some{1}, hri8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) == True{} : Bool}}
                    +m6 = {(%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(st), enx8) : {U32.is_eq(_, Lg.St.next(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.next(st))) : {U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) == True{} : Bool}}
                    +m7 = {(%Equal.sym(U32, Lg.St.first(s8), Lg.St.first(st), efi8) : {U32.is_eq(_, Lg.St.first(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.first(st))) : {U32.is_eq(Lg.St.first(s8), Lg.St.first(st)) == True{} : Bool}}
                    MvC.cl.tot_set1(funcs, Mc.R.ij(), Mc.M.c(1), s7, 0n, P_sw, Lg.No, 1, {==}, lt_i7,
                      (L7, K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                        Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                        U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) && U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                        Nat.is_le(Me.Stat(s8), Me.Stat(st)),
                        K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                          Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                          U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                          U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                          K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                            Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                            U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                            K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                              Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                              K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                                K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                  I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                  I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                  K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                    I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                    I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                    K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) && I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx),
                                      I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                      K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []), I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx), hH8, m1),
                                      m2), m3), m4), m5), hl7), m6), m7), hstat8))))))))
        tsw = MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2),
          s4, 0n, P_sw, Lg.No, U32.sub(tg, 32), Cr.Cir.br_table.target(9n, U32.sub(tg, 32), 0n), Mc.M.ret.app_arg(),
          he_sub, {==}, MvC.cl.kind_app_arm(kind, hk), tarm)
        ra.ret_enter(fu, funcs, x, st, f, kind, q, k, a, b, fs, bud, Q, H, iv,
          ra.tbind_dup(fu, funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
            Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), s4, 0n, bud, P_sw, Q, H, MvC.cl.le_zero(bud), tsw,
            +sr => ex => MvC.cl.ex_elim(List<&2, U32>,
              Lr => {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
                Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
                U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
                Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
              ra.At(fu, funcs, False{}, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, Q, H), ex,
              +Lr => p0 =>
                +c1 = Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                +c2 = I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx)
                +c3 = I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy)
                +c4 = I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv)
                +c5 = I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1)
                +c6 = I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1)
                +c7 = Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L))
                +c8 = U32.is_eq(Lg.St.next(sr), Lg.St.next(st))
                +c9 = U32.is_eq(Lg.St.first(sr), Lg.St.first(st))
                +c10 = Nat.is_le(Me.Stat(sr), Me.Stat(st))
                MvC.cl.t_dup(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10, p0, ra.At(fu, funcs, False{}, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, Q, H), +p =>
                +h19 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +hc10 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +h18 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +hc9 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +h17 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +hc8 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +h16 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +hc7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +h15 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h16)
                +hc6 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h16)
                +h14 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h15)
                +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h15)
                +h13 = K.bool.and_l(c1 && c2 && c3, c4, h14)
                +hc4 = K.bool.and_r(c1 && c2 && c3, c4, h14)
                +h12 = K.bool.and_l(c1 && c2, c3, h13)
                +hc3 = K.bool.and_r(c1 && c2, c3, h13)
                +hc1 = K.bool.and_l(c1, c2, h12)
                +hc2 = K.bool.and_r(c1, c2, h12)
                ra.tseq_nop(fu, funcs, Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), sr, bud, Q, H,
                  ra.tif_t(fu, funcs, Mc.M.g(Mc.R.ij()), Mc.M.redex(), Cr.Cir.Stmt.nop{}, sr, bud, Q, H, 1,
                    MvC.cl.reg_of_mb(sr, Mc.R.ij(), 1, hc6), {==},
                    cont(sr, Lr, cx, cy, hc1, MvC.cl.reg_of_mb(sr, Mc.R.x(), cx, hc2), MvC.cl.reg_of_mb(sr, Mc.R.y(), cy, hc3),
                      MvC.cl.reg_of_mb(sr, Mc.R.q(), qv, hc4), MvC.cl.reg_of_mb(sr, Mc.R.mode(), 1, hc5), hc7,
                      MvC.cl.u32_eq_ok(Lg.St.next(sr), Lg.St.next(st), hc8), MvC.cl.u32_eq_ok(Lg.St.first(sr), Lg.St.first(st), hc9), hc10)))))))))

def ra.ret_fun_to_redex(+fu: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +a: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}) == True{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    ra.At(fu, funcs, False{}, Mc.M.redex(), sr, Q, H)) ->
  ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.fun{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, a, Con{fr, fs}} : A.AS}
  +qv = Mc.Img.quan(q)
  +cy = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cx = Hp.Fd(2n, m, sp)
  +hmod0 = MvC.cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv)
  +hfix = MvC.cl.h_fix(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], hh)
  +hn = MvC.cl.fix_nregs(x, st, hfix)
  +s4 = MvC.cl.ret_st4(st, 34, qv)
  +hH4 = MvC.cl.ret_st4_h(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], 34, qv, hh)
  +hn4 = MvC.cl.ret_st4_nregs(st, 34, qv, hn)
  +em4 = MvC.cl.ret_st4_cells(st, 34, qv)
  MvC.cl.top_frame_elim(x, st, L, [Hp.Rt{cy, 0n, a}], A.FK.fun{}, q, k, f, b, fs, hh, ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H),
    +_ => +hcell => +_ => +_ => +_ =>
      MvC.cl.ret_st4_regs(st, 34, qv, hn, ra.At(fu, funcs, False{}, Mc.M.ret(), st, Q, H), +hrh4 => +hrt4 => +hrq4 =>
        +hcell4 = {(%Equal.sym(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(st, sp), MvC.cl.ret_st4_is_cell(st, 34, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s4, sp) == True{} : Bool}}
        +he_sub = MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s4, 34, 32, hrt4, {==})
        +he_x4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s4), Some{Hp.Fd(2n, Lg.St.cells(s4), sp)}, Some{cx},
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.h()), s4, sp, hrh4, hcell4),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s4), m, em4))
        +lt_x4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s4)) == True{} : Bool}}
        +s5 = Lg.St.set(s4, Mc.R.x(), cx)
        +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), Lg.nregs.set(s4, Mc.R.x(), cx), hn4)
        +lt_y5 = {(%Equal.sym(Nat, Lg.St.nregs(s5), Mc.Mach.regs(), hn5) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s5)) == True{} : Bool}}
        +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{cy},
          MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.focus(), lt_x4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cy},
            MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), MvC.cl.reg_lt(x, st, Mc.R.focus(), hfix, {==}))))
        +s6 = Lg.St.set(s5, Mc.R.y(), cy)
        +hH6 = Hp.h.set(x, s5, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s4, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.x(), cx, hH4, {==}), {==})
        +em6 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s6), Lg.St.cells(s5), m, Lg.cells.set(s5, Mc.R.y(), cy),
          Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.x(), cx), em4))
        +esp6 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s6, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.sp()), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.sp(), lt_y5, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.sp(), lt_x4, {==}), MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))))
        +ecx6 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s6, Mc.R.sp())), cx,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s6, Mc.R.sp())), Lg.St.cells(s6), m, em6),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s6, Mc.R.sp()), sp, esp6))
        +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.x(), lt_y5, {==}), MvC.cl.reg_set_eq(s4, Mc.R.x(), cx, lt_x4))
        +hry6 = MvC.cl.reg_set_eq(s5, Mc.R.y(), cy, lt_y5)
        +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.q(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.q(), lt_x4, {==}), hrq4))
        +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.mode(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.mode(), lt_x4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.mode(), hn, {==}, {==}, {==}, {==}), hmod0)))
        +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), Lg.next.set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_next(st, 34, qv)))
        +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), MvC.cl.st_first_set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.st_first_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_first(st, 34, qv)))
        +estat6 = Equal.trans(Nat, Me.Stat(s6), Me.Stat(s5), Me.Stat(st), MvC.cl.st_stat_set(s5, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), MvC.cl.st_stat_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_stat(st, 34, qv)))
        -P_sw : Cr.Cir.State -> Type = sr => &Lr:List<&2, U32> -> {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
          Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
          U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
          Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool}
        tarm = MvC.cl.tot_seq_set(funcs, Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
          Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          s4, 0n, P_sw, Lg.No, cx, he_x4, lt_x4,
          MvC.cl.tot_seq_set(funcs, Mc.R.y(), Mc.M.g(Mc.R.focus()),
            Mc.M.do([Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
            s5, 0n, P_sw, Lg.No, cy, hrfoc5, lt_y5,
            MvC.cl.tot_bind_dup(funcs, Mc.M.pop(), Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s6, 0n, 0n,
              s7 => &L7:List<&2, U32> -> {Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
              P_sw, Lg.No, {==}, R.pop.spec(funcs, x, s6, L, [Hp.Rt{cy, 0n, a}], fr, fs, [], hH6),
              +s7 => hp => MvC.cl.ex_elim(List<&2, U32>,
                L7 => {Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                  R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s7, 0n, P_sw, Lg.No), hp,
                +L7 => p =>
                  +p1 = Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                  +p2 = R.Kept(s6, s7, L7, R.Pop.scr())
                  +p3 = R.Shrunk(L7, L)
                  +p4 = U32.is_eq(Lg.St.next(s7), Lg.St.next(s6))
                  +p5 = Nat.is_le(R.Stat(s7), R.Stat(s6))
                  +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
                  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
                  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
                  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
                  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
                  +h12 = K.bool.and_l(p1 && p2, p3, h13)
                  +h3 = K.bool.and_r(p1 && p2, p3, h13)
                  +h1 = K.bool.and_l(p1, p2, h12)
                  +h2 = K.bool.and_r(p1, p2, h12)
                  +hH7 = {(%ecx6 : {Hp.H(x, s7, L7, [Hp.Rt{_, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}; h1) :
                    {Hp.H(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}}
                  +hsame = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, R.Pop.scr()), h2)
                  +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Some{cx}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.x(), hsame, {==}), hrx6)
                  +hry7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.y()), Lg.Reg(s6, Mc.R.y()), Some{cy}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.y(), hsame, {==}), hry6)
                  +hrq7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.q()), Lg.Reg(s6, Mc.R.q()), Some{qv}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.q(), hsame, {==}), hrq6)
                  +hrm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6, Mc.R.mode()), Some{1}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.mode(), hsame, {==}), hrm6)
                  +hl7 = K.bool.and_r(R.Live.sub(L7, L), Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)), h3)
                  +enx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(st), MvC.cl.u32_eq_ok(Lg.St.next(s7), Lg.St.next(s6), h4), enx6)
                  +efi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), MvC.cl.same_first(s6, s7, R.Pop.scr(), hsame), efi6)
                  +hstat7 = {(%estat6 : {Nat.is_le(Me.Stat(s7), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}}
                  +hfix7 = MvC.cl.h_fix(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], hH7)
                  +lt_i7 = MvC.cl.reg_lt(x, s7, Mc.R.ij(), hfix7, {==})
                  +s8 = Lg.St.set(s7, Mc.R.ij(), 1)
                  +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.ij(), 1, hH7, {==})
                  +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.x(), lt_i7, {==}), hrx7)
                  +hry8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Lg.Reg(s7, Mc.R.y()), Some{cy}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.y(), lt_i7, {==}), hry7)
                  +hrq8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Lg.Reg(s7, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.q(), lt_i7, {==}), hrq7)
                  +hrm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Lg.Reg(s7, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.mode(), lt_i7, {==}), hrm7)
                  +hri8 = MvC.cl.reg_set_eq(s7, Mc.R.ij(), 1, lt_i7)
                  +enx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st), Lg.next.set(s7, Mc.R.ij(), 1), enx7)
                  +efi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), MvC.cl.st_first_set(s7, Mc.R.ij(), 1), efi7)
                  +hstat8 = {(%Equal.sym(Nat, Me.Stat(s8), Me.Stat(s7), MvC.cl.st_stat_set(s7, Mc.R.ij(), 1)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat7) : {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}}
                  +m1 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Some{cx}, hrx8) : {I.Mb.is(_, cx) == True{} : Bool}; MvC.cl.u32_eq_refl(cx)) : {I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) == True{} : Bool}}
                  +m2 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Some{cy}, hry8) : {I.Mb.is(_, cy) == True{} : Bool}; MvC.cl.u32_eq_refl(cy)) : {I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) == True{} : Bool}}
                  +m3 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Some{qv}, hrq8) : {I.Mb.is(_, qv) == True{} : Bool}; MvC.cl.u32_eq_refl(qv)) : {I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) == True{} : Bool}}
                  +m4 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Some{1}, hrm8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) == True{} : Bool}}
                  +m5 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.ij()), Some{1}, hri8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) == True{} : Bool}}
                  +m6 = {(%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(st), enx8) : {U32.is_eq(_, Lg.St.next(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.next(st))) : {U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) == True{} : Bool}}
                  +m7 = {(%Equal.sym(U32, Lg.St.first(s8), Lg.St.first(st), efi8) : {U32.is_eq(_, Lg.St.first(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.first(st))) : {U32.is_eq(Lg.St.first(s8), Lg.St.first(st)) == True{} : Bool}}
                  MvC.cl.tot_set1(funcs, Mc.R.ij(), Mc.M.c(1), s7, 0n, P_sw, Lg.No, 1, {==}, lt_i7,
                    (L7, K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                      I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                      I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                      Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                      U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) && U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                      Nat.is_le(Me.Stat(s8), Me.Stat(st)),
                      K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                        Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                        U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                        U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                        K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                          Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                          U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                          K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                            Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                            K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                              I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                              K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                  I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                  I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                  K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) && I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx),
                                    I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                    K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []), I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx), hH8, m1),
                                    m2), m3), m4), m5), hl7), m6), m7), hstat8)))))))
        tsw = MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2),
          s4, 0n, P_sw, Lg.No, 2, 2n,
          Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())),
            Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          he_sub, {==}, {==}, tarm)
        ra.ret_enter(fu, funcs, x, st, a, A.FK.fun{}, q, k, f, b, fs, bud, Q, H, iv,
          ra.tbind_dup(fu, funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
            Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), s4, 0n, bud, P_sw, Q, H, MvC.cl.le_zero(bud), tsw,
            +sr => ex => MvC.cl.ex_elim(List<&2, U32>,
              Lr => {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
                Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
                U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
                Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
              ra.At(fu, funcs, False{}, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, Q, H), ex,
              +Lr => p0 =>
                +c1 = Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                +c2 = I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx)
                +c3 = I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy)
                +c4 = I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv)
                +c5 = I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1)
                +c6 = I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1)
                +c7 = Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L))
                +c8 = U32.is_eq(Lg.St.next(sr), Lg.St.next(st))
                +c9 = U32.is_eq(Lg.St.first(sr), Lg.St.first(st))
                +c10 = Nat.is_le(Me.Stat(sr), Me.Stat(st))
                MvC.cl.t_dup(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10, p0, ra.At(fu, funcs, False{}, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, Q, H), +p =>
                +h19 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +hc10 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +h18 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +hc9 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +h17 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +hc8 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +h16 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +hc7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +h15 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h16)
                +hc6 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h16)
                +h14 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h15)
                +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h15)
                +h13 = K.bool.and_l(c1 && c2 && c3, c4, h14)
                +hc4 = K.bool.and_r(c1 && c2 && c3, c4, h14)
                +h12 = K.bool.and_l(c1 && c2, c3, h13)
                +hc3 = K.bool.and_r(c1 && c2, c3, h13)
                +hc1 = K.bool.and_l(c1, c2, h12)
                +hc2 = K.bool.and_r(c1, c2, h12)
                ra.tseq_nop(fu, funcs, Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), sr, bud, Q, H,
                  ra.tif_t(fu, funcs, Mc.M.g(Mc.R.ij()), Mc.M.redex(), Cr.Cir.Stmt.nop{}, sr, bud, Q, H, 1,
                    MvC.cl.reg_of_mb(sr, Mc.R.ij(), 1, hc6), {==},
                    cont(sr, Lr, cx, cy, hc1, MvC.cl.reg_of_mb(sr, Mc.R.x(), cx, hc2), MvC.cl.reg_of_mb(sr, Mc.R.y(), cy, hc3),
                      MvC.cl.reg_of_mb(sr, Mc.R.q(), qv, hc4), MvC.cl.reg_of_mb(sr, Mc.R.mode(), 1, hc5), hc7,
                      MvC.cl.u32_eq_ok(Lg.St.next(sr), Lg.St.next(st), hc8), MvC.cl.u32_eq_ok(Lg.St.first(sr), Lg.St.first(st), hc9), hc10)))))))))

# call_redex's path from M.redex to the call, at one fuel
# -------------------------------------------------------

# a list of statements, then c
def ra.chain(xs: List<&2, Cr.Cir.Stmt>, c: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match xs:
    case Nil{}:
      c
    case Con{i, rest}:
      Cr.Cir.Stmt.seq{i, ra.chain(rest, c)}

# a chain that ends in nop with the post P, then c from P
def ra.at.chain(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +xs: List<&2, Cr.Cir.Stmt>, +c: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: ra.At(f, funcs, in_func, ra.chain(xs, Cr.Cir.Stmt.nop{}), st, P, H),
  k: @+u: Cr.Cir.State -> P(u) -> ra.At(f, funcs, in_func, c, u, Q, H)) ->
  ra.At(f, funcs, in_func, ra.chain(xs, c), st, Q, H):
  match xs:
    case Nil{}:
      k(st, ra.at.nop_elim(f, funcs, in_func, st, P, H, h))
    case Con{+i, +rest}:
      ra.at.retail(f, funcs, in_func, i, ra.chain(rest, Cr.Cir.Stmt.nop{}), ra.chain(rest, c), st, P, Q, H, h,
        +u => hu => ra.at.chain(f, funcs, in_func, rest, c, u, P, Q, H, hu, k))

def ra.dpre_xs() -> List<&2, Cr.Cir.Stmt>:
  [Mc.M.inc(Mc.R.cs()), Mc.M.inc(Mc.R.csrc()), Mc.M.inc(Mc.R.cnew()), Mc.M.inc(Mc.R.cj()),
    Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())]

# call_redex's cr.dpre (CPS on Tot), at one fuel with an At rest
def ra.dpre(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, +cw: U32, +k: List<&2, Word(8n)>,
  pre: CR.cr.Pre(x, st, q, g, a, fs, Lr, cx, cy, cw, k)(s),
  +c: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  kc: @+sd: Cr.Cir.State -> CR.cr.AtCall(x, st, q, g, a, fs, Lr)(sd) -> ra.At(f, R.Funcs(extra), False{}, c, sd, Q, H)) ->
  ra.At(f, R.Funcs(extra), False{}, CR.cr.dpre_stmt(c), s, Q, H):
  ra.at.chain(f, R.Funcs(extra), False{}, ra.dpre_xs(), c, s, CR.cr.AtCall(x, st, q, g, a, fs, Lr), Q, H,
    ra.at.of_tot(f, R.Funcs(extra), False{}, CR.cr.dpre_stmt(Cr.Cir.Stmt.nop{}), s, 0n, CR.cr.AtCall(x, st, q, g, a, fs, Lr), H,
      CR.cr.dpre(extra, x, st, q, g, a, fs, Lr, cx, cy, s, cw, k, pre,
    Cr.Cir.Stmt.nop{}, 0n, CR.cr.AtCall(x, st, q, g, a, fs, Lr), H, +sd => h => MvC.cl.tot_nop(R.Funcs(extra), sd, 0n, CR.cr.AtCall(x, st, q, g, a, fs, Lr), H, h))), kc)

# the dispatch ran: wok != 0 and the round's outcome (CR.cr.DoneC with NextA)
def ra.DoneA(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS) -> Cr.Cir.State -> Type:
  s => &w:U32 -> {Lg.Reg(s, Mc.R.wok()) == Some{w} : Maybe<&2, U32>} & {U32.is_zero(w) == False{} : Bool} &
    ra.NextA(x, st, s0)(s)

def ra.P2A(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s => Or(PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s), ra.DoneA(x, st, s0)(s))

# the facts of AtF, kept (CPS)
def ra.atf.parts(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32, +sd: Cr.Cir.State,
  haf: CR.cr.AtF(x, st, q, g, a, fs, Lr, L, k, crc)(sd), -G: Type,
  kk: @+eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} ->
    @+hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} ->
    @+hda: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) == True{} : Bool} ->
    CR.cr.AtF(x, st, q, g, a, fs, Lr, L, k, crc)(sd) -> G) -> G:
  (+eh, h1) = haf
  (+hr, h2) = h1
  (+hwt, h3) = h2
  (+hcd, h4) = h3
  (+hck, hb0) = h4
  +hb : {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) &&
      U32.is_eq(Lg.St.first(sd), Lg.St.first(st)) && U32.is_eq(Lg.St.next(sd), Lg.St.next(st)) &&
      Nat.is_le(Me.Stat(sd), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool} = hb0
  +da = Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc))
  +b1 = U32.is_eq(Lg.St.first(sd), Lg.St.first(st))
  +b2 = U32.is_eq(Lg.St.next(sd), Lg.St.next(st))
  +b3 = Nat.is_le(Me.Stat(sd), Me.Stat(st))
  +b4 = Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr))
  +hda = K.bool.and_l(da, b1, K.bool.and_l(da && b1, b2, K.bool.and_l(da && b1 && b2, b3, K.bool.and_l(da && b1 && b2 && b3, b4, hb))))
  kk(eh, hr, hda, {(eh, (hr, (hwt, (hcd, (hck, hb))))) : CR.cr.AtF(x, st, q, g, a, fs, Lr, L, k, crc)(sd)})

# DoneC at any cap gives DoneA
def ra.done_of(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap: Nat, +y: Cr.Cir.State,
  f: CR.cr.DoneC(x, st, s0, cap)(y)) -> ra.DoneA(x, st, s0)(y):
  (+w, h1) = f
  (+hw, h2) = h1
  (+hz, nx) = h2
  match nx:
    case Inl{p}:
      (+s2, p1) = p
      (om, hb0) = p1
      +hb : {R.MInv(x, y, s2) && Mv.Next.memc(x, st, s0, cap, y) == True{} : Bool} = hb0
      (w, (hw, (hz, Inl{(s2, (om, K.bool.and_l(R.MInv(x, y, s2), Mv.Next.memc(x, st, s0, cap, y), hb)))})))
    case Inr{p}:
      (+s2, p1) = p
      (+hb, p2) = p1
      (sa, sb) = p2
      (w, (hw, (hz, Inr{(s2, (K.bool.and_l(R.MInv(x, y, s2) && A.AS.ok0(Hp.Cx.ds(x), s2), Mv.Next.memc(x, st, s0, cap, y), hb), (sa, sb)))})))

# the cap of a dispatch's outcome: its live cells and its next
def ra.cap(+L2: List<&2, U32>, +sd2: Cr.Cir.State) -> Nat:
  Nat.max(List.length(&2, U32, L2), U32.to_nat(Lg.St.next(sd2)))

def ra.hw_cap(+x: Hp.Cx, +sd: Cr.Cir.State, +sd2: Cr.Cir.State, +L2: List<&2, U32>) ->
  {R.Hw(sd, sd2, Hp.Cx.fi(x), ra.cap(L2, sd2)) == True{} : Bool}:
  +n2 = U32.to_nat(Lg.St.next(sd2))
  +cap = ra.cap(L2, sd2)
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +mx = Nat.max(U32.to_nat(Lg.St.next(sd)), Nat.add(fi, cap))
  MvC.cl.le_trans(n2, cap, mx, MvC.cl.le_max_r(List.length(&2, U32, L2), n2),
    MvC.cl.le_trans(cap, Nat.add(fi, cap), mx, MvC.cl.fromT(Nat.is_le(cap, Nat.add(fi, cap)), N.le_add_l(fi, cap)),
      MvC.cl.le_max_r(U32.to_nat(Lg.St.next(sd)), Nat.add(fi, cap))))

# cr.sw.fin at one fuel, to P2A
def ra.sw.fin(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat, +sd2: Cr.Cir.State, +b: Nat,
  +v: U32, +he: {Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), sd2) == Some{v} : Maybe<&2, U32>},
  t: Lg.Tot.with(R.Funcs(extra), MvE.ev.switch_arm(Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, CR.cr.sw_cases()), v, 0n), CR.cr.sw_cases(), Mc.M.halt(2)),
    sd2, b, CR.cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0))) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2,
    ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  ra.at.of_tot(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, b,
    ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
    CR.cr.sw.fin(extra, x, st, s0, cap, sd2, b, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy),
      y => hy => MvC.cl.dup_st(y, s => CR.cr.DoneC(x, st, s0, cap)(s) -> ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy)(s),
        +s => hs => Inr{ra.done_of(x, st, s0, cap, s, hs)}, hy),
      v, he, t))

# ra.sw by the call's code
def ra.sw.go(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +sd: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, CR.cr.ck0(q))} : Maybe<&2, U32>},
  +hdat: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) == True{} : Bool},
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  +code: Nat, +ew: {U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())) == code : Nat},
  hpost: ra.post.of(code, x, s0, sd, L, fs, q, g, a, k, sd2)) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2,
    ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  match code:
    case 0n:
      Empty.absurd(ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2,
        ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), hpost)
    case 1n:
      (+L2, h1) = hpost
      (+v, h2) = h1
      (+hHk, om) = h2
      +HB = Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, v}], fs, [])
      +hH = K.bool.and_l(HB, ra.keep(x, sd, sd2), hHk)
      +hkp = K.bool.and_r(HB, ra.keep(x, sd, sd2), hHk)
      +cap = ra.cap(L2, sd2)
      +hw = CR.cr.reg_code(sd2, Mc.R.wok(), 1, ew, {==})
      ra.sw.fin(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, sd2, 0n,
        Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 1, 1), CR.cr.sw.he(sd2, 1, hw),
        CR.cr.sw_v(extra, x, st, s0, fs, cap, 0n, ef1, sd, sd2, efd, end, hsd, 1, hw, {==}, L2, v, hH, hkp, ra.hw_cap(x, sd, sd2, L2), om))
    case 2n:
      (+L2, h1) = hpost
      (+u, h2) = h1
      (+hHk, por) = h2
      +HB = Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, u}], fs, [])
      +hH = K.bool.and_l(HB, ra.keep(x, sd, sd2), hHk)
      +hkp = K.bool.and_r(HB, ra.keep(x, sd, sd2), hHk)
      +cap = ra.cap(L2, sd2)
      +hw = CR.cr.reg_code(sd2, Mc.R.wok(), 2, ew, {==})
      ra.sw.fin(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, sd2, 0n,
        Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 2, 1), CR.cr.sw.he(sd2, 2, hw),
        CR.cr.sw_e(extra, x, st, s0, q, g, a, fs, cap, 0n, ok, eterm, hfs, ef1, sd, sd2, efd, end, hsd, 2, hw, {==}, L2, u, hH, hkp, ra.hw_cap(x, sd, sd2, L2), por))
    case 3n:
      +hw = CR.cr.reg_code(sd2, Mc.R.wok(), 3, ew, {==})
      ra.sw.fin(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, 0n, sd2, 0n,
        Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 3, 1), CR.cr.sw.he(sd2, 3, hw),
        CR.cr.sw_h(extra, x, s0, sd2, 0n, CR.cr.DoneC(x, st, s0, 0n), hpost))
    case 4n:
      (+L2, h1) = hpost
      (+hHk, hbl) = h1
      +HB = Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, [])
      +hH = K.bool.and_l(HB, ra.keep(x, sd, sd2), hHk)
      +hkp = K.bool.and_r(HB, ra.keep(x, sd, sd2), hHk)
      +cap = ra.cap(L2, sd2)
      +NL = List.length(&2, U32, L2)
      +b = CR.cr.BailX(x, st, s0, q, g, a, cap, NL)
      +hw = CR.cr.reg_code(sd2, Mc.R.wok(), 4, ew, {==})
      ra.sw.fin(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, CR.cr.BailCap(x, st, s0, q, g, a, cap, NL), sd2, b,
        Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 4, 1), CR.cr.sw.he(sd2, 4, hw),
        CR.cr.sw_b(extra, x, st, s0, q, g, a, fs, Lr, cap, b, iv, ok, eterm, emove0, ef1, hfs, sd, L, k, crc, eh, hr, hrwt, hrcd, hrck, hdat,
          efd, end, hsd, sd2, hw, L2, hH, hkp, MvC.cl.le_max_l(NL, U32.to_nat(Lg.St.next(sd2))), ra.hw_cap(x, sd, sd2, L2), hbl,
          NL, MvC.cl.le_refl(NL), MvC.cl.le_refl(b)))
    case 5n+_:
      Empty.absurd(ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2,
        ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), hpost)

# the switch after the call, from the call's outcome at one fuel
def ra.sw(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +sd: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32,
  haf: CR.cr.AtF(x, st, q, g, a, fs, Lr, L, k, crc)(sd),
  +sd2: Cr.Cir.State,
  hp: ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2)) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd2,
    ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  (+eh, a3) = haf
  (+hr, a4) = a3
  (+hrwt, a5) = a4
  (+hrcd, a6) = a5
  (+hrck, hb0) = a6
  +hb : {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) &&
    U32.is_eq(Lg.St.first(sd), Lg.St.first(st)) && U32.is_eq(Lg.St.next(sd), Lg.St.next(st)) &&
    Nat.is_le(Me.Stat(sd), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool} = hb0
  +B1 = Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc))
  +B2 = U32.is_eq(Lg.St.first(sd), Lg.St.first(st))
  +B3 = U32.is_eq(Lg.St.next(sd), Lg.St.next(st))
  +B4 = Nat.is_le(Me.Stat(sd), Me.Stat(st))
  +B5 = Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr))
  +h4 = K.bool.and_l(B1 && B2 && B3 && B4, B5, hb)
  +h3 = K.bool.and_l(B1 && B2 && B3, B4, h4)
  +hsd = K.bool.and_r(B1 && B2 && B3, B4, h4)
  +h2 = K.bool.and_l(B1 && B2, B3, h3)
  +hen = K.bool.and_r(B1 && B2, B3, h3)
  +hdat = K.bool.and_l(B1, B2, h2)
  +hef = K.bool.and_r(B1, B2, h2)
  +efd = MvC.cl.u32_eq_ok(Lg.St.first(sd), Lg.St.first(st), hef)
  +end = MvC.cl.u32_eq_ok(Lg.St.next(sd), Lg.St.next(st), hen)
  ra.sw.go(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, eterm, emove0, ef1, hfs,
    sd, L, k, crc, eh, hr, hrwt, hrcd, hrck, hdat, efd, end, hsd, sd2,
    U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), {==}, hp)

# the dispatch call at the fuel f (ra.Run), then the switch
def ra.callsw(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  run: ra.Run(extra, x, s0),
  +sd: Cr.Cir.State, hat: CR.cr.AtCall(x, st, q, g, a, fs, Lr)(sd)) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}}, sd,
    ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  (+L, h1) = hat
  (+k, h2) = h1
  (+crc, haf) = h2
  ra.atf.parts(x, st, q, g, a, fs, Lr, L, k, crc, sd, haf,
    ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}}, sd,
      ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)),
    +eh => +hr => +hda => haf2 =>
      ra.at.seq(f, R.Funcs(extra), False{}, Mv.Disp.call(), Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}, sd,
        sd2 => ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2),
        ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
        ra.safe.wk(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, Mv.Disp.call(), sd),
          sd2 => ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2),
          sd2 => ra.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, sd, L, fs, q, g, a, k, sd2), Lg.No, Mv.HaltM(x, s0),
          y => h => h, kk => y => e => Empty.absurd(Mv.HaltM(x, s0, kk, y), e),
          run(sd, L, fs, q, g, a, k, crc, eterm, emove0, eh, hfs, hv, ha, hr, hda, f)),
        +sd2 => hp => ra.sw(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, eterm, emove0, ef1, hlr, hfs, sd, L, k, crc, haf2, sd2, hp)))

# the ref block of the dispatch block, after the spine loop (it holds the call)
def ra.refb.go(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State,
  r: Or(Lg.Tot.with(R.Funcs(extra), CR.cr.ref_blk(), u, 0n, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)),
    CR.cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u)),
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  run: ra.Run(extra, x, s0)) ->
  ra.At(f, R.Funcs(extra), False{}, CR.cr.ref_blk(), u, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  match r:
    case Inl{t}:
      ra.safe.wk(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, CR.cr.ref_blk(), u),
        PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), Mv.HaltM(x, s0),
        v => h => Inl{h}, kk => v => h => h,
        ra.at.of_tot(f, R.Funcs(extra), False{}, CR.cr.ref_blk(), u, 0n, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), t))
    case Inr{go}:
      (+cw, g1) = go
      (+k, g2) = g1
      (+v1, g3) = g2
      (+v2, g4) = g3
      (+he_tag1, g5) = g4
      (+he_f3, g6) = g5
      (+lt_cm, g7) = g6
      (+he_t1, g8) = g7
      (+lt_t1, g9) = g8
      (+he_g1, pre) = g9
      +funcs = R.Funcs(extra)
      +s1 = Lg.St.set(u, Mc.R.cm(), v1)
      +s2 = Lg.St.set(s1, Mc.R.t1(), v2)
      +cc = {Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{CR.cr.switch(), Cr.Cir.Stmt.nop{}}} : Cr.Cir.Stmt}
      +wg = Mc.M.when(CR.cr.guard(), CR.cr.dpre_stmt(cc))
      +et1 = Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191))
      ra.tif_t(f, funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())),
        Mc.M.do([Mc.M.set(Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.t1(), et1), wg]), Cr.Cir.Stmt.nop{},
        u, 0n, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), 1, he_tag1, {==},
        ra.tseq_set(f, funcs, Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh())), Mc.M.do([Mc.M.set(Mc.R.t1(), et1), wg]),
          u, 0n, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), v1, he_f3, lt_cm,
          ra.tseq_set(f, funcs, Mc.R.t1(), et1, Mc.M.do([wg]),
            s1, 0n, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), v2, he_t1, lt_t1,
            ra.tseq_nop(f, funcs, wg, s2, 0n, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
              ra.tif_t(f, funcs, CR.cr.guard(), CR.cr.dpre_stmt(cc), Cr.Cir.Stmt.nop{}, s2, 0n,
                ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), 1, he_g1, {==},
                ra.dpre(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, s2, cw, k, pre, cc,
                  ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
                  +sd => at => ra.callsw(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, eterm, emove0, ef1, hlr, hfs, hv, ha,
                    run, sd, at)))))))

# the ref block of the dispatch block, after the spine loop (it holds the call)
def ra.refb(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, p: CR.cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy)(u),
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, CR.cr.ref_blk(), u, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  (sm, run) = hd
  ra.refb.go(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, u,
    CR.cr.ref_go(extra, x, st, q, g, a, fs, Lr, cx, cy, sm, u, p, 0n, Mv.HaltM(x, s0)),
    iv, ok, eterm, emove0, ef1, hlr, hfs, hv, ha, run)

# after the ref block: the generic path when wok = 0

def ra.fin(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, p: ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy)(u),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, CR.cr.gen_rest(), u, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  match p:
    case Inl{fh}:
      (+hwok, f1) = fh
      (+efu, f2) = f1
      (+enxu, f3) = f2
      (+hstatu, f4) = f3
      (+hrxu, f5) = f4
      (+hryu, f6) = f5
      (+hrqu, hHu0) = f6
      +hHu : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hHu0
      ra.at_mcu(f, extra, CR.cr.gen_rest(), x, st, s0, u, 0n,
        CR.cr.gen_when(extra, x, st, s0, q, g, a, fs, u, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efu, enxu, hlr, hstatu, hrxu, hryu, hrqu, hHu,
          hwok, 0n, hok))
    case Inr{d}:
      (+w, d1) = d
      (+hrw, d2) = d1
      (+hz, hn) = d2
      ra.at.seq_nop(f, R.Funcs(extra), False{}, Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), CR.cr.gen_do()), u, ra.NextA(x, st, s0), Mv.HaltM(x, s0),
        ra.at.when_no(f, R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), CR.cr.gen_do(), u, ra.NextA(x, st, s0), Mv.HaltM(x, s0), U32.is_eq(w, 0),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), u, w, 0, hrw, {==}), hz, hn))

def ra.rest(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, p: CR.cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy)(u),
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}, u, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  ra.at.seq(f, R.Funcs(extra), False{}, CR.cr.ref_blk(), CR.cr.gen_rest(), u, ra.P2A(x, st, s0, q, g, a, fs, Lr, cx, cy),
    ra.NextA(x, st, s0), Mv.HaltM(x, s0),
    ra.refb(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, p, hd, hok, hfs, hv, ha),
    +u2 => p2 => ra.fin(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u2, p2, hok))

def ra.cgb(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, MvC.cl.redex_cg_block(), sr, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  +s1 = Lg.St.set(sr, Mc.R.cs(), cy)
  +lt1 = MvC.cl.reg_lt(x, sr, Mc.R.cs(), MvC.cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hHr), {==})
  ra.tseq_set(f, R.Funcs(extra), Mc.R.cs(), Mc.M.g(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.csrc(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}}}, sr, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), cy, hry, lt1,
  CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, sr, Mc.R.cs(), cy, {==}, {==}, {==}, {==}, {==}, {==}, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr,
    ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.csrc(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}}}, s1, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
    +hwok_1 => +ef_1 => +enx_1 => +hstat_1 => +hrx_1 => +hry_1 => +hrq_1 => +hH_1 =>
      +s2 = Lg.St.set(s1, Mc.R.csrc(), 0)
      +lt2 = MvC.cl.reg_lt(x, s1, Mc.R.csrc(), MvC.cl.h_fix(x, s1, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_1), {==})
      ra.tseq_set(f, R.Funcs(extra), Mc.R.csrc(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}}, s1, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 0, {==}, lt2,
      CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s1, Mc.R.csrc(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_1, ef_1, enx_1, hstat_1, hrx_1, hry_1, hrq_1, hH_1,
        ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}}, s2, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
        +hwok_2 => +ef_2 => +enx_2 => +hstat_2 => +hrx_2 => +hry_2 => +hrq_2 => +hH_2 =>
          +s3 = Lg.St.set(s2, Mc.R.cnew(), 0)
          +lt3 = MvC.cl.reg_lt(x, s2, Mc.R.cnew(), MvC.cl.h_fix(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_2), {==})
          ra.tseq_set(f, R.Funcs(extra), Mc.R.cnew(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}, s2, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 0, {==}, lt3,
          CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s2, Mc.R.cnew(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_2, ef_2, enx_2, hstat_2, hrx_2, hry_2, hrq_2, hH_2,
            ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}}, s3, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
            +hwok_3 => +ef_3 => +enx_3 => +hstat_3 => +hrx_3 => +hry_3 => +hrq_3 => +hH_3 =>
              +s4 = Lg.St.set(s3, Mc.R.cj(), 0)
              +lt4 = MvC.cl.reg_lt(x, s3, Mc.R.cj(), MvC.cl.h_fix(x, s3, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_3), {==})
              ra.tseq_set(f, R.Funcs(extra), Mc.R.cj(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}, s3, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 0, {==}, lt4,
              CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s3, Mc.R.cj(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_3, ef_3, enx_3, hstat_3, hrx_3, hry_3, hrq_3, hH_3,
                ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}}, s4, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
                +hwok_4 => +ef_4 => +enx_4 => +hstat_4 => +hrx_4 => +hry_4 => +hrq_4 => +hH_4 =>
                  +s5 = Lg.St.set(s4, Mc.R.cd(), 1)
                  +lt5 = MvC.cl.reg_lt(x, s4, Mc.R.cd(), MvC.cl.h_fix(x, s4, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_4), {==})
                  ra.tseq_set(f, R.Funcs(extra), Mc.R.cd(), Mc.M.c(1), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}, s4, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 1, {==}, lt5,
                  CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s4, Mc.R.cd(), 1, {==}, {==}, {==}, {==}, {==}, {==}, hwok_4, ef_4, enx_4, hstat_4, hrx_4, hry_4, hrq_4, hH_4,
                    ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}}, s5, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
                    +hwok_5 => +ef_5 => +enx_5 => +hstat_5 => +hrx_5 => +hry_5 => +hrq_5 => +hH_5 =>
                      +s6 = Lg.St.set(s5, Mc.R.ck(), CR.cr.ck0(q))
                      +lt6 = MvC.cl.reg_lt(x, s5, Mc.R.ck(), MvC.cl.h_fix(x, s5, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_5), {==})
                      ra.tseq_set(f, R.Funcs(extra), Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}, s5, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), CR.cr.ck0(q), MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s5, Mc.Img.quan(q), 0, hrq_5, {==}), lt6,
                      CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s5, Mc.R.ck(), CR.cr.ck0(q), {==}, {==}, {==}, {==}, {==}, {==}, hwok_5, ef_5, enx_5, hstat_5, hrx_5, hry_5, hrq_5, hH_5,
                        ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}}, s6, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
                        +hwok_6 => +ef_6 => +enx_6 => +hstat_6 => +hrx_6 => +hry_6 => +hrq_6 => +hH_6 =>
                          +s7 = Lg.St.set(s6, Mc.R.wh(), cx)
                          +lt7 = MvC.cl.reg_lt(x, s6, Mc.R.wh(), MvC.cl.h_fix(x, s6, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_6), {==})
                          ra.tseq_set(f, R.Funcs(extra), Mc.R.wh(), Mc.M.g(Mc.R.x()), Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}, s6, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), cx, hrx_6, lt7,
                          CR.cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s6, Mc.R.wh(), cx, {==}, {==}, {==}, {==}, {==}, {==}, hwok_6, ef_6, enx_6, hstat_6, hrx_6, hry_6, hrq_6, hH_6,
                            ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}}, s7, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
                            +hwok_7 => +ef_7 => +enx_7 => +hstat_7 => +hrx_7 => +hry_7 => +hrq_7 => +hH_7 =>
                              +hr_cs = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cs(), cy, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), CR.cr.ck0(q), Mc.R.cs(), cy, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cs(), cy, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.cs(), cy, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), 0, Mc.R.cs(), cy, lt3, {==}, PP.pp.reg_keep(s1, Mc.R.csrc(), 0, Mc.R.cs(), cy, lt2, {==}, MvC.cl.reg_set_eq(sr, Mc.R.cs(), cy, lt1)))))))
                              +hr_csrc = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.csrc(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), CR.cr.ck0(q), Mc.R.csrc(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.csrc(), 0, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.csrc(), 0, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), 0, Mc.R.csrc(), 0, lt3, {==}, MvC.cl.reg_set_eq(s1, Mc.R.csrc(), 0, lt2))))))
                              +hr_cnew = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cnew(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), CR.cr.ck0(q), Mc.R.cnew(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cnew(), 0, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.cnew(), 0, lt4, {==}, MvC.cl.reg_set_eq(s2, Mc.R.cnew(), 0, lt3)))))
                              +hr_cj = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cj(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), CR.cr.ck0(q), Mc.R.cj(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cj(), 0, lt5, {==}, MvC.cl.reg_set_eq(s3, Mc.R.cj(), 0, lt4))))
                              +hr_cd = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cd(), 1, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), CR.cr.ck0(q), Mc.R.cd(), 1, lt6, {==}, MvC.cl.reg_set_eq(s4, Mc.R.cd(), 1, lt5)))
                              +hr_ck = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.ck(), CR.cr.ck0(q), lt7, {==}, MvC.cl.reg_set_eq(s5, Mc.R.ck(), CR.cr.ck0(q), lt6))
                              +hr_wh = MvC.cl.reg_set_eq(s6, Mc.R.wh(), cx, lt7)
                              ra.tbind(f, R.Funcs(extra), CR.cr.spine(), Cr.Cir.Stmt.seq{CR.cr.ref_blk(), CR.cr.gen_rest()}, s7, Mv.Budget.c(x, st, s0, 0n),
                                CR.cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), ra.NextA(x, st, s0), Mv.HaltM(x, s0),
                                CR.cr.loop(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, 0n, s7, hwok_7, ef_7, enx_7, hstat_7, hrx_7, hry_7, hrq_7, hH_7, hr_wh, hr_cd, hr_ck, hr_cs, hr_csrc, hr_cnew, hr_cj),
                                +u => p => ra.rest(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, p, hd, hok, hfs, hv, ha))))))))))))))))

def ra.cg(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, sr, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  ra.tseq_nop(f, R.Funcs(extra), Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), sr, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0),
    ra.tif_t(f, R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block(), Cr.Cir.Stmt.nop{}, sr, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 1,
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), sr, 0, 0, hwok, {==}), {==},
      ra.cgb(f, extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, hwok, hd, hok, hfs, hv, ha)))

def ra.after(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, pu: PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy)(u),
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, u, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  match pu:
    case Inl{fh}:
      (+hwok, f1) = fh
      (+efu, f2) = f1
      (+enxu, f3) = f2
      (+hstatu, f4) = f3
      (+hrxu, f5) = f4
      (+hryu, f6) = f5
      (+hrqu, hHu0) = f6
      +hHu : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hHu0
      ra.cg(f, extra, x, st, s0, q, g, a, fs, u, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efu, enxu, hlr, hstatu, hrxu, hryu, hrqu, hHu,
        hwok, hd, hok, hfs, hv, ha)
    case Inr{d}:
      (+w, d1) = d
      (+hrw, d2) = d1
      (+hz, hn) = d2
      ra.at.seq_nop(f, R.Funcs(extra), False{}, Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), u, ra.NextA(x, st, s0), Mv.HaltM(x, s0),
        ra.at.when_no(f, R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block(), u, ra.NextA(x, st, s0), Mv.HaltM(x, s0), U32.is_eq(w, 0),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), u, w, 0, hrw, {==}), hz, ra.next.of_m(x, st, s0, u, hn)))

def ra.tail(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hd: ra.DispatchA(extra, x, s0),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, MvC.cl.redex_call_stmt(), sr, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  +rs = {[Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}] : List<&2, Hp.Rt>}
  +hfixr = MvC.cl.h_fix(x, sr, Lr, rs, fs, [], hHr)
  +ltw = MvC.cl.reg_lt(x, sr, Mc.R.wok(), hfixr, {==})
  +s1 = Lg.St.set(sr, Mc.R.wok(), 0)
  ra.tseq_set(f, funcs, Mc.R.wok(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), CR.cr.psel()), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}},
    sr, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), 0, {==}, ltw,
    ra.tbind(f, funcs, Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), CR.cr.psel()), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, s1, Mv.Budget.c(x, st, s0, 0n), PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), ra.NextA(x, st, s0), Mv.HaltM(x, s0),
      CR.cr.prims(extra, x, st, s0, q, g, a, fs, s1, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1,
        PP.pp.first_set(st, sr, Mc.R.wok(), 0, efr), PP.pp.next_set(st, sr, Mc.R.wok(), 0, enxr), hlr, PP.pp.stat_set(st, sr, Mc.R.wok(), 0, hstatr),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.x(), cx, ltw, {==}, hrx),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.y(), cy, ltw, {==}, hry),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.q(), Mc.Img.quan(q), ltw, {==}, hrq),
        Hp.h.set(x, sr, Lr, rs, fs, [], Mc.R.wok(), 0, hHr, {==}),
        MvC.cl.reg_set_eq(sr, Mc.R.wok(), 0, ltw), 0n, hfs),
      +u => pu => ra.after(f, extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, pu, hd, hok, hfs, hv, ha)))

def ra.call(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hd: ra.DispatchA(extra, x, s0),
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.redex(), sr, ra.NextA(x, st, s0), Mv.HaltM(x, s0)):
  +hcell_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc0 => +_ => +_ => +_ => hc0)
  +eat_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.at(x, sr, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>}, +_ => +e => +_ => +_ => e)
  +etg_x = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, g, eat_x)
  +hok0 = A.am.ok(Hp.Cx.ds(x), False{}, s0, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s0), True{}, ok, {==}))
  +hok = {(%emove0 : {A.AO.ok(Hp.Cx.ds(x), s0, _) == True{} : Bool}; hok0) : {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool}}
  MvC.cl.head_calls_elim(g, Hp.Cx.ds(x), q, a, fs, hc, ra.At(f, R.Funcs(extra), False{}, Mc.M.redex(), sr, ra.NextA(x, st, s0), Mv.HaltM(x, s0)),
    +hne1 => +hne2 => +hne3 => +_ =>
      +tg0 = Hp.Tg(Lg.St.cells(sr), cx)
      +hne1r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.lam()), U32.is_eq(Hp.V.tag(g), Mc.T.lam()), False{},
        MvC.cl.vtag_eq(Mc.T.lam(), {==}, {==}, tg0, g, etg_x), hne1)
      +hne2r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.prj()), U32.is_eq(Hp.V.tag(g), Mc.T.prj()), False{},
        MvC.cl.vtag_eq(Mc.T.prj(), {==}, {==}, tg0, g, etg_x), hne2)
      +hne3r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.mat()), U32.is_eq(Hp.V.tag(g), Mc.T.mat()), False{},
        MvC.cl.vtag_eq(Mc.T.mat(), {==}, {==}, tg0, g, etg_x), hne3)
      ra.redex_skip_mat(f, R.Funcs(extra), sr, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), cx, tg0, hrx, hcell_x, {==}, hne1r, hne2r, hne3r,
        ra.tail(f, extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, hd, hok, hfs, hv, ha)))


# The call cases (M.redex's call path)
# ------------------------------------

def ra.ret.app.call(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool,
  +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool},
  +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  +hc: {Mv.Head.calls(v) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +eterm = Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), A.AF.plug(fr, v), Bk.Term.App{q, v, a}, MvC.cl.kind_app_plug(kind, q, k, v, a, b, hk))
  +emove = MvC.cl.kind_app_move(kind, Hp.Cx.ds(x), q, k, v, a, b, fs, hk, hs)
  +ds = Hp.Cx.ds(x)
  +h12 = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}) && (Bool.not(True{}) || El.Eval.vals(ds, v, False{})), C.Canon.is(A.AS.term(s0)), ok)
  +hafs = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12)
  +hvv = {K.bool.and_r(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12) : {El.Eval.vals(ds, v, False{}) == True{} : Bool}}
  +hfr = K.bool.and_l(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hfs = K.bool.and_r(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +ha = CR.cr.app_ha(kind, ds, q, k, a, b, hk, hs, hfr)
  ra.ret_app_to_redex(f, R.Funcs(extra), x, st, v, kind, q, k, a, b, fs, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), iv, hk, hs,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      ra.call(f, extra, x, st, s0, q, v, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, hd, hfs, hvv, ha))

def ra.ret.fun.call(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool,
  +g: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})):
  +fr = {A.AF{A.FK.fun{}, q, k, g, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +ds = Hp.Cx.ds(x)
  +h12 = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}) && (Bool.not(True{}) || El.Eval.vals(ds, v, False{})), C.Canon.is(A.AS.term(s0)), ok)
  +hafs = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12)
  +hvv = {K.bool.and_r(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12) : {El.Eval.vals(ds, v, False{}) == True{} : Bool}}
  +hfr = K.bool.and_l(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hfs = K.bool.and_r(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hvg = K.bool.and_r(El.Quan.live(q), El.Eval.vals(ds, g, False{}), hfr)
  +ha = K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{}), hvv)
  ra.ret_fun_to_redex(f, R.Funcs(extra), x, st, v, q, k, g, b, fs, 0n, ra.NextA(x, st, s0), Mv.HaltM(x, s0), iv,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      ra.call(f, extra, x, st, s0, q, g, v, fs, sr, Lr, cx, cy, iv, ok, hc, {==}, {==}, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, hd, hfs, hvg, ha))

# M.ret, by the top frame (as round.bend's rd.ret)
# ------------------------------------------------
# App q □ a, not swapped: the redex, by the value v
def ra.redex(+f: Nat, v: Bk.Term, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +kind: A.FK, +q: Bk.Quan, +k: Bool,
  +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}, +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, v, a, fs)) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}), Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})):
  match v:
    case Bk.Term.Var{+i}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Var{i}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Ref{+k0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Ref{k0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Ann{+a0, +b0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Ann{a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Let{+q0, +v0, +f0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Let{q0, v0, f0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Typ{+a0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Typ{a0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Min{+a0, +b0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Min{a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.All{+q0, +a0, +b0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.All{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Lam{+p0, +f0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Lam{p0, f0}, Con{A.AF{kind, q, k, a, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Lam{p0, f0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.need(El.Quan.binds(p0, q, a), A.AS{False{}, A.AM.copy(f0, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}), hok,
        Mv.mv.ret.app.lam(extra, x, st, p0, f0, kind, q, k, a, b, fs, iv, hk, hs)))
    case Bk.Term.App{+q0, +f0, +a0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.App{q0, f0, a0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Sig{+q0, +a0, +b0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Sig{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Tup{+q0, +a0, +b0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Tup{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Prj{+h0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Prj{h0}, Con{A.AF{kind, q, k, a, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Prj{h0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h0}, a, fs), hok,
        Mv.mv.ret.app.prj(extra, x, st, h0, kind, q, k, a, b, fs, iv, hk, hs)))
    case Bk.Term.Enu{+e0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Enu{e0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Lab{+k0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Lab{k0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Mat{+j0, +h0, +m0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Mat{j0, h0, m0}, Con{A.AF{kind, q, k, a, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Mat{j0, h0, m0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j0, h0, m0}, a, fs), hok,
        Mv.mv.ret.app.mat(extra, x, st, j0, h0, m0, kind, q, k, a, b, fs, iv, hk, hs)))
    case Bk.Term.Efq{}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Efq{}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Eql{+a0, +b0, +c0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Eql{a0, b0, c0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Rfl{}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Rfl{}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      ra.ret.app.call(f, extra, x, st, Bk.Term.Rwt{e0, p0, f0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==}, hd)

# App q □ a: swap when q is live and a not KNOWN (sw); else the redex
def ra.app(+f: Nat, sw: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}, +hs: {El.Quan.live(q) && Bool.not(k) == sw : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}},
    A.AM.arg(Hp.Cx.ds(x), sw, q, v, a, fs)) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}), Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})):
  match sw:
    case True{}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.fun{}, q, False{}, v, v}, fs}}}, hok,
        Mv.mv.ret.swap(extra, x, st, v, kind, q, k, a, b, fs, iv, hk, hs)))
    case False{}:
      ra.redex(f, v, extra, x, st, kind, q, k, a, b, fs, iv, ok, hk, hs, hok, hd)

# App q g □: the redex, by the function g
def ra.fun(+f: Nat, g: Bk.Term, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool,
  +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}},
    A.AM.redex(Hp.Cx.ds(x), q, g, v, fs)) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}), Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})):
  match g:
    case Bk.Term.Var{+i}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Var{i}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Ref{+k0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Ref{k0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Ann{+a0, +b0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Ann{a0, b0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Let{+q0, +v0, +f0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Let{q0, v0, f0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Typ{+a0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Typ{a0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Min{+a0, +b0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Min{a0, b0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.All{+q0, +a0, +b0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.All{q0, a0, b0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Lam{+p0, +f0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p0, f0}, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p0, f0}, b}, fs}},
        A.AM.need(El.Quan.binds(p0, q, v), A.AS{False{}, A.AM.copy(f0, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}), hok,
        Mv.mv.ret.fun.lam(extra, x, st, v, q, k, p0, f0, b, fs, iv)))
    case Bk.Term.App{+q0, +f0, +a0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.App{q0, f0, a0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Sig{+q0, +a0, +b0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Sig{q0, a0, b0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Tup{+q0, +a0, +b0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Tup{q0, a0, b0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Prj{+h0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h0}, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h0}, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h0}, v, fs), hok,
        Mv.mv.ret.fun.prj(extra, x, st, v, q, k, h0, b, fs, iv)))
    case Bk.Term.Enu{+e0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Enu{e0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Lab{+k0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Lab{k0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Mat{+j0, +h0, +m0}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j0, h0, m0}, b}, fs}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j0, h0, m0}, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j0, h0, m0}, v, fs), hok,
        Mv.mv.ret.fun.mat(extra, x, st, v, q, k, j0, h0, m0, b, fs, iv)))
    case Bk.Term.Efq{}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Efq{}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Eql{+a0, +b0, +c0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Eql{a0, b0, c0}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Rfl{}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Rfl{}, b, fs, iv, ok, {==}, hd)
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      ra.ret.fun.call(f, extra, x, st, v, q, k, Bk.Term.Rwt{e0, p0, f0}, b, fs, iv, ok, {==}, hd)

# M.ret (past the mode's test), by the top frame
def ra.ret(+f: Nat, fs: List<&2, A.AF>, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term,
  +iv: {R.MInv(x, st, A.AS{True{}, v, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, fs}) == True{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, fs}, A.AM.back(Hp.Cx.ds(x), v, fs)) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, fs})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, fs}), Mv.HaltM(x, A.AS{True{}, v, fs})):
  match fs:
    case Nil{}:
      ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, []}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, []}, A.AM.out(Pg.Program.unbytes(v)), hok,
        Mv.mv.out(extra, x, st, v, iv)))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      match kind:
        case A.FK.arg{}:
          ra.app(f, Bool.and(El.Quan.live(q), Bool.not(k)), extra, x, st, v, A.FK.arg{}, q, k, a, b, rest, iv, ok, {==}, {==}, hok, hd)
        case A.FK.val{}:
          ra.app(f, Bool.and(El.Quan.live(q), Bool.not(k)), extra, x, st, v, A.FK.val{}, q, k, a, b, rest, iv, ok, {==}, {==}, hok, hd)
        case A.FK.fun{}:
          ra.fun(f, a, extra, x, st, v, q, k, b, rest, iv, ok, hok, hd)
        case A.FK.let{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, a, b}, rest}},
            A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(a, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), rest}), hok,
            Mv.mv.ret.let(extra, x, st, v, q, k, a, b, rest, iv)))
        case A.FK.tupb{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupa{}, q, False{}, v, v}, rest}}}, hok,
            Mv.mv.ret.tupb(extra, x, st, v, q, k, a, b, rest, iv)))
        case A.FK.tupa{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, rest}}, hok,
            Mv.mv.ret.tupa(extra, x, st, v, q, k, a, b, rest, iv, ok)))
        case A.FK.rwt{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, a, b}, rest}},
            A.AM.need(A.AM.is_rfl(v), A.AS{False{}, b, rest}), hok,
            Mv.mv.ret.rwt(extra, x, st, v, q, k, a, b, rest, iv)))
        case A.FK.minb{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v}, rest}}}, hok,
            Mv.mv.ret.minb(extra, x, st, v, q, k, a, b, rest, iv)))
        case A.FK.mina{}:
          ra.at_m(f, extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, rest}}, MvC.rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, rest}},
            A.AM.meet(El.Eval.meet(a, v), rest), hok,
            Mv.mv.ret.mina(extra, x, st, v, q, k, a, b, rest, iv)))

# The round
# ---------


# The round
# ---------

def ra.go(+f: Nat, r: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{r, t, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{r, t, fs}) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{r, t, fs})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.Mach.round(), st, ra.NextA(x, st, A.AS{r, t, fs}), Mv.HaltM(x, A.AS{r, t, fs})):
  match r:
    case False{}:
      +em = MvRd.rd.mb(Lg.Reg(st, Mc.R.mode()), 0, K.bool.and_l(R.MInv.mode(st, False{}),
        Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv))
      ra.at.if_t(f, R.Funcs(extra), False{}, Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), Mc.M.ev(), Mc.M.ret(), st,
        ra.NextA(x, st, A.AS{False{}, t, fs}), Mv.HaltM(x, A.AS{False{}, t, fs}), 1, MvRd.rd.c0(st, em), {==},
        ra.at_m(f, extra, Mc.M.ev(), x, st, A.AS{False{}, t, fs}, MvRd.rd.ev(Mv.Val(st), extra, x, st, t, fs, iv, ok, {==})))
    case True{}:
      +s = {A.AS{True{}, t, fs} : A.AS}
      +hok = A.am.ok(Hp.Cx.ds(x), False{}, s, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s), True{}, ok, {==}))
      +em = MvRd.rd.mb(Lg.Reg(st, Mc.R.mode()), 1, K.bool.and_l(R.MInv.mode(st, True{}),
        Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv))
      ra.at.if_f(f, R.Funcs(extra), False{}, Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), Mc.M.ev(), Mc.M.ret(), st,
        ra.NextA(x, st, A.AS{True{}, t, fs}), Mv.HaltM(x, A.AS{True{}, t, fs}), 0, MvRd.rd.c1(st, em), {==},
        ra.ret(f, fs, extra, x, st, t, iv, ok, hok, hd))

# the round, at any fuel f
def ra.round.sim.any(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS,
  +iv: {R.MInv(x, st, s) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s) == True{} : Bool},
  hd: ra.DispatchA(extra, x, s), +f: Nat) ->
  ra.Safe(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, Mc.Mach.round(), st), ra.NextA(x, st, s), Mv.HaltM(x, s)):
  match s:
    case A.AS{+r, +t, +fs}:
      ra.go(f, r, extra, x, st, t, fs, iv, ok, hd)
