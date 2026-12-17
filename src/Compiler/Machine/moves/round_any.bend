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
  ?TODO

def ra.ret.fun.call(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool,
  +g: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  hd: ra.DispatchA(extra, x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})) ->
  ra.At(f, R.Funcs(extra), False{}, Mc.M.ret(), st, ra.NextA(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})):
  ?TODO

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
