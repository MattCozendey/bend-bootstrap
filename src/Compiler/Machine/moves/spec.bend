# compiler: layer B7, the moves of the machine
# ============================================
#
# One round of the main loop (Mach.round: M.ev in mode 0, M.ret in mode 1)
# moves as the abstract machine says (am/spec.bend's AM.move / AO.ok_multi):
# from a state that MInv finds for the abstract state s (routines/spec.bend),
# it goes on to a state that MInv finds for a valid next state s2 (1 or more
# canonical steps, or an admin move), or it halts as a valid halt says, with
# its bytes as output; it runs out of memory only below its Budget
# (memory/spec.bend). round.sim says so for every round and any extra helper
# functions (R.Funcs(extra)); it follows from one law per move (mv.*) and the
# mode's test (moves/round.bend proves it). inv.vb / inv.val: a focus flagged
# VALUE or with the table's former bit (including compact values) is a value.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me

# The outcome of a round
# ----------------------

# the focus cell's VALUE flag
def Vb(+st: Cr.Cir.State) -> Bool:
  Hp.Fl(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus()), Mc.F.value())

# the focus cell is returned immediately by M.ev: VALUE flag or table former
# bit (covers all formers and compact values T.word/T.u32/T.nat/T.con)
def Val(+st: Cr.Cir.State) -> Bool:
  Vb(st) || Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())))

def Next.is(+x: Hp.Cx, o: A.AO, +st2: Cr.Cir.State) -> Bool:
  match o:
    case A.AO.next{s}:
      R.MInv(x, st2, s)
    case A.AO.halt{_, _}:
      False{}

# a round that goes on keeps the own cells within the larger of those before
# it and its Need, and makes no STATIC cell
def Next.mem(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st2: Cr.Cir.State) -> Bool:
  Nat.is_le(Me.Stat(st2), Me.Stat(st)) &&
    Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s)))

# a round goes on to a state that MInv finds for the move's next state, with
# the memory bounds of Next.mem
def Next(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, o: A.AO) -> Cr.Cir.State -> Type:
  st2 => {Next.is(x, o, st2) && Next.mem(x, st, s, st2) == True{} : Bool}

def Halt.is(o: A.AO, +k: U32, +st2: Cr.Cir.State) -> Bool:
  match o:
    case A.AO.next{_}:
      False{}
    case A.AO.halt{+j, out}:
      U32.is_eq(k, j) && (Bool.not(U32.is_eq(j, 0)) || Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out))

# a round halts as the move halts: its status, and for the status 0 the
# move's bytes as the output (kept last first)
def Halt(o: A.AO) -> U32 -> Cr.Cir.State -> Type:
  k => st2 => {Halt.is(o, k, st2) == True{} : Bool}

# a round goes on to a state that MInv finds for some next state s2 reachable
# by a valid multi-step move (AO.ok_multi), with the memory bounds of Next.mem
def NextM(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS) -> Cr.Cir.State -> Type:
  st2 => &s2:A.AS -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) &
    {R.MInv(x, st2, s2) && Next.mem(x, st, s, st2) == True{} : Bool}

# a round halts as some valid multi-step halt move says (AO.ok_multi)
def HaltM(+x: Hp.Cx, +s: A.AS) -> U32 -> Cr.Cir.State -> Type:
  k => st2 => &out:List<&2, Word(8n)> -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.halt{k, out}) &
    {Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}

# a frame of an application's argument: App q □ a, known or not
def Kind.is_app(k: A.FK) -> Bool:
  match k:
    case A.FK.arg{}:
      True{}
    case A.FK.val{}:
      True{}
    case _:
      False{}

# a function whose redex is a call (M.redex past its λ, Prj and Mat cases)
def Head.calls(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, _}:
      False{}
    case Bk.Term.Prj{_}:
      False{}
    case Bk.Term.Mat{_, _, _}:
      False{}
    case _:
      True{}

# M.call's second loop: the arguments left, reversed onto the chain at wh,
# become frames App q □ t, the last one first (its text as in M.call)
def Call.frames() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.wh()), Mc.M.c(0)), Mc.M.do([
    Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wh())),
    Mc.M.set(Mc.R.wh(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known()))),
      Mc.M.f(2n, Mc.M.g(Mc.R.wa())), Mc.M.c(0)),
    Mc.M.release(Mc.R.wa())]))

# the registers that Call.frames writes
def Call.frames.scr() -> List<&2, Nat>:
  [Mc.R.wa(), Mc.R.wh(), Mc.R.fr(), Mc.R.sp()]

# the frames of the arguments ys pushed in order on fs (so the last on top)
def Call.fs(ys: List<&2, A.Ag>, fs: List<&2, A.AF>) -> List<&2, A.AF>:
  match ys:
    case Nil{}:
      fs
    case Con{A.Ag{q, k, +t}, rest}:
      Call.fs(rest, Con{A.AF{A.FK.val{}, q, k, t, t}, fs})

# The codegen dispatch at M.redex's call (FN.cg_dispatch)
# -------------------------------------------------------
#
# M.redex's call path reads the field 3 cm of the head Ref cell of the spine:
# when its id (bits 8 to 20) is not 0 and its arity (bits 21 to 23) and mask
# of live parameters (bits 24 to 29) are those of the call, it takes the
# arguments' cells (at most 4), drops the redex's, and calls FN.cg_dispatch.
# The machine does not prove what FN.cg_dispatch does: Dispatch is a premise
# of the call laws and of round.sim (the codegen layer proves it from its
# DispatchOk; the VM invariant leaves the bits above cm's prim id free).

def Disp.id(+cm: U32) -> U32:
  U32.and(U32.shrn(cm, 8n), 8191)

def Disp.ar(+cm: U32) -> U32:
  U32.and(U32.shrn(cm, 21n), 7)

def Disp.qm(+cm: U32) -> U32:
  U32.and(U32.shrn(cm, 24n), 63)

# M.redex's count of the arguments of the spine g, from n (1: the redex's own)
def Disp.cd(g: Bk.Term, +n: U32) -> U32:
  match g:
    case Bk.Term.App{_, f, _}:
      Disp.cd(f, U32.add(n, 1))
    case _:
      n

# M.redex's mask of the live arguments of the spine g, from m (the redex's own
# bit): each App shifts it and adds its bit, so the first argument is bit 0
def Disp.ck(g: Bk.Term, +m: U32) -> U32:
  match g:
    case Bk.Term.App{+p, f, _}:
      Disp.ck(f, U32.or(U32.shln(m, 1n), Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0))))
    case _:
      m

# the register of the argument i of FN.cg_dispatch's call
def Disp.reg(i: Nat) -> Nat:
  match i:
    case 0n:
      Mc.R.cs()
    case 1n:
      Mc.R.csrc()
    case 2n:
      Mc.R.cnew()
    case _:
      Mc.R.cj()

# the arguments ys, from the i-th, as the owned roots of their registers
def Disp.rts(+st: Cr.Cir.State, ys: List<&2, A.Ag>, +i: Nat) -> List<&2, Hp.Rt>:
  match ys:
    case Nil{}:
      []
    case Con{A.Ag{_, _, +t}, rest}:
      Con{Hp.Rt{Lg.St.reg(st, Disp.reg(i)), 0n, t}, Disp.rts(st, rest, 1n+i)}

# the quantity of an argument cell that a BAILOUT rebuilds: its mask's bit
def Disp.q(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q0{}
    case Bk.Quan.Q1{}:
      Bk.Quan.Q1{}
    case Bk.Quan.Q2{}:
      Bk.Quan.Q1{}

def Disp.ags(ys: List<&2, A.Ag>) -> List<&2, A.Ag>:
  match ys:
    case Nil{}:
      []
    case Con{A.Ag{q, k, t}, rest}:
      Con{A.Ag{Disp.q(q), k, t}, Disp.ags(rest)}

def Disp.waits(w: A.AW) -> Bool:
  match w:
    case A.AW.waits{}:
      True{}
    case _:
      False{}

# a BAILOUT's M.call (partial: halt 2) on the rebuilt arguments xs of the
# def m: it does not wait, and its move is o
def Disp.bail(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +xs: List<&2, A.Ag>, +p: A.AS, +fs: List<&2, A.AF>, +o: A.AO) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Bk.Def{_, _, +v, _}}:
      {Disp.waits(A.AM.walk(ds, v, [], xs)) == False{} : Bool} &
        {A.AM.call(A.AM.walk(ds, v, [], xs), p, fs) == o : A.AO}

# the call statement
def Disp.call() -> Cr.Cir.Stmt:
  Mc.M.fn_call(Mc.FN.cg_dispatch(), [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())],
    [Mc.R.wok(), Mc.R.n()], True{})

# the state sd before the call: H with the arguments (the spine args of the
# redex App q g a) as owned roots and the frames fs (Hp.ImgOK pins the image's
# Ref meta), the id of cm in t1, cm's id not 0 and its arity and mask the call's
def Disp.at(+x: Hp.Cx, +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cm: U32) -> Bool:
  Hp.H(x, sd, L, Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) &&
    U32.is_eq(Lg.St.reg(sd, Mc.R.t1()), Disp.id(cm)) && U32.is_ne(Disp.id(cm), 0) &&
    U32.is_eq(Disp.cd(g, 1), Disp.ar(cm)) &&
    U32.is_eq(Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Disp.qm(cm)) &&
    Nat.is_le(List.length(&2, A.Ag, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])), 4n)

# after the call: the caller's registers but wok and n, the image, memory
# within cap (Bound.fin's MemOk)
def Disp.keep(+x: Hp.Cx, +sd: Cr.Cir.State, +sd2: Cr.Cir.State, +L2: List<&2, U32>, +cap: Nat) -> Bool:
  R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(sd, sd2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(sd2), R.Stat(sd))

# the outcome of the call, by its status in wok: 1 a value v in n, a step or
# more from s0; 2 a term u in n to evaluate, a step or more from s0, or both
# stuck (Bound.any; the codegen's TermBound excludes it for Bound.fin); 3 stuck
# (s0 halts with 2); 4 BAILOUT: the arguments are owned again, no more live
# cells, and M.call on them as the mask rebuilds them moves as s0 does
def Disp.post.of(code: Nat, +x: Hp.Cx, +s0: A.AS, +cap: Nat, +sd: Cr.Cir.State, +L: List<&2, U32>,
  +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +k: List<&2, Word(8n)>, +sd2: Cr.Cir.State) -> Type:
  match code:
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, v}], fs, []) && Disp.keep(x, sd, sd2, L2, cap) == True{} : Bool} &
        A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, v, fs}})
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, u}], fs, []) && Disp.keep(x, sd, sd2, L2, cap) == True{} : Bool} &
        Or(A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{False{}, u, fs}}),
          Stuck(Hp.Cx.ds(x), A.AS.term(s0)) & Stuck(Hp.Cx.ds(x), A.AS.term(A.AS{False{}, u, fs})))
    case 3n:
      A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.halt{2, []})
    case 4n:
      &L2:List<&2, U32> ->
        {Hp.H(x, sd2, L2, Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) && Disp.keep(x, sd, sd2, L2, cap) &&
          Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool} &
        Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
          A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs))
    case _:
      Empty

# a Ref cell (of the image, under H) with an id in its field 3 has at most 4
# parameters
def Disp.Small(+x: Hp.Cx) -> Type:
  @+sd:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+cr:U32 -> @+k:List<&2, Word(8n)> ->
  @+hh:{Hp.H(x, sd, L, rs, fs, chs) == True{} : Bool} ->
  @+hr:{Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} ->
  @+hi:{U32.is_ne(Disp.id(Hp.Fd(3n, Lg.St.cells(sd), cr)), 0) == True{} : Bool} ->
  {U32.is_le(Disp.ar(Hp.Fd(3n, Lg.St.cells(sd), cr)), 4) == True{} : Bool}

# FN.cg_dispatch called by M.redex in a round of s0, at the redex
# App q g a in the frames fs (the move of s0; fs ok, g a value, a a value when
# live), g's head the Ref k of the cell cr whose field 3 is cm: no trap, out of
# memory only below cap's bytes
def Disp.Run(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s0: A.AS, +cap: Nat) -> Type:
  @+sd:Cr.Cir.State -> @+L:List<&2, U32> -> @+fs:List<&2, A.AF> ->
  @+q:Bk.Quan -> @+g:Bk.Term -> @+a:Bk.Term -> @+k:List<&2, Word(8n)> -> @+cr:U32 ->
  @+et:{A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term} ->
  @+em:{A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO} ->
  @+eh:{El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} ->
  @+hfs:{A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool} ->
  @+hv:{El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool} ->
  @+ha:{Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool} ->
  @+hr:{Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} ->
  @+hd:{Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), cr)) == True{} : Bool} ->
  Lg.Tot.with(R.Funcs(extra), Disp.call(), sd, I.Cells.bytes(Hp.Cx.fi(x), cap),
    sd2 => Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k, sd2), Lg.No)

def Dispatch(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s0: A.AS, +cap: Nat) -> Type:
  Disp.Small(x) & Disp.Run(extra, x, s0, cap)

# A round with the dispatch's memory
# ----------------------------------

# a round's budget when FN.cg_dispatch may take up to cap cells (as Codegen's
# CgBudget)
def Budget.c(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat) -> Nat:
  Nat.max(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s))

# Next.mem, with up to cap own cells
def Next.memc(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +st2: Cr.Cir.State) -> Bool:
  Nat.is_le(Me.Stat(st2), Me.Stat(st)) &&
    Nat.is_le(Me.Mem.cells(st2), Nat.max(Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s)), cap))

# t runs, some steps, to a term that is no value and has no step (as
# Codegen's Eval.stuck)
def Stuck(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Type:
  &k:Nat -> &u:Bk.Term ->
    {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} &
    {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}

# NextM, with Next.memc; or, after a dispatch's EVAL on a stuck call, a state
# s2 (ok0) whose term is stuck, from a stuck term
def NextMC(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat) -> Cr.Cir.State -> Type:
  st2 => Or(&s2:A.AS -> A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) &
      {R.MInv(x, st2, s2) && Next.memc(x, st, s, cap, st2) == True{} : Bool},
    &s2:A.AS -> {R.MInv(x, st2, s2) && A.AS.ok0(Hp.Cx.ds(x), s2) && Next.memc(x, st, s, cap, st2) == True{} : Bool} &
      Stuck(Hp.Cx.ds(x), A.AS.term(s2)) & Stuck(Hp.Cx.ds(x), A.AS.term(s)))

# Laws
# ----

# LAW: one round of the main loop makes a valid multi-step move (AO.ok_multi)
law round.sim:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +s: A.AS
  for +iv: {R.MInv(x, st, s) == True{} : Bool}
  for +ok: {A.AS.ok0(Hp.Cx.ds(x), s) == True{} : Bool}
  for +cap: Nat
  for hd: Dispatch(extra, x, s, cap)
  Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Budget.c(x, st, s, cap), NextMC(x, st, s, cap), HaltM(x, s))

# LAW: the focus' VALUE flag is only on a value
law inv.vb:
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +s: A.AS
  for +iv: {R.MInv(x, st, s) == True{} : Bool}
  {Bool.not(Vb(st)) || El.Eval.vals(Hp.Cx.ds(x), A.AS.focus(s), False{}) == True{} : Bool}

# LAW: Val(st) (VALUE flag or table former bit) is only on a value
law inv.val:
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +s: A.AS
  for +iv: {R.MInv(x, st, s) == True{} : Bool}
  {Bool.not(Val(st)) || El.Eval.vals(Hp.Cx.ds(x), A.AS.focus(s), False{}) == True{} : Bool}

# Laws: mode 0 (M.ev)
# -------------------

# LAW: mode 0, a focus flagged VALUE or with the table's former bit (Val): it
# is returned, mode 1
law mv.ev.val:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +t: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}
  for +hv: {Val(st) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, t, fs}),
    Next(x, st, A.AS{False{}, t, fs}, A.AO.next{A.AS{True{}, t, fs}}),
    Halt(A.AO.next{A.AS{True{}, t, fs}}))

# LAW: mode 0, the focus Var i, not Val: no step, halt 2
law mv.ev.var:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +i: Nat
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Var{i}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Var{i}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Var{i}, fs}, A.AO.halt{2, []}), Halt(A.AO.halt{2, []}))

# LAW: mode 0, the focus App q f a, not Val: f, in the frame App q □ a
law mv.ev.app:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +q: Bk.Quan
  for +f: Bk.Term
  for +a: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.App{q, f, a}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.App{q, f, a}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.App{q, f, a}, fs}, A.AO.next{A.AS{False{}, f, Con{A.AF{A.FK.arg{}, q, False{}, a, a}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, f, Con{A.AF{A.FK.arg{}, q, False{}, a, a}, fs}}}))

# LAW: mode 0, the focus Ref k, not Val: the call of k's body on no argument
# (M.ev.ref: taking body waits, closed value fast path returns directly in
# mode 1, else M.call on 0 args)
law mv.ev.ref:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +k: List<&2, Word(8n)>
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Ref{k}, fs}) == True{} : Bool}
  for +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, Bk.Term.Ref{k}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Ref{k}, fs}),
    NextM(x, st, A.AS{False{}, Bk.Term.Ref{k}, fs}),
    HaltM(x, A.AS{False{}, Bk.Term.Ref{k}, fs}))

# LAW: mode 0, the focus Ann a b, not Val: a, a step
law mv.ev.ann:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Ann{a, b}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Ann{a, b}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Ann{a, b}, fs}, A.AO.next{A.AS{False{}, a, fs}}),
    Halt(A.AO.next{A.AS{False{}, a, fs}}))

# LAW: mode 0, the focus Let q v f with q live, not Val: v, in the frame
# Let q □ f
law mv.ev.let:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +q: Bk.Quan
  for +v: Bk.Term
  for +f: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  for +hq: {El.Quan.live(q) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}, A.AO.next{A.AS{False{}, v, Con{A.AF{A.FK.let{}, q, False{}, f, f}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, v, Con{A.AF{A.FK.let{}, q, False{}, f, f}, fs}}}))

# LAW: mode 0, the focus Let q v f with q not live, not Val: f with v put in
# (its copy), a step
law mv.ev.unlet:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +q: Bk.Quan
  for +v: Bk.Term
  for +f: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  for +hq: {El.Quan.live(q) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}))

# LAW: mode 0, the focus Tup q a b with q live, not Val (so Tg == T.tup): a,
# in the frame Tup q □ b
law mv.ev.tup:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +q: Bk.Quan
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  for +hq: {El.Quan.live(q) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}, A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, q, False{}, b, b}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupb{}, q, False{}, b, b}, fs}}}))

# LAW: mode 0, the focus Tup q a b with q not live, not Val (so Tg == T.tup):
# b, in the frame Tup q a □
law mv.ev.tup0:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +q: Bk.Quan
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  for +hq: {El.Quan.live(q) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Tup{q, a, b}, fs}, A.AO.next{A.AS{False{}, b, Con{A.AF{A.FK.tupa{}, q, False{}, a, a}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, b, Con{A.AF{A.FK.tupa{}, q, False{}, a, a}, fs}}}))

# LAW: mode 0, the focus Rwt e P f, not Val: e, in the frame Rwt □ P f
law mv.ev.rwt:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +e: Bk.Term
  for +P: Bk.Term
  for +f: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Rwt{e, P, f}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Rwt{e, P, f}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Rwt{e, P, f}, fs}, A.AO.next{A.AS{False{}, e, Con{A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, P, f}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, e, Con{A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, P, f}, fs}}}))

# LAW: mode 0, the focus Min a b, not Val: a, in the frame Min □ b
law mv.ev.min:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Min{a, b}, fs}) == True{} : Bool}
  for +hv: {Val(st) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Min{a, b}, fs}),
    Next(x, st, A.AS{False{}, Bk.Term.Min{a, b}, fs}, A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b, b}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b, b}, fs}}}))

# Laws: mode 1 (M.ret)
# --------------------

# LAW: mode 1 with no frame, the value v: M.out, halt 0 with v's bytes, or 2
law mv.out:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +iv: {R.MInv(x, st, A.AS{True{}, v, []}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, []}),
    Next(x, st, A.AS{True{}, v, []}, A.AM.out(Pg.Program.unbytes(v))),
    Halt(A.AM.out(Pg.Program.unbytes(v))))

# LAW: mode 1, the value v into App q □ a (KNOWN k), q live and a not KNOWN:
# a, to evaluate, in the frame App q v □ (M.swap)
law mv.ret.swap:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +kind: A.FK
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +hk: {Kind.is_app(kind) == True{} : Bool}
  for +hs: {El.Quan.live(q) && Bool.not(k) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.fun{}, q, False{}, v, v}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.fun{}, q, False{}, v, v}, fs}}}))

# LAW: mode 1, the value Lam p f into App q □ a, not swapped: f with a put in
# (its copy), a step, when p binds a at q; else halt 2
law mv.ret.app.lam:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +p: Bk.Quan
  for +f: Bk.Term
  for +kind: A.FK
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, Bk.Term.Lam{p, f}, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +hk: {Kind.is_app(kind) == True{} : Bool}
  for +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, Bk.Term.Lam{p, f}, Con{A.AF{kind, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, Bk.Term.Lam{p, f}, Con{A.AF{kind, q, k, a, b}, fs}},
      A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))

# LAW: mode 1, the value Prj h into App q □ a, not swapped: the redex
# (AM.redex: on a pair, h in the frames of its fields; else halt 2)
law mv.ret.app.prj:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +h: Bk.Term
  for +kind: A.FK
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, Bk.Term.Prj{h}, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +hk: {Kind.is_app(kind) == True{} : Bool}
  for +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, Bk.Term.Prj{h}, Con{A.AF{kind, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, Bk.Term.Prj{h}, Con{A.AF{kind, q, k, a, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)),
    Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)))

# LAW: mode 1, the value Mat j h m into App q □ a, not swapped: the redex
# (AM.redex: on a label, h when it is j's, else m on it; else halt 2)
law mv.ret.app.mat:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +j: List<&2, Word(8n)>
  for +h: Bk.Term
  for +m: Bk.Term
  for +kind: A.FK
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, Bk.Term.Mat{j, h, m}, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +hk: {Kind.is_app(kind) == True{} : Bool}
  for +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, Bk.Term.Mat{j, h, m}, Con{A.AF{kind, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, Bk.Term.Mat{j, h, m}, Con{A.AF{kind, q, k, a, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, a, fs)),
    Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, a, fs)))

# LAW: mode 1, any other value v into App q □ a, not swapped: native primitive
# fast path (M.prim1/M.prim2) or call of the head of v's spine (AO.ok_multi)
law mv.ret.app.call:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +kind: A.FK
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool}
  for +hk: {Kind.is_app(kind) == True{} : Bool}
  for +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool}
  for +hc: {Head.calls(v) == True{} : Bool}
  for +cap: Nat
  for hd: Dispatch(extra, x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, cap)
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Budget.c(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, cap),
    NextMC(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, cap),
    HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}))

# LAW: mode 1, the value v into App q (Lam p f) □: f with v put in (its
# copy), a step, when p binds v at q; else halt 2
law mv.ret.fun.lam:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +p: Bk.Quan
  for +f: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p, f}, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p, f}, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p, f}, b}, fs}},
      A.AM.need(El.Quan.binds(p, q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})),
    Halt(A.AM.need(El.Quan.binds(p, q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})))

# LAW: mode 1, the value v into App q (Prj h) □: the redex
law mv.ret.fun.prj:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +h: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h}, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h}, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h}, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, v, fs)),
    Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, v, fs)))

# LAW: mode 1, the value v into App q (Mat j h m) □: the redex
law mv.ret.fun.mat:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +j: List<&2, Word(8n)>
  for +h: Bk.Term
  for +m: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j, h, m}, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j, h, m}, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j, h, m}, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, v, fs)),
    Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, v, fs)))

# LAW: mode 1, the value v into App q g □, any other g: native primitive fast
# path (M.prim1/M.prim2) or call of the head of g's spine (AO.ok_multi)
law mv.ret.fun.call:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +g: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool}
  for +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool}
  for +hc: {Head.calls(g) == True{} : Bool}
  for +cap: Nat
  for hd: Dispatch(extra, x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}, cap)
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Budget.c(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}, cap),
    NextMC(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}, cap),
    HaltM(x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}))

# LAW: mode 1, the value v into Let q □ f: f with v put in (its copy), a step,
# when q may hold v; else halt 2
law mv.ret.let:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +f: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}},
      A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})),
    Halt(A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})))

# LAW: mode 1, the value v into Tup q □ b: b, to evaluate, in the frame
# Tup q v □ (M.swap)
law mv.ret.tupb:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, fs}}, A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupa{}, q, False{}, v, v}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupa{}, q, False{}, v, v}, fs}}}))

# LAW: mode 1, the value v into Tup q a □: the value Tup q a v
law mv.ret.tupa:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool}
  for +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}))

# LAW: mode 1, the value v into Rwt □ P f: f, a step, when v is Rfl; else
# halt 2
law mv.ret.rwt:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +P: Bk.Term
  for +f: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}, A.AM.need(A.AM.is_rfl(v), A.AS{False{}, f, fs})),
    Halt(A.AM.need(A.AM.is_rfl(v), A.AS{False{}, f, fs})))

# LAW: mode 1, the value v into Min □ b: b, to evaluate, in the frame Min v □
# (M.swap)
law mv.ret.minb:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, fs}}, A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v}, fs}}}),
    Halt(A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v}, fs}}}))

# LAW: mode 1, the value v into Min a □: their meet, a step; halt 2 when there
# is none
law mv.ret.mina:
  for +extra: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +v: Bk.Term
  for +q: Bk.Quan
  for +k: Bool
  for +a: Bk.Term
  for +b: Bk.Term
  for +fs: List<&2, A.AF>
  for +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, fs}}) == True{} : Bool}
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, fs}}),
    Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, fs}}, A.AM.meet(El.Eval.meet(a, v), fs)),
    Halt(A.AM.meet(El.Eval.meet(a, v), fs)))

# Laws: M.call's loop to frames
# -----------------------------

# LAW: Call.frames, from the chain at wh of the arguments ys: each becomes a
# frame (its term's pointer moves from the argument cell to the frame), the
# argument cells are free; wh is 0. Between a push and its release two cells
# point to one term of count 1, so push.spec cannot step it: one law for the
# loop. At most one more live cell at any time
law call.frames:
  for +funcs: List<&2, Cr.Cir.Func>
  for +x: Hp.Cx
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +rs: List<&2, Hp.Rt>
  for +fs: List<&2, A.AF>
  for +chs: List<&2, Hp.Ch>
  for +c: U32
  for +ys: List<&2, A.Ag>
  for +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, ys}, chs}) == True{} : Bool}
  for +hw: {Lg.Reg(st, Mc.R.wh()) == Some{c} : Maybe<&2, U32>}
  Lg.Tot.with(funcs, Call.frames(), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Call.fs(ys, fs), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
      R.Same(st, st2, Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
      R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
    Lg.No)
