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
  Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Me.Budget(x, st, s), NextM(x, st, s), HaltM(x, s))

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
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    NextM(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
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
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
    NextM(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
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
