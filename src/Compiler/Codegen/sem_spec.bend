# compiler: semantic simulation specification for Codegen
# =======================================================
#
# Contracts connecting Codegen/impl.bend (compiled Cir.Funcs + meta-annotated
# static image) to Eval/impl.bend and Machine/heap/spec.bend:
#   1. Codegen-aware heap invariant (CgH / ImgOK / V.tm parameterized by meta
#      and an explicit caller frame pointer sp, for in_func = True callee frames).
#   2. Unified execution judgment (Exec) over Bound (any = partial correctness
#      for all fuel; fin{n, s, cap} = total termination + memory cap when Eval
#      reaches a normal form within n steps and peak term size s).
#   3. Environment, ownership, parameter, and scrutinee invariants (EnvOk,
#      OwnedOk, ParamsOk, ScrutOk, CtxOk).
#   4. Simulation contracts: FuncOk (compiled Cir.Func), NonTailPost / TailPost
#      (Cg.expr & Cg.tree), ArgsPost (Cg.ETask.args), and DispatchOk
#      (Cg.make_dispatch).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ./impl.bend as Cg
import ./spec.bend as S

# 1. Codegen-aware heap view & invariant (parameterized by meta, nregs, sp)
# -------------------------------------------------------------------------

# field 3 of a static Ref{k} cell: 0 (I.ref_main) or meta's entry for k
def V.ref.meta(+meta: Mc.Img.Trie, +n3: U32, k: List<&2, Word(8n)>) -> Bool:
  U32.is_zero(n3) || U32.is_eq(n3, Mc.Img.trie.find(meta, k))

def V.leaf.ok(+x: Hp.Cx, +meta: Mc.Img.Trie, +z: Bool, +n: U32, +n3: U32, +d: Nat, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{+i}:
      Bool.pick(Bool, z, Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(n)))
    case Bk.Term.Ref{+k}:
      U32.is_eq(n, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) && V.ref.meta(meta, n3, k)
    case Bk.Term.Lab{k}:
      U32.is_eq(n, Mc.Img.id(Hp.Cx.ks(x), k, 0))
    case Bk.Term.Mat{k, _, _}:
      U32.is_eq(n, Mc.Img.id(Hp.Cx.ks(x), k, 0))
    case _:
      True{}

def V.chk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term) -> Bool:
  Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
    Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c)

def V.keep(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat) -> Maybe<&2, Bk.Term>:
  match zero r:
    case False{} Some{+t}:
      Bool.pick(Maybe<&2, Bk.Term>, V.chk(x, meta, m, c, d, t), Some{t}, None{})
    case _ _:
      None{}

def V.tm(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat) -> Maybe<&2, Bk.Term>:
  match g:
    case 0n:
      None{}
    case 1n:
      V.keep(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{},
          e => None{},
          tg => d1 => d2 => k => None{}),
        x, meta, m, c, d)
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      V.keep(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
          e => V.tm(1n+f2, x, meta, m, p, e),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
            V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
        x, meta, m, c, d)

def V.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +d: Nat) -> Maybe<&2, Bk.Term>:
  V.tm(U32.to_nat(Lg.St.next(st)), x, meta, Lg.St.cells(st), c, d)

def V.held.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term) -> Bool:
  Hp.V.is(V.at(x, meta, st, c, d), t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d)

def ImgOK.at(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term) -> Bool:
  Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(V.tm(g, x, meta, m, c, 0n), t) && Hp.ImgOK.within(Hp.V.cells(g, m, c), x)

def ImgOK.lab(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>) -> Bool:
  U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i) && ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k})

def ImgOK.fixed(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) &&
    ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) &&
    ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) &&
    ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) &&
    ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) &&
    ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) &&
    ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) &&
    ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) &&
    ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()})

def ImgOK.bodies(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32) -> Bool:
  match dl:
    case Nil{}:
      Hp.ImgOK.low(x, m)
    case Con{Bk.Def{_, _, +v, _}, rest}:
      Bool.not(U32.is_zero(at)) && U32.is_le(at, Hp.Cx.im(x)) && ImgOK.at(g, x, meta, m, at, v) &&
        ImgOK.bodies(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)))

def ImgOK(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  U32.is_le(307, Hp.Cx.im(x)) && ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) &&
    ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.I.book())

def Fix(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State) -> Bool:
  ImgOK(x, meta, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_le(nregs, Lg.St.nregs(st)) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) &&
    (U32.is_zero(Lg.St.free(st)) ||
      Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)))

def Room(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>) -> Bool:
  Hp.Part(x, st, L) && Fix(x, meta, nregs, st)

def Rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{Hp.Rt{+c, +d, +t}, rest}:
      (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        V.held.at(x, meta, st, c, d, t) && Rts(rest, x, meta, st)

def V.frame.b(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +b: Bk.Term) -> Bool:
  match k:
    case A.FK.rwt{}:
      V.held.at(x, meta, st, c, 0n, b)
    case _:
      True{}

def V.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, fr: A.AF) -> Bool:
  match fr:
    case A.AF{+kind, q, k, a, b}:
      +m = Lg.St.cells(st)
      Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        V.held.at(x, meta, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a) &&
        V.frame.b(kind, x, meta, st, Hp.Fd(3n, m, c), b)

def Frs.go(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32) -> Bool:
  match fs:
    case Nil{}:
      U32.is_zero(c)
    case Con{fr, rest}:
      Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        V.frame(x, meta, st, c, fr) && Frs.go(rest, x, meta, st, Hp.Fd(1n, Lg.St.cells(st), c))

def Frs(+fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +sp: U32) -> Bool:
  Frs.go(fs, x, meta, st, sp) && Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp))

def Chs.go(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32) -> Bool:
  match as:
    case Nil{}:
      U32.is_zero(c)
    case Con{+ag, rest}:
      +m = Lg.St.cells(st)
      Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        V.held.at(x, meta, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)) &&
        Chs.go(rest, x, meta, st, Hp.Fd(1n, m, c))

def Chs.all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  match chs:
    case Nil{}:
      True{}
    case Con{Hp.Ch{c, as}, rest}:
      Chs.go(as, x, meta, st, c) && Chs.all(rest, x, meta, st)

def Chs(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  Chs.all(chs, x, meta, st) && Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st)))

def V.held(+st: Cr.Cir.State, rs: List<&2, Hp.Rt>, +sp: U32, fs: List<&2, A.AF>, chs: List<&2, Hp.Ch>) -> List<&2, U32>:
  List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs, st)))

def Cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>) -> Bool:
  +hs = V.held(st, rs, sp, fs, chs)
  Hp.Cov.go(L, Lg.St.cells(st), hs) && Hp.V.all.in(hs, x, st, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n)

# Codegen-aware heap invariant inside a compiled function frame
def CgH(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>) -> Bool:
  Room(x, meta, nregs, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Rts(rs, x, meta, st) && Frs(fs, x, meta, st, sp) && Chs(chs, x, meta, st) && Cov(x, st, L, rs, sp, fs, chs)

# 2. Eval peak/normal-form predicates & unified execution judgment
# ----------------------------------------------------------------

def Eval.is_nf.of(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

# t has no Eval.step
def Eval.is_nf(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Bool:
  Eval.is_nf.of(El.Eval.step(ds, t))

# t reaches a stuck (non-value, non-stepping) term in 0 or more Eval steps
def Eval.stuck(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Type:
  &k:Nat -> &u:Bk.Term ->
    {El.Eval.steps(k, ds, t) == Some{u} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, u, False{}) == False{} : Bool} &
    {El.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}

def Eval.peak.step(m: Maybe<Bk.Term>, k: Bk.Term -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{t2}:
      k(t2)

# t steps in exactly n Eval steps to u, with every intermediate term of size <= s
def Eval.peak(+ds: List<&2, Bk.Def>, n: Nat, +t: Bk.Term, +u: Bk.Term, +s: Nat) -> Bool:
  match n:
    case 0n:
      Nat.is_le(Pg.Term.size(t), s) && C.Term.is_eq(t, u)
    case 1n+p:
      Nat.is_le(Pg.Term.size(t), s) && Eval.peak.step(El.Eval.step(ds, t), t2 => Eval.peak(ds, p, t2, u, s))

# Execution mode:
#   any{}          = partial correctness for all fuel (no_wrong_result / in_subset)
#   fin{n, s, cap} = total termination + live-cell cap when Eval reaches a normal
#                    form within n steps and peak term size s (no_other_failure / enough_memory)
type Bound is Data:
  Bound.any{}
  Bound.fin{n: Nat, s: Nat, cap: Nat}

def Safe.ok(o: Cr.Cir.Out, Q: Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{st}:
      Q(st)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.not_done{}:
      Unit
    case _:
      Empty

def Exec(+x: Hp.Cx, bd: Bound, +funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type) -> Type:
  match bd:
    case Bound.any{}:
      @+fuel:Nat -> Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Q)
    case Bound.fin{_, _, cap}:
      Lg.Tot.go(funcs, True{}, s, st, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)

def TermBound(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      Unit
    case Bound.fin{+n, +s, _}:
      &k:Nat -> &u:Bk.Term ->
        {Nat.is_le(k, n) && Eval.peak(ds, k, t, u, s) && El.Eval.vals(ds, u, False{}) == True{} : Bool}

def Steps0B(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      Pr.Steps0(ds, t, u)
    case Bound.fin{+n, +s, _}:
      &k:Nat -> {Nat.is_le(k, n) && Eval.peak(ds, k, t, u, s) == True{} : Bool}

def Steps1B(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      Pr.Steps(ds, t, u)
    case Bound.fin{+n, +s, _}:
      &k:Nat -> {Nat.is_le(1n+k, n) && Eval.peak(ds, 1n+k, t, u, s) == True{} : Bool}

def MemOk(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L2: List<&2, U32>, bd: Bound) -> Bool:
  match bd:
    case Bound.any{}:
      Nat.is_le(R.Stat(st2), R.Stat(st))
    case Bound.fin{_, _, +cap}:
      Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) &&
        Nat.is_le(R.Stat(st2), R.Stat(st))

def OomOk(+x: Hp.Cx, +st: Cr.Cir.State, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      Unit
    case Bound.fin{_, _, cap}:
      {Nat.is_lt(Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), cap)) == True{} : Bool}

# Room (Bound.fin): the cells a compiled call needs besides its roots' cells
def CgNeed(+ds: List<&2, Bk.Def>) -> Nat:
  Nat.add(Nat.mul(4n, Me.Defs.big(ds)), 16n)

def RtsSize(rs: List<&2, Hp.Rt>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{Hp.Rt{_, _, t}, rest}:
      Nat.add(Pg.Term.size(t), RtsSize(rest))

def FrsSize(+fs: List<&2, A.AF>) -> Nat:
  Pg.Term.size(A.AF.plugs(fs, Bk.Term.Rfl{}))

# a compiled function is entered with no caller roots (FN.cg_dispatch passes
# none, and a direct call is a tail call, which passes on its own); and the
# caller's frames, the static cells (at most 6144) and CgNeed fit in cap, next
# to a run of peak term size s
def FRoom(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}
    case Bound.fin{_, +s, +cap}:
      {List.is_empty(&2, Hp.Rt, rs_caller) &&
        Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
          Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool}

# FRoom's parts
def FRoom.empty(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: Bound, h: FRoom(x, rs_caller, fs, bd)) ->
  {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}:
  match bd h:
    case Bound.any{} h0:
      h0
    case Bound.fin{_, +s, +cap} h0:
      K.bool.and_l(List.is_empty(&2, Hp.Rt, rs_caller),
        Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
          Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)), h0)

def FRoom.fin(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +n: Nat, +s: Nat, +cap: Nat,
  h: FRoom(x, rs_caller, fs, Bound.fin{n, s, cap})) ->
  {Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
    Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool}:
  K.bool.and_r(List.is_empty(&2, Hp.Rt, rs_caller),
    Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
      Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)), h)

def FRoom.le_succ_r(a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      FRoom.le_succ_r(p, q, h)

def FRoom.room.ar(ar: Nat, +nregs: Nat, +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(ar, 0n), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool}:
  match ar:
    case 0n:
      FRoom.le_succ_r(nregs, 70n, FRoom.le_succ_r(nregs, 69n, FRoom.le_succ_r(nregs, 68n, FRoom.le_succ_r(nregs, 67n,
        FRoom.le_succ_r(nregs, 66n, FRoom.le_succ_r(nregs, 65n, FRoom.le_succ_r(nregs, 64n, hn)))))))
    case 1n+p:
      FRoom.room.ar(p, nregs, hn)

def FRoom.room.go(+ar: Nat, rs_caller: List<&2, Hp.Rt>, +nregs: Nat,
  +he: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}, +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs),
    Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool}:
  match rs_caller:
    case Nil{}:
      FRoom.room.ar(ar, nregs, hn)
    case Con{r, rest}:
      K.bool.ff({Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, Con{r, rest})), nregs),
        Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool}, he)

# the register room at a compiled body's root (sx.Room(Nil, ar, rs_caller, nregs, first(ar)), unfolded):
# FRoom gives no caller roots; the body has at most 64 registers
def FRoom.room(+x: Hp.Cx, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: Bound, +nregs: Nat,
  h: FRoom(x, rs_caller, fs, bd), +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs),
    Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool}:
  FRoom.room.go(ar, rs_caller, nregs, FRoom.empty(x, rs_caller, fs, bd, h), hn)

# FRoom twice (it is Data in each mode)
def FRoom.dup(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: Bound, h: FRoom(x, rs_caller, fs, bd), -R: Type,
  k: FRoom(x, rs_caller, fs, bd) -> FRoom(x, rs_caller, fs, bd) -> R) -> R:
  match bd h:
    case Bound.any{} e0:
      +e : {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool} = e0
      k(e, e)
    case Bound.fin{_, +s, +cap} e0:
      +e : {List.is_empty(&2, Hp.Rt, rs_caller) && Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
        Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool} = e0
      k(e, e)

# FRoom again from its parts
def FRoom.mk(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +n: Nat, +s: Nat, +cap: Nat,
  +he: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool},
  +h: {Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
    Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool}) ->
  FRoom(x, rs_caller, fs, Bound.fin{n, s, cap}):
  K.bool.and_i(List.is_empty(&2, Hp.Rt, rs_caller),
    Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, CgNeed(Hp.Cx.ds(x)))),
      Nat.mul(3n, Nat.add(Nat.add(RtsSize(rs_caller), FrsSize(fs)), s))), Nat.mul(2n, cap)), he, h)

# room for the live cells L and 4 cells per node of the source term e
def ERoom(+L: List<&2, U32>, +e: Bk.Term, bd: Bound) -> Type:
  match bd:
    case Bound.any{}:
      Unit
    case Bound.fin{_, _, +cap}:
      {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool}

def BdShrink(bd: Bound, +k: Nat) -> Bound:
  match bd:
    case Bound.any{}:
      Bound.any{}
    case Bound.fin{+n, +s, +cap}:
      Bound.fin{n, s, Nat.sub(cap, k)}

# 3. Frame, parameter, owned-register, environment, and scrutinee invariants
# --------------------------------------------------------------------------

def SameFixed(+st: Cr.Cir.State, +st2: Cr.Cir.State) -> Bool:
  U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) && Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) &&
    U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) && U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) &&
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)) && Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st))

def RegsKeptBelow(r1: List<&2, U32>, r2: List<&2, U32>, +nr: Nat, +ws: List<&2, Nat>, +i: Nat) -> Bool:
  match r1 r2:
    case Nil{} Nil{}:
      True{}
    case Con{a, ar} Con{b, br}:
      (Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, b)) && RegsKeptBelow(ar, br, nr, ws, 1n+i)
    case _ _:
      False{}

def FrameBelow(+st: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>) -> Bool:
  RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(st2), nr, ws, 0n) && SameFixed(st, st2)

# copies of sem_vm's StripCell/StripCells: field 3 of a Ref or free cell keeps its low 8 bits only
def KCell(c: Cr.Cir.Cell) -> Cr.Cir.Cell:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      Bool.pick(Cr.Cir.Cell,
        U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)},
        Cr.Cir.Cell{f0, f1, f2, f3})

def KCells(m: Cr.Cir.Cells) -> Cr.Cir.Cells:
  match m:
    case Cr.Cir.Cells.none{}:
      Cr.Cir.Cells.none{}
    case Cr.Cir.Cells.one{c}:
      Cr.Cir.Cells.one{KCell(c)}
    case Cr.Cir.Cells.node{lo, hi}:
      Cr.Cir.Cells.node{KCells(lo), KCells(hi)}

# the cells that the roots rs read at st keep their fields 0, 2 and 3 (field 3
# of Ref cells: its low 8 bits) at st2, and next does not go down
def Kept(+st: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> Bool:
  Hp.Agree(Hp.Rts.cells(rs, st), KCells(Lg.St.cells(st)), KCells(Lg.St.cells(st2))) &&
    U32.is_le(Lg.St.next(st), Lg.St.next(st2))

def Scratch(+k: Nat) -> List<&2, Nat>:
  [Cg.Cg.r.ta(k), Cg.Cg.r.tb(k), Cg.Cg.r.tc(k)]

# application spine App ... (Ref k) args
def CallTerm(k: List<&2, Word(8n)>, args: List<&2, El.Arg>) -> Bk.Term:
  El.Term.spine(args, Bk.Term.Ref{k})

# qmask bit i matches El.Quan.live(arg_i), and every live arg is a value
def ArgsMatchMask(+ds: List<&2, Bk.Def>, args: List<&2, El.Arg>, +qm: U32, +i: Nat) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{El.Arg{+q, t}, rest}:
      Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)) &&
        (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, t, False{})) &&
        ArgsMatchMask(ds, rest, qm, 1n+i)

# owned roots for params 0..k-1 read from state st
def ParamRts.go(+st: Cr.Cir.State, args: List<&2, El.Arg>, +i: Nat) -> List<&2, Hp.Rt>:
  match args:
    case Nil{}:
      Nil{}
    case Con{El.Arg{_, t}, rest}:
      Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, ParamRts.go(st, rest, 1n+i)}

def ParamRts(+st: Cr.Cir.State, args: List<&2, El.Arg>) -> List<&2, Hp.Rt>:
  ParamRts.go(st, args, 0n)

# the arg's quantity is Q2
def IsQ2(q: Bk.Quan) -> Bool:
  U32.is_eq(Mc.Img.quan(q), 2)

# the Q2 bits of the args as Cg.build_self_apps reads them from the loop register:
# shift right by one, then bit 0 is the Q2 bit of the next arg
def LoopBits(args: List<&2, El.Arg>, +v: U32) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{El.Arg{q, _}, rest}:
      Hp.V.beq(IsQ2(q), U32.is_ne(U32.and(U32.shr(v), 1), 0)) && LoopBits(rest, U32.shr(v))

# the loop register v: 0 before any self tail call; after one, nonzero, with the
# Q2 bits of the current args p_args
def LoopOk(+loop_in: Bool, +v: U32, +p_args: List<&2, El.Arg>) -> Bool:
  Bool.pick(Bool, loop_in, U32.is_ne(v, 0) && LoopBits(p_args, v), U32.is_eq(v, 0))

# Cg.args_q2mask on semantic args
def Q2Mask(args: List<&2, El.Arg>, +i: Nat, +acc: U32) -> U32:
  match args:
    case Nil{}:
      acc
    case Con{El.Arg{q, _}, rest}:
      Q2Mask(rest, 1n+i, U32.or(acc, Bool.pick(U32, U32.is_eq(Mc.Img.quan(q), 2), U32.shln(1, i), 0)))

def LoopOk.init.G(vargs: List<&2, El.Arg>) -> Type:
  {LoopOk(True{}, U32.or(1, U32.shln(Q2Mask(vargs, 0n, 0), 1n)), vargs) == True{} : Bool}

# the loop register that a self tail call with at most 4 args sets is LoopOk (by cases)
def LoopOk.init(a0: List<&2, El.Arg>, +h: {Nat.is_le(List.length(&2, El.Arg, a0), 4n) == True{} : Bool}) ->
  LoopOk.init.G(a0):
  match a0:
    case Nil{}:
      {==}
    case Con{El.Arg{q0, t0}, a1}:
      match q0:
        case Bk.Quan.Q0{}:
          match a1:
            case Nil{}:
              {==}
            case Con{El.Arg{q1, t1}, a2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q1{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q2{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q0{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
        case Bk.Quan.Q1{}:
          match a1:
            case Nil{}:
              {==}
            case Con{El.Arg{q1, t1}, a2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q1{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q2{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q1{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
        case Bk.Quan.Q2{}:
          match a1:
            case Nil{}:
              {==}
            case Con{El.Arg{q1, t1}, a2}:
              match q1:
                case Bk.Quan.Q0{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q0{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q1{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q1{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                case Bk.Quan.Q2{}:
                  match a2:
                    case Nil{}:
                      {==}
                    case Con{El.Arg{q2, t2}, a3}:
                      match q2:
                        case Bk.Quan.Q0{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q0{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q1{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q1{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                        case Bk.Quan.Q2{}:
                          match a3:
                            case Nil{}:
                              {==}
                            case Con{El.Arg{q3, t3}, a4}:
                              match q3:
                                case Bk.Quan.Q0{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q0{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q1{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q1{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)
                                case Bk.Quan.Q2{}:
                                  match a4:
                                    case Nil{}:
                                      {==}
                                    case Con{El.Arg{q4, t4}, a5}:
                                      K.bool.ff(LoopOk.init.G(Con{El.Arg{Bk.Quan.Q2{}, t0}, Con{El.Arg{Bk.Quan.Q2{}, t1}, Con{El.Arg{Bk.Quan.Q2{}, t2}, Con{El.Arg{Bk.Quan.Q2{}, t3}, Con{El.Arg{q4, t4}, a5}}}}}), h)

# params 0..k-1 have exact length ar, match qm, and hold owned roots in st
def ParamsOk(+ds: List<&2, Bk.Def>, +ar: Nat, +qm: U32, +args: List<&2, El.Arg>) -> Bool:
  Nat.is_eq(List.length(&2, El.Arg, args), ar) && ArgsMatchMask(ds, args, qm, 0n)

# an owned local binding (register + semantic term)
type OwnItem is Data:
  OwnItem{reg: Nat, term: Bk.Term}

def OwnItems.regs(os: List<&2, OwnItem>) -> List<&2, Nat>:
  match os:
    case Nil{}:
      Nil{}
    case Con{OwnItem{r, _}, rest}:
      Con{r, OwnItems.regs(rest)}

def OwnItems.rts(+st: Cr.Cir.State, os: List<&2, OwnItem>) -> List<&2, Hp.Rt>:
  match os:
    case Nil{}:
      Nil{}
    case Con{OwnItem{r, t}, rest}:
      Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, OwnItems.rts(st, rest)}

def RegsNodup(rs: List<&2, Nat>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, +rest}:
      Bool.not(K.Has(rest, r)) && RegsNodup(rest)

def RegsInRange(rs: List<&2, Nat>, +lo: Nat, +hi: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      Nat.is_le(lo, r) && Nat.is_lt(r, hi) && RegsInRange(rest, lo, hi)

def OwnedOk(+k: Nat, +nr: Nat, +os: List<&2, OwnItem>) -> Bool:
  +rs = OwnItems.regs(os)
  RegsNodup(rs) && RegsInRange(rs, Cg.Cg.r.first(k), nr)

# an environment entry: register, whether its term is live (a value), and term
type EnvItem is Data:
  EnvItem{reg: Nat, live: Bool, term: Bk.Term}

def EnvItems.regs(es: List<&2, EnvItem>) -> List<&2, Nat>:
  match es:
    case Nil{}:
      Nil{}
    case Con{EnvItem{r, _, _}, rest}:
      Con{r, EnvItems.regs(rest)}

def EnvItems.terms(es: List<&2, EnvItem>) -> List<&2, Bk.Term>:
  match es:
    case Nil{}:
      Nil{}
    case Con{EnvItem{_, _, t}, rest}:
      Con{t, EnvItems.terms(rest)}

def EnvRegValid(+k: Nat, +nr: Nat, +r: Nat) -> Bool:
  Nat.is_lt(r, k) || (Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr))

def EnvOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  es: List<&2, EnvItem>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{EnvItem{+r, live, +t}, rest}:
      +c = Lg.St.reg(st, r)
      EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        V.held.at(x, meta, st, c, 0n, t) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
        (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        EnvOk(x, meta, k, nr, st, L, rest)

# every variable occurring free in live positions of t maps to a live EnvItem
def LiveVarsOk(es: List<&2, EnvItem>, +t: Bk.Term, +d: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{EnvItem{_, live, _}, rest}:
      (live || Bool.not(Cg.Cg.free_in(t, d))) && LiveVarsOk(rest, t, 1n+d)

# scrutinee item (syntactic Scrut paired with the live value term it denotes)
type ScrutItem is Data:
  ScrutItem{s: Cg.Cg.Scrut, val: Bk.Term}

def ScrutItems.scruts(ss: List<&2, ScrutItem>) -> List<&2, Cg.Cg.Scrut>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{ScrutItem{s, _}, rest}:
      Con{s, ScrutItems.scruts(rest)}

def ScrutItems.args(ss: List<&2, ScrutItem>) -> List<&2, El.Arg>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{ScrutItem{_, v}, rest}:
      Con{El.Arg{Bk.Quan.Q1{}, v}, ScrutItems.args(rest)}

def ScrutValOk.con_tail(
  m_vt: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +ct: U32, +v: Bk.Term
) -> Bool:
  match m_vt:
    case Some{+vt}:
      Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n) && El.Eval.vals(ds, vt, False{}) &&
        C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}})
    case None{}:
      False{}

def ScrutValOk.con_pair(
  m_vh: Maybe<&2, Bk.Term>, m_vt: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>,
  +st: Cr.Cir.State, +ch: U32, +ct: U32, +v: Bk.Term
) -> Bool:
  match m_vh m_vt:
    case Some{+vh} Some{+vt}:
      Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ch, 0n) &&
        Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n) &&
        El.Eval.vals(ds, vh, False{}) && El.Eval.vals(ds, vt, False{}) &&
        C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vh,
          Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}})
    case _ _:
      False{}

def ScrutValOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  s: Cg.Cg.Scrut, +v: Bk.Term) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      +c = Lg.St.reg(st, r)
      EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        V.held.at(x, meta, st, c, 0n, v) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{})
    case Cg.Cg.Scrut.nat_rem{+r, +sub}:
      +c = Lg.St.reg(st, r)
      +m = Lg.St.cells(st)
      EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        U32.is_eq(Hp.Tg(m, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, m, c)) &&
        C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, m, c), sub))))
    case Cg.Cg.Scrut.unit{}:
      C.Term.is_eq(v, Bk.Term.Lab{Pg.Program.name.unit()})
    case Cg.Cg.Scrut.con_tail{+rt}:
      +ct = Lg.St.reg(st, rt)
      EnvRegValid(k, nr, rt) && Hp.V.in(x, st, L, ct) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct), x, st, L) &&
        ScrutValOk.con_tail(V.at(x, meta, st, ct, 0n), Hp.Cx.ds(x), st, ct, v)
    case Cg.Cg.Scrut.con_pair{+rh, +rt}:
      +ch = Lg.St.reg(st, rh)
      +ct = Lg.St.reg(st, rt)
      EnvRegValid(k, nr, rh) && EnvRegValid(k, nr, rt) &&
        Hp.V.in(x, st, L, ch) && Hp.V.in(x, st, L, ct) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ch), x, st, L) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct), x, st, L) &&
        ScrutValOk.con_pair(V.at(x, meta, st, ch, 0n), V.at(x, meta, st, ct, 0n), Hp.Cx.ds(x), st, ch, ct, v)
    case Cg.Cg.Scrut.word_tail{+r, +sh}:
      +c = Lg.St.reg(st, r)
      +m = Lg.St.cells(st)
      +w = Hp.Fd(2n, m, c)
      +bits = Hp.Fd(3n, m, c)
      EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        U32.is_eq(Hp.Tg(m, c), Mc.T.word()) && Hp.V.word.ok(w, bits) && U32.is_le(sh, w) &&
        C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{},
          Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))),
          Bk.Term.Lab{Pg.Program.name.unit()}})
    case Cg.Cg.Scrut.word_val{+r, +sh}:
      +c = Lg.St.reg(st, r)
      +m = Lg.St.cells(st)
      +w = Hp.Fd(2n, m, c)
      +bits = Hp.Fd(3n, m, c)
      EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        U32.is_eq(Hp.Tg(m, c), Mc.T.word()) && Hp.V.word.ok(w, bits) && U32.is_le(sh, w) &&
        C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))))

def ScrutsOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  ss: List<&2, ScrutItem>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{ScrutItem{s, v}, rest}:
      ScrutValOk(x, meta, k, nr, st, L, s, v) && ScrutsOk(x, meta, k, nr, st, L, rest)

# drop the first n elements of a list (for remaining unconsumed params p_{next_p}..p_{ar-1})
def ArgsDrop(n: Nat, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match n xs:
    case 0n ys:
      ys
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      ArgsDrop(p, rest)

# 4. Postconditions & simulation contracts
# ----------------------------------------

def FuncPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +k: List<&2, Word(8n)>, +res: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      OomOk(x, st, bd)
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{res, 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Steps1B(Hp.Cx.ds(x), CallTerm(k, p_args), v, bd)
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{res, 0n, u}, rs_caller}, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Or(Steps1B(Hp.Cx.ds(x), CallTerm(k, p_args), u, bd),
          Eval.stuck(Hp.Cx.ds(x), CallTerm(k, p_args)) & Eval.stuck(Hp.Cx.ds(x), u))
    case 3n:
      &L2:List<&2, U32> ->
        {CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Eval.stuck(Hp.Cx.ds(x), CallTerm(k, p_args))
    case 4n:
      &L2:List<&2, U32> ->
        {CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# Postcondition of a compiled Cir.Func (arity ar, qmask qm, def name k)
def FuncPost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +k: List<&2, Word(8n)>, +ar: Nat,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  {SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, k,
    Lg.St.reg(st2, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, bd, st2)

# (moved from sem_vm, which keeps aliases)
# Low 8 bits of meta agree with Machine's Img.prims(ds, refs) on every Ref in Cx.img(x)
def MetaPrimOk.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{+k}:
      U32.is_zero(U32.and(Mc.Img.trie.find(meta, k), 255)) ||
        U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255),
          Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k))
    case _:
      True{}

def MetaPrimOk.go(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      MetaPrimOk.entry(x, meta, t) && MetaPrimOk.go(rest, x, meta)

def MetaPrimOkB(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Bool:
  MetaPrimOk.go(Hp.Cx.img(x), x, meta)

def MetaPrimOk(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Data:
  {MetaPrimOkB(x, meta) == True{} : Bool}

# Every T.ref cell in 1..im with Cx.img entry Ref{k} is outside the table (283..307) and has V.ref.meta(meta, f3, k)
def RefMetaOk.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{+k}:
      Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
        ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
         (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || V.ref.meta(meta, Hp.Fd(3n, m, c), k)))
    case _:
      True{}

def RefMetaOk.go(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: Nat) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      RefMetaOk.entry(x, meta, m, U32.inc(U32.from_nat(i)), t) &&
        RefMetaOk.go(rest, x, meta, m, 1n+i)

def TblF3Low(n: Nat, +at: U32, +m: Cr.Cir.Cells) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+j:
      U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)) && TblF3Low(j, U32.inc(at), m)

def RefMetaOkB(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m) && RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n)

def RefMetaOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Data:
  {RefMetaOkB(x, meta, m) == True{} : Bool}

# Simulation contract for a compiled Cir.Func f of arity ar, qmask qm, def k
def FuncOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +fn: Cr.Cir.Func, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32
) -> Type:
  match fn:
    case Cr.Cir.Func{+p, +nregs, +body, +ret, +oom}:
      {Nat.is_eq(p, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs) &&
        Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n) &&
        Bool.not(List.is_empty(&2, U32, oom)) == True{} : Bool} &
      {ret == [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))] : List<&2, Cr.Cir.Expr>} &
      {oom == [0, 0] : List<&2, U32>} &
      (@+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+p_args:List<&2, El.Arg> ->
       @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+bd:Bound ->
       {ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool} ->
       {CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool} ->
       TermBound(Hp.Cx.ds(x), CallTerm(k, p_args), bd) ->
       FRoom(x, rs_caller, fs, bd) ->
       {MetaPrimOkB(x, meta) && RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
       Exec(x, bd, R.Funcs(extra), body, st,
         st2 => FuncPost(x, meta, nregs, k, ar, st, p_args, rs_caller, sp, fs, bd, st2)))

def NonTailPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {CgH(x, meta, nregs, st2, L2,
          Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
            List.append(&2, Hp.Rt, OwnItems.rts(st, os), List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller))},
          sp, fs, []) &&
          FrameBelow(st, st2, nr, Con{dst, Scratch(ar)}) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        (Steps0B(Hp.Cx.ds(x), target, v, bd) &
          {Kept(st, st2, List.append(&2, Hp.Rt, OwnItems.rts(st, os), List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller))) == True{} : Bool})
    case 2n:
      &L2:List<&2, U32> ->
        {can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case 3n:
      &L2:List<&2, U32> ->
        {can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Eval.stuck(Hp.Cx.ds(x), target)
    case 4n:
      &L2:List<&2, U32> ->
        {can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# Postcondition of Cg.expr(tail = False) evaluating target into dst
def NonTailPost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  {SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  NonTailPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst,
    can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)

def TailPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      &L2:List<&2, U32> -> &p_args2:List<&2, El.Arg> ->
        {uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
          LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), p_args2) &&
          ParamsOk(Hp.Cx.ds(x), ar, qm, p_args2) &&
          CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts(st2, p_args2), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Or(Steps0B(Hp.Cx.ds(x), target, CallTerm(self_k, p_args2), bd),
          Eval.stuck(Hp.Cx.ds(x), target) & Eval.stuck(Hp.Cx.ds(x), CallTerm(self_k, p_args2)))
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Steps0B(Hp.Cx.ds(x), target, v, bd)
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Or(Or(Steps0B(Hp.Cx.ds(x), target, u, bd),
          Eval.stuck(Hp.Cx.ds(x), target) & Eval.stuck(Hp.Cx.ds(x), u)),
          {loop_in && C.Term.is_eq(u, CallTerm(self_k, p_args)) == True{} : Bool})
    case 3n:
      &L2:List<&2, U32> ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Eval.stuck(Hp.Cx.ds(x), target)
    case 4n:
      &L2:List<&2, U32> ->
        {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# Postcondition of Cg.expr(tail = True) and Cg.tree
def TailPost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  {SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  TailPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm,
    uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)

# Semantic evaluation of a Cg.ETask.args list (evaluated args + remaining spine)
def ArgsToEl(args: List<&2, Cg.Cg.Arg>, +env_ts: List<&2, Bk.Term>) -> List<&2, El.Arg>:
  match args:
    case Nil{}:
      Nil{}
    case Con{Cg.Cg.Arg{q, t}, rest}:
      Con{El.Arg{q, El.Term.subst(t, env_ts, 0n)}, ArgsToEl(rest, env_ts)}

def ValArgsOk(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>) -> Bool:
  match args vargs:
    case Nil{} Nil{}:
      True{}
    case Con{Cg.Cg.Arg{+q1, _}, r1} Con{El.Arg{q2, v}, r2}:
      C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})) &&
        ValArgsOk(ds, r1, r2)
    case _ _:
      False{}

def ArgsRts(+st: Cr.Cir.State, rs: List<&2, Nat>, vargs: List<&2, El.Arg>) -> List<&2, Hp.Rt>:
  match rs vargs:
    case Nil{} Nil{}:
      Nil{}
    case Con{r, rrest} Con{El.Arg{_, v}, vrest}:
      Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, ArgsRts(st, rrest, vrest)}
    case _ _:
      Nil{}

# Stepwise evaluation of an argument list in an application spine (head is a value)
def ArgsSteps(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>,
  vargs: List<&2, El.Arg>, +bd: Bound) -> Type:
  match args vargs:
    case Nil{} Nil{}:
      Unit
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, r1} Con{El.Arg{Bk.Quan.Q0{}, v}, r2}:
      {C.Term.is_eq(v, El.Term.subst(t, env_ts, 0n)) == True{} : Bool} & ArgsSteps(ds, env_ts, r1, r2, bd)
    case Con{Cg.Cg.Arg{+q1, t}, r1} Con{El.Arg{q2, +v}, r2}:
      {C.Quan.is_eq(q1, q2) && El.Quan.live(q1) && El.Eval.vals(ds, v, False{}) == True{} : Bool} &
      Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, bd) &
      ArgsSteps(ds, env_ts, r1, r2, bd)
    case _ _:
      Empty

def ArgsPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +head_t: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      &L2:List<&2, U32> -> &vargs:List<&2, El.Arg> ->
        {Nat.is_eq(List.length(&2, Nat, rs_out), List.length(&2, El.Arg, vargs)) &&
          CgH(x, meta, nregs, st2, L2,
            List.append(&2, Hp.Rt, ArgsRts(st2, rs_out, vargs),
              List.append(&2, Hp.Rt, OwnItems.rts(st, os), List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller))),
            sp, fs, []) &&
          FrameBelow(st, st2, nr, Scratch(ar)) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        (ArgsSteps(Hp.Cx.ds(x), env_ts, args, vargs, bd) &
          {Kept(st, st2, List.append(&2, Hp.Rt, OwnItems.rts(st, os), List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller))) == True{} : Bool})
    case 2n:
      &L2:List<&2, U32> ->
        {can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case 3n:
      &L2:List<&2, U32> ->
        {can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Eval.stuck(Hp.Cx.ds(x), El.Term.spine(ArgsToEl(args, env_ts), head_t))
    case 4n:
      &L2:List<&2, U32> ->
        {can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# Postcondition of Cg.expr(ETask.args{args}) evaluating args into rs
def ArgsPost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +head_t: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  {SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  ArgsPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out,
    can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, head_t, args, bd, st2)

# If loop_in is True (after >= 1 self-tail-call), self_k has a static Ref cell in rc
def LoopRefOk(+loop_in: Bool, +ctx: Cg.Cg.Ctx) -> Bool:
  match ctx:
    case Cg.Cg.Ctx{sk, _, _, _, _, _, _, rc, _, _, _}:
      Bool.not(loop_in) || U32.is_ne(Mc.Img.trie.find(rc, sk), 0)

# Semantic target term of a Cg.tree state: t under env_ts applied to scruts ++ remaining params
def TreeTarget(t: Bk.Term, +env_ts: List<&2, Bk.Term>, ss: List<&2, ScrutItem>, rem_p: List<&2, El.Arg>) -> Bk.Term:
  El.Term.spine(List.append(&2, El.Arg, ScrutItems.args(ss), rem_p), El.Term.subst(t, env_ts, 0n))

# 5. Compilation context invariant (CtxOk) & dispatch contract (DispatchOk)
# -------------------------------------------------------------------------

def CgTrieOk.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +k: List<&2, Word(8n)>, +info: U32) -> Type:
  {U32.is_ne(Cg.Cg.info.id(info), 0) == True{} : Bool} ->
  &fn:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, Cg.Cg.info.id(info)))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    FuncOk(x, meta, extra, fn, k, Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)) &
    (&v:Bk.Term -> Pr.HasDef(Hp.Cx.ds(x), k, v) &
      ({Cg.Cg.sig.go(v, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.info.arity(info), Cg.Cg.info.qmask(info)} : Cg.Cg.SigRes} & {Cg.Cg.takes_term(v) == True{} : Bool} & {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool}))

# Every compiled entry in cg has a valid FuncOk function in R.Funcs(extra)
def CgTrieOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +cg: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> -> CgTrieOk.at(x, meta, extra, k, Mc.Img.trie.find(cg, k))

# Every non-zero entry in ref_cells points to a STATIC image cell reading as Ref{k}
def RefCellsOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rc: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> ->
  {U32.is_ne(Mc.Img.trie.find(rc, k), 0) == True{} : Bool} ->
  {ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.Img.trie.find(rc, k), Bk.Term.Ref{k}) == True{} : Bool}

def ConstsOk.of(
  is_c: Bool, is_t: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +k: List<&2, Word(8n)>, +cat: U32
) -> Type:
  match is_c is_t:
    case True{} _:
      &v:Bk.Term ->
        Pr.HasDef(Hp.Cx.ds(x), k, v) &
        {Cg.Cg.is_closed_val(v) && ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, cat, v) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}
    case False{} True{}:
      &v:Bk.Term ->
        Pr.HasDef(Hp.Cx.ds(x), k, v) &
        {Cg.Cg.takes_term(v) == True{} : Bool}
    case False{} False{}:
      Unit

def ConstsOk.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +k: List<&2, Word(8n)>, +cat: U32) -> Type:
  ConstsOk.of(U32.is_ge(cat, 2), U32.is_eq(cat, 1), x, meta, m, k, cat)

# Constants trie matches El.Book.get: >= 2 is a STATIC closed value cell; 1 is takes_term
def ConstsOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +consts: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> -> ConstsOk.at(x, meta, m, k, Mc.Img.trie.find(consts, k))

# Primitive entries (low 8 bits of ctx_meta) match Machine/prims/spec.bend's PrimOk
def PrimsMetaOk(+ds: List<&2, Bk.Def>, +ctx_meta: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> ->
  {U32.is_ne(U32.and(Mc.Img.trie.find(ctx_meta, k), 255), 0) == True{} : Bool} ->
  Pr.PrimOk(ds, k, U32.and(Mc.Img.trie.find(ctx_meta, k), 255))

# Full context invariant for Cg.Ctx during compilation of def self_k
def CtxOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx
) -> Type:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, _, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      &sbody:Bk.Term ->
        Pr.HasDef(Hp.Cx.ds(x), sk, sbody) &
        {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) &&
          Cg.Cg.takes_term(sbody) &&
          U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk)) &&
          ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, sat, sbody) == True{} : Bool} &
        {Cg.Cg.sig.go(sbody, 0n, 0n, 0) == Cg.Cg.SigRes.ok{ar, qm} : Cg.Cg.SigRes} &
        {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie} &
        {refs == Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{}) : Mc.Img.Trie} &
        RefCellsOk(x, meta, m, rc) &
        ConstsOk(x, meta, m, consts) &
        PrimsMetaOk(Hp.Cx.ds(x), cmeta) &
        CgTrieOk(x, meta, extra, cg)

def DispatchPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +k: List<&2, Word(8n)>, +res: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      OomOk(x, st, bd)
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{res, 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Steps1B(Hp.Cx.ds(x), CallTerm(k, p_args), v, bd)
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{res, 0n, u}, rs_caller}, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Or(Steps1B(Hp.Cx.ds(x), CallTerm(k, p_args), u, bd),
          Eval.stuck(Hp.Cx.ds(x), CallTerm(k, p_args)) & Eval.stuck(Hp.Cx.ds(x), u))
    case 3n:
      &L2:List<&2, U32> ->
        {CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Eval.stuck(Hp.Cx.ds(x), CallTerm(k, p_args))
    case 4n:
      &L2:List<&2, U32> ->
        {CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) &&
          MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

# Dispatch contract for FN.cg_dispatch = Cg.make_dispatch(fs) at index 7
def DispatchSpec(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +cg: Mc.Img.Trie, +df: Cr.Cir.Func
) -> Type:
  match df:
    case Cr.Cir.Func{+p, +nregs, +body, +ret, +oom}:
      {Nat.is_eq(p, 5n) && Nat.is_le(7n, nregs) == True{} : Bool} &
      {ret == [Mc.M.g(5n), Mc.M.g(6n)] : List<&2, Cr.Cir.Expr>} &
      {oom == [0, 0] : List<&2, U32>} &
      (@+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+k:List<&2, Word(8n)> ->
       @+cid:U32 -> @+ar:Nat -> @+qm:U32 ->
       @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> ->
       @+sp:U32 -> @+fs:List<&2, A.AF> -> @+bd:Bound ->
       {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
         Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
         U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
         U32.is_eq(Lg.St.reg(st, 0n), cid) &&
         ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool} ->
       {CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) == True{} : Bool} ->
       TermBound(Hp.Cx.ds(x), CallTerm(k, p_args), bd) ->
       FRoom(x, rs_caller, fs, bd) ->
       {MetaPrimOkB(x, meta) && RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
       Exec(x, bd, R.Funcs(extra), body, st,
         st2 =>
           {SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
           DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, nregs, k,
             Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)))

def DispatchOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +cg: Mc.Img.Trie
) -> Type:
  &df:Cr.Cir.Func ->
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(Mc.FN.cg_dispatch())) == Some{df} : Maybe<&2, Cr.Cir.Func>} &
    DispatchSpec(x, meta, extra, cg, df)

def ValArgsOk.nil_con(+ds: List<&2, Bk.Def>, +vq: Bk.Quan, +vv: Bk.Term, +vr: List<&2, El.Arg>) ->
  {ValArgsOk(ds, Nil{}, Con{El.Arg{vq, vv}, vr}) == False{} : Bool}:
  {==}

def ValArgsOk.con_nil(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +at: Bk.Term, +ar: List<&2, Cg.Cg.Arg>) ->
  {ValArgsOk(ds, Con{Cg.Cg.Arg{aq, at}, ar}, Nil{}) == False{} : Bool}:
  {==}

# Cg.args_q2mask reads the same quantities as Q2Mask, given ValArgsOk
def Q2Mask.of_val(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, +i: Nat, +acc: U32,
  +h: {ValArgsOk(ds, args, vargs) == True{} : Bool}) ->
  {Cg.Cg.args_q2mask(args, i, acc) == Q2Mask(vargs, i, acc) : U32}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t1}, r1} Con{El.Arg{Bk.Quan.Q0{}, v}, r2}:
      +hr = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q0{}, Bk.Quan.Q0{}) && (Bool.not(El.Quan.live(Bk.Quan.Q0{})) || El.Eval.vals(ds, v, False{})), ValArgsOk(ds, r1, r2), h)
      Q2Mask.of_val(ds, r1, r2, 1n+i, U32.or(acc, 0), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t1}, r1} Con{El.Arg{Bk.Quan.Q1{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q1{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t1}, r1} Con{El.Arg{Bk.Quan.Q2{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q2{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t1}, r1} Con{El.Arg{Bk.Quan.Q0{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q0{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t1}, r1} Con{El.Arg{Bk.Quan.Q1{}, v}, r2}:
      +hr = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q1{}, Bk.Quan.Q1{}) && (Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(ds, v, False{})), ValArgsOk(ds, r1, r2), h)
      Q2Mask.of_val(ds, r1, r2, 1n+i, U32.or(acc, 0), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t1}, r1} Con{El.Arg{Bk.Quan.Q2{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q1{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q2{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t1}, r1} Con{El.Arg{Bk.Quan.Q0{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q0{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t1}, r1} Con{El.Arg{Bk.Quan.Q1{}, v}, r2}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t1}, r1}, i, acc) == Q2Mask(Con{El.Arg{Bk.Quan.Q1{}, v}, r2}, i, acc) : U32}, h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, t1}, r1} Con{El.Arg{Bk.Quan.Q2{}, v}, r2}:
      +hr = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q2{}, Bk.Quan.Q2{}) && (Bool.not(El.Quan.live(Bk.Quan.Q2{})) || El.Eval.vals(ds, v, False{})), ValArgsOk(ds, r1, r2), h)
      Q2Mask.of_val(ds, r1, r2, 1n+i, U32.or(acc, U32.shln(1, i)), hr)
    case Nil{} Con{El.Arg{vq, vv}, vr}:
      K.bool.ff({Cg.Cg.args_q2mask(Nil{}, i, acc) == Q2Mask(Con{El.Arg{vq, vv}, vr}, i, acc) : U32},
        (%ValArgsOk.nil_con(ds, vq, vv, vr) : {_ == True{} : Bool}; h))
    case Con{Cg.Cg.Arg{aq, at}, ar2} Nil{}:
      K.bool.ff({Cg.Cg.args_q2mask(Con{Cg.Cg.Arg{aq, at}, ar2}, i, acc) == Q2Mask(Nil{}, i, acc) : U32},
        (%ValArgsOk.con_nil(ds, aq, at, ar2) : {_ == True{} : Bool}; h))

# the loop register value of Cg.ref_call.self is LoopOk for the semantic args
def LoopOk.of_call(+ds: List<&2, Bk.Def>, +args: List<&2, Cg.Cg.Arg>, +vargs: List<&2, El.Arg>,
  +hv: {ValArgsOk(ds, args, vargs) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, El.Arg, vargs), 4n) == True{} : Bool}) ->
  {LoopOk(True{}, U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)), vargs) == True{} : Bool}:
  %Equal.sym(U32, Cg.Cg.args_q2mask(args, 0n, 0), Q2Mask(vargs, 0n, 0), Q2Mask.of_val(ds, args, vargs, 0n, 0, hv)) : {LoopOk(True{}, U32.or(1, U32.shln(_, 1n)), vargs) == True{} : Bool}
  LoopOk.init(vargs, hl)
