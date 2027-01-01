# One turn more of a lane that stops with a status
# ================================================
#
# Site.law of ./lanes_inside_case.bend for the place trap, for the kinds whose pass is one turn of the machine. Only a jump with a wrong number of words leaves a status there: a question to the host is another kind. LEMMA law.of, from these premises:
#
#   Six.law      the turn is such a jump, and what the pass does
#   Lent.law     a lane with a task of an offer is lent
#   Falls.law    its work fails (./lanes_trap_law.bend, proven from Room.law)
#   Stuck.law    the first lane with the task of the program itself: the program is stuck

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_inside_ahead.bend as Ah
import ./lanes_meets.bend as Mt
import ./lanes_block.bend as Bl
import ./lanes_next_means.bend as Me2
import ./lanes_kept_rule.bend as Kr
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_goes.bend as Go
import ./lanes_lane_call.bend as Lc
import ./lanes_inside_case.bend as Cas
import ./lanes_stay_kind.bend as Sk
import ./lanes_trap_law.bend as Tra
import ./lanes_fails_law.bend as Fa
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_rest_all.bend as Al

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# PREMISE: the turn with a status is a jump with a wrong number of words. The pass is this turn, and it writes the 6 and no more
def Six.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Me2.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.trap{}, goes, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) -> Hp.Ex(Me.St, y => Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(L.Stopped(L.Here.n(h), y), Tra.Fell(Nil{}, x, y))))

# PREMISE: a lane with a task of an offer is lent
def Lent.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+o: S.Own ->
    {own == Some{o} : Maybe<&2, S.Own>} -> Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s) -> Fa.Lent(C.St.vs(x))

# PREMISE: the first lane with the task of the program itself. The 6 stays, and the program is stuck
def Stuck.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    {own == None{} : Maybe<&2, S.Own>} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Me2.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.trap{}, goes, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) -> @+y: Me.St -> Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(L.Stopped(L.Here.n(h), y), Tra.Fell(Nil{}, x, y))) -> Sk.Goes(h, x, u, a, Some{cs})

def Rules(+q: L.Deed) -> Type:
  Six.law(q) & Lent.law(q) & Stuck.law(q) & Tra.Falls.law()

# what the state says beside the body, for the cells
def with.reads(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +i: N.Far, +m: U32, +p: U32, +k: U32, +c: U32, b: L.Body.far(Some{i}, t, l, a, cs, bs, m, p, k, c), r: Al.Reads(t, l, w0, a, cs, bs, m, p, k, c)) -> Lc.On.with(Some{i}, t, l, w0, a, bs, cs):
  match t b r:
    case N.Turn{+g, +q, +s, +r0, +e, +wd} +b Tuple{+x, +y}:
      (m, (p, (k, (c, (b, (x, y))))))

def with.cells(+h: L.Here, +i: N.Far, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, o: St.Open(h, a, i, cs, u)) -> Sk.With(Some{cs}, h, i, a, u):
  match o:
    case Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+b, +r}}}}}}:
      Inl{with.reads(I.Tn(h), L.Here.l(h), L.Here.w0(h), a, cs, u, i, m, p, k, c, b, r)}
    case Inr{+o}:
      Inr{o}

def gives.up(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +own: Maybe<&2, S.Own>, fl: Tra.Falls.law(), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +y: Me.St, +r: Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(L.Stopped(L.Here.n(h), y), Tra.Fell(Nil{}, x, y))), +le: Fa.Lent(C.St.vs(x)), kn: Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match r kn:
    case Tuple{+ru, Tuple{+st, +fe}} Tuple{Tuple{Tuple{Tuple{Tuple{_, +wi}, Tuple{+bd, _}}, Tuple{Tuple{+wk, +sv}, Tuple{Tuple{+old, _}, Tuple{Tuple{+op, _}, _}}}}, _}, _}:
      fl(Nil{})(h)(x)(u)(a)(i)(cs)(y)(right)(me)(wi)(bd)(wk)(sv)(old)(with.cells(h, i, a, cs, C.St.bs(u), op))(ru)(st)(fe)(Inl{{==}})(le)

def known(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +own: Maybe<&2, S.Own>, to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})) -> Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s):
  (a1, _) = to
  a1

def by(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), own: Maybe<&2, S.Own>, rules: Lent.law(q) & Stuck.law(q) & Tra.Falls.law(), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), +mk: Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs), +si: Cas.Site.is(Cas.Site.trap{}, goes, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1), h1: Hp.Ex(Me.St, y => Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(L.Stopped(L.Here.n(h), y), Tra.Fell(Nil{}, x, y))))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match own rules to lo pc mk si h1:
    case None{} Tuple{_, Tuple{sk, _}} +to +lo +pc +mk +si Tuple{+y, +r}:
      sk(h)(x)(u)(a)(i)(cs)(xs)(ys)(None{})(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)({==})(right)(me)(to)(lo)(pc)(mk)(si)(y)(r)
    case Some{+o} Tuple{le, Tuple{_, fa}} +to +lo +pc +mk +si Tuple{+y, +r}:
      gives.up(q, h, x, u, a, i, cs, xs, ys, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, Some{o}, fa, right, me, y, r, le(h)(x)(u)(a)(i)(cs)(xs)(ys)(Some{o})(c)(es)(vm)(more)(s)(o)({==})(known(q, h, x, u, a, i, cs, xs, ys, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, Some{o}, to)), known(q, h, x, u, a, i, cs, xs, ys, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, Some{o}, to))

# LEMMA. Site.law of ./lanes_inside_case.bend for the turn that leaves a status
def law.of(+q: L.Deed, rules: Rules(q)) -> Cas.Site.law(Cas.Site.trap{}, q):
  (six, rules) = rules
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +j => +z => +w => +t => +last => +pg => +d => +p => +n => +goes => +z1 => +u1 => +gs => right => me => +to => +lo => +pc => +mk => +si =>
    Inr{by(q, h, x, u, a, i, cs, xs, ys, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, own, rules, right, me, to, lo, pc, mk, si, six(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si))}

