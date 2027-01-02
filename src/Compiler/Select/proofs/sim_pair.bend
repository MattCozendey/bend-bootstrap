# selection: codes that take a value apart
# ========================================
#
# Code.open, Code.split, Code.unpair and Code.norm, with the helpers of the runtime.

import Base
import ../../Code/impl.bend as Cd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./rt_help.bend as Rh
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/shared.bend as Sd
import ./sim_atoms.bend as Ssim_at
import ./sim_open.bend as Ssim_op
import ./sim_row.bend as Ssim_ro
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2
import ../../Drive/proofs/terms.bend as Te3

# Heaps
# -----


def call.tail(+env: Sl.Env, b: Fl.Atom, d: Fl.Code, +m: Nat, k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Te.with.locs(m, env), k, 2n+m))}

def run.first(c: Bool, w: Nt.Wd) -> Maybe<&2, Bool>:
  Nt.Test.run(Sl.Test.first(c), w, Nt.Wd.none{})

def if.first(c: Bool, +m: Nat, d: Fl.Code, env: Sl.Env, k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}

def after.more(+a: Nat, +c: Nat, h: Ss.Here, i: Ss.Here, after: Ss.Here.after(a, h, i)) -> Ss.Here.after(Nat.add(a, c), h, i):
  match h i after:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Nat.add(a, Gc.Regs.hp(r)), Nat.add(Nat.add(a, c), Gc.Regs.hp(r)), l, (%Equal.sym(Nat, Nat.add(Nat.add(a, c), Gc.Regs.hp(r)), Nat.add(a, Nat.add(c, Gc.Regs.hp(r))), K.add.assoc(a, c, Gc.Regs.hp(r))) : Gc.Le(Nat.add(a, Gc.Regs.hp(r)), _); K.le.mono(a, Gc.Regs.hp(r), Nat.add(c, Gc.Regs.hp(r)), L.le.up(c, Gc.Regs.hp(r)))))))))

# the same heap
def after.same(+a: Nat, +h: Ss.Here) -> Ss.Here.after(a, h, h):
  after.more(0n, a, h, h, Sh.after.refl(h))

# Values in new locals
# --------------------

# the word i of the pair in the newest local
def load.pair(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(Se.Exp.holds(Nt.Exp.load{Nt.Exp.loc{Sp.Pt.n(p)}, 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), Se.Exp.holds(Nt.Exp.load{Nt.Exp.loc{Sp.Pt.n(p)}, 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{_, _, +n, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.trees.of(u, v)
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def sim.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: K.Yes(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Sn.Sim(x, n, Fl.Code.open{b, d}, p):
  match n p:
    case 0n Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      St.ends.with(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Sl.Code.gen(d, Te.with.locs(m, env), k, 2n+m), 0n, i => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], i}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], call.tail(env, b, d, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}))
    case 1n+(+p) Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t18 = Sh.after.refl(h)
      +t17 = Sl.Code.gen(d, Te.with.locs(m, env), k, 2n+m)
      +t13 = call.tail(env, b, d, m, k)
      +t7 = Sl.Atom.exp(env, b)
      +t5 = Ssim_at.at.live(x, room, env, k, m, ls, h, e, fs, at)
      +t4: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t1 = Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [t7], t13}, ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.open{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{s}, t17, 0n, i => Nt.Ins.call{Sl.Rt.head(), [t7], Nt.Ins.call{Sl.Rt.tail(), [t7], i}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.any(x, fine, Sn.Code.steps(x), 1n, 1n+p, t4, room, at, b, fits, s, v => Fl.Step.open(v, d, e, fs), t1,
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.open(v, d, e, fs), {==}, {==}),
          +v => +a => ev => given => {\{Tuple: good => \{Tuple: g => holds => {\{Fl.Val.lab: _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.rfl: ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.opq: ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.tup: _ => _ => _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.ctor: _ => _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.nat: _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.u32: _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.word: _ => _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.odd: _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.fun: _ => _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.exp: _ => _ => ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.nil: ev2 => good2 => g3 => holds3 => Inl{(0n, {==})}; \{Fl.Val.con: +a1 => +b1 => ev2 => +good2 => g3 => holds3 => (+t11 = Fl.Val.is_term(a1); (+t10 = Re.is_good.value(a1); (+t8 = Sv.word.con(a1, b1, a); -t16 = Ss.Helper.run(x, p, Sl.Rt.head(), [t8], h); (+t3 = K.and.l(t11 && t10, Re.is_good.value(b1), good2); (-t2: Fl.Step = Fl.Step.next{Fl.State{d, Te.snoc.snoc(e, a1, b1), fs}}; {\{Tuple: +y5 => (+t15 = Sp.Pt.local(t4, y5, h); (+t12 = Nt.Wds.snoc(ls, y5); (-t6 = Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t2, Nt.Ins.run(1n+p, t13, t12, Ss.Here.state(h), Ss.Fix.fs(x))); \{Tuple: e2 => hu => Sc.call.ret(x, Sn.Code.steps(x), 1n, p, t2, Sl.Rt.head(), [t7], t13, ls, h, Ss.Fix.fs(x), [t8], y5, h, Sc.exps.one(h, t7, ls, t8, g3), e2, {\{Tuple: +c => (+t9 = Sv.word.con(a1, b1, c); -t14 = Ss.Helper.run(x, p, Sl.Rt.tail(), [t9], h); \{Tuple: _ => \{Tuple: g2 => holds2 => {\{Tuple: +y2 => \{Tuple: e22 => hv => Sc.call.ret(x, Sn.Code.steps(x), 1n, p, t2, Sl.Rt.tail(), [t7], Sn.Gen.code(t17), t12, h, Ss.Fix.fs(x), [t9], y2, h, Sc.exps.one(h, t7, t12, t9, g2), e22, (+p0 = {t4 : Sp.Pt}; +lv = {t5 : Ss.Here.live(x, h)}; +p1 = Sp.Pt.local(p0, y5, h); +a12 = Sp.at.local(x, 0n, room, p0, at, y5, h, lv, t18); +p2 = Sp.Pt.local(p1, y2, h); +a2 = Sp.at.local(x, 0n, room, p1, a12, y2, h, lv, t18); +a3 = Sp.at.value(x, room, p2, a2, Nt.Exp.loc{m}, a1, Se.exp.next(Nt.Exp.loc{m}, Re.Tree.of(a1), t12, h, h, 0n, t18, y2, Sp.at.last(x, room, p0, at, y5, h, Re.Tree.of(a1), hu)), K.and.r(t11, t10, t3)); ih(Sp.Pt.value(Sp.Pt.value(p2, Nt.Exp.loc{m}, a1), Nt.Exp.loc{1n+m}, b1), Sp.at.value(x, room, Sp.Pt.value(p2, Nt.Exp.loc{m}, a1), a3, Nt.Exp.loc{1n+m}, b1, Sp.at.last(x, room, p1, a12, y2, h, Re.Tree.of(b1), hv), K.and.r(t11 && t10, Re.is_good.value(b1), good2))))); \{}}; \{}} : @r2: Hp.Ex(Nt.Wd, y3 => Gc.And({t14 == Ss.ret.state(y3, h) : Nt.Res}, Ss.holds.of(h, b1, y3))) -> t6}(Sh.ex.of(Nt.Wd, y4 => Gc.And({t14 == Ss.ret.state(y4, h) : Nt.Res}, Ss.holds.of(h, b1, y4)), Ss.tail(x, fine, h, t5, a1, b1, K.and.l(t11, t10, t3), t9, holds2, p))); \{}}; \{}}); \{}} : @i2: Hp.Ex(Sv.Ad, a4 => St.Given(t15, b, Fl.Val.con{a1, b1}, a4)) -> t6}(St.given.word(t15, b, Fl.Val.con{a1, b1}, Sn.atom.word(b, t15, x, fine, room, Sp.at.local(x, 0n, room, t4, at, y5, h, t5, t18), fits, Fl.Val.con{a1, b1}, ev2)))); \{}}))); \{}} : @r3: Hp.Ex(Nt.Wd, y6 => Gc.And({t16 == Ss.ret.state(y6, h) : Nt.Res}, Ss.holds.of(h, a1, y6))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t2, t1)}(Sh.ex.of(Nt.Wd, y => Gc.And({t16 == Ss.ret.state(y, h) : Nt.Res}, Ss.holds.of(h, a1, y)), Ss.head(x, fine, h, t5, a1, b1, K.and.l(t11, t10, t3), t8, holds3, p)))))))); \{}}}}}}}}}}}}}} : @v2: Fl.Val -> @ev2: {Fl.Atom.val(e, b) == Some{v2} : Maybe<&2, Fl.Val>} -> @+good2: K.Yes(Re.is_good.value(v2)) -> @+g3: {Ss.exp.exp(h, env, b, ls) == Some{Sv.Val.word(v2, a)} : Maybe<&2, Nt.Wd>} -> @+holds3: Sv.holds.of(h, v2, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v2, d, e, fs), t1)}(v, ev, good, g, holds); \{}}; \{}} : @given2: St.Given(t4, b, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, e, fs), t1)}(given)))

# how a code goes on with a pair: with the pair (q1, u, v) in a new local, and the heap i
def Cont(+x: Ss.Fix, +n: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Type:
  @+q1: Bk.Quan -> @+u: Fl.Val -> @+v: Fl.Val -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(Fl.Split.room(), h, i) -> @+w: Nt.Wd -> Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w) ->
    K.Yes(Sg.Two.good(Some{Fl.Two{q1, u, v}})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, u, v}}), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)))

def pair.res(t: Maybe<&2, Fl.Two>, +x: Ss.Fix, +p: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ea: Nt.Exp, +w: Nt.Wd,
  +g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, good: K.Yes(Sg.Two.good(t)),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.split(), [w], h)), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(t), Ss.Helper.run(x, p, Sl.Rt.split(), [w], h))),
  cont: Cont(x, 1n+p, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, f(t), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t r:
    case +t0 Inl{m}:
      Sc.fix.more(x, 1n, p, f(t0), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w, g, no, m)
    case None{} Inr{m}:
      %Equal.sym(Fl.Step, f(t), Fl.Step.stuck{}, stuck) : Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, _, Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      Sc.fix.none(x, Sn.Code.steps(x), 1n, p, Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w, g, no, m)
    case Some{Fl.Two{+q1, +u, +v}} Inr{Tuple{+w1, Tuple{+i, Tuple{e, Tuple{live, Tuple{after, holds_c}}}}}}:
      +t1 = Fl.Val.is_data(Fl.Val.tup{q1, u, v})
      +holds = {holds_c : Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.pair{q1}, Bool.and(Bool.or(Cd.Quan.is_dead(q1), Fl.Val.is_data.go(u, False{})), Fl.Val.is_data.go(v, False{})), Gc.Tree.con{Re.Val.tree(u, False{}), Gc.Tree.con{Re.Val.tree(v, False{}), Gc.Tree.nil{}}}}, w1)}
      Sc.fix.ret(x, Sn.Code.steps(x), 1n, p, f(Some{Fl.Two{q1, u, v}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w, w1, i, g, no, e, {\{Tuple: a => \{Tuple: u2 => e2 => (%Equal.sym(Nt.Wd, w1, Nt.Wd.ptr{Nt.Cell.pair{q1}, t1, a, u2}, e2) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}; {==}); \{}}; \{}} : @i2: Hp.Ex(Nat, a2 => Hp.Ex(Bool, u3 => {w1 == Nt.Wd.ptr{Nt.Cell.pair{q1}, t1, a2, u3} : Nt.Wd})) -> {Nt.Test.run(Nt.Test.none{}, w1, w1) == Some{False{}} : Maybe<&2, Bool>}}(Sh.pointer(i, Nt.Cell.pair{q1}, {==}, t1, Re.trees.of(u, v), w1, holds)), cont(q1, u, v, i, live, after, w1, holds, good))

def no.pair(+v: Fl.Val, +a: Sv.Ad, term: K.Yes(Fl.Val.is_term(v)), other: K.No(Ss.Is.pair(v))) -> {Nt.Test.run(Nt.Test.is_pair{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  %other : {Nt.Test.run(Nt.Test.is_pair{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
  Sv.test.pair(v, a, Nt.Wd.none{}, term)

# a value that is no pair, but may be a constructor
def pair.other(n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +g: {Ss.exp.state(h, ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, v, a),
  +other: K.No(Ss.Is.pair(v)), cont: Cont(x, n, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sc.fix.zero(x, 1n, f(Fl.Val.two(v)), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, no.pair(v, a, term, other))
    case 1n+(+p):
      pair.res(Fl.Val.two(v), x, p, c, f, stuck, ls, h, ea, Sv.Val.word(v, a), g, no.pair(v, a, term, other), Sg.two.good(v, good),
        Ss.split(x, fine, h, live, room, v, term, good, other, Sv.Val.word(v, a), holds, p), cont)

# the pair that v is
def pair.all(v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +g: {Ss.exp.state(h, ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, v, a),
  cont: Cont(x, n, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.rfl{}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.opq{}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, a1, b1}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), [ea], c, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, {==},
        cont(q1, a1, b1, h, live, after.same(Fl.Split.room(), h), Sv.Val.word(v, a), holds, Sg.two.good(v, good)))
    case Fl.Val.ctor{+k1, +vs1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.nat{+n1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.u32{+u1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.word{+n1, +w1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.odd{+k1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.fun{+f1, +vs1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.exp{+f1, +vs1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.nil{}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.con{+a1, +b1}:
      pair.other(n, v, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)

# the components in the environment, once the pair is in a local
def pair.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a0: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a0, room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a0, h, i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: K.Yes(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Te.with.loads(m, env), k, 1n+m, Nt.Wds.snoc(ls, w), i, Te.snoc.snoc(e, u, v), fs}):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  +a1 = Sp.at.local(x, a0, room, p0, at, w, i, live, after)
  +l0 = {Te.load.loc(m) : Nt.Exp}
  -t1 = Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i)
  +l1 = {Nt.Exp.load{Nt.Exp.loc{m}, 1n} : Nt.Exp}
  -t2 = Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i)
  +hs = load.pair(x, Nat.add(a0, room), p0, at, w, i, q1, u, v, holds)
  +hu = K.p2.fst(t1, t2, hs)
  +hv = K.p2.snd(t1, t2, hs)
  +a2 = Sp.at.value(x, room, p1, a1, l0, u, hu, K.and.l(Re.is_good.value(u), Re.is_good.value(v), good))
  ih(Sp.Pt.value(Sp.Pt.value(p1, l0, u), l1, v), Sp.at.value(x, room, Sp.Pt.value(p1, l0, u), a2, l1, v, hv, K.and.r(Re.is_good.value(u), Re.is_good.value(v), good)))

def split.run(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{m}, Nt.Wds.snoc(ls, w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn.Sim(x, n, d, Sp.Pt{Te.with.loads(m, env), k, 1n+m, Nt.Wds.snoc(ls, w), i, Te.snoc.snoc(e, u, v), fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Some{Fl.Two{q1, u, v}}, d, e, fs), Nt.Ins.run(n, if.first(c, m, d, env, k), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +t4 = Te3.is_eq.is_dead(c, q1)
  +t3 = Nt.Wds.snoc(ls, w)
  +t2 = Sn.Gen.code(Te.gen.with(d, m, env, k))
  +t1 = Fl.Val.is_data(Fl.Val.tup{q1, u, v})
  +b = t4
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Te.snoc.snoc(e, u, v), fs}), Nt.Ins.run(n, if.first(c, m, d, env, k), t3, Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, t2, Sl.Ins.stuck()), t3, Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, b, Sl.Test.first(c), Nt.Exp.loc{m}, t2, Sl.Ins.stuck(), t3, i, Ss.Fix.fs(x), w, g,
      {\{Tuple: +a => \{Tuple: +u2 => e2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.pair{q1}, t1, a, u2}, e2) : {Nt.Test.run(Sl.Test.first(c), _, Nt.Wd.none{}) == Some{t4} : Maybe<&2, Bool>}; {\{True: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{False: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{}}} : @c2: Bool -> @q12: Bk.Quan -> {Nt.Test.run(Sl.Test.first(c2), Nt.Wd.ptr{Nt.Cell.pair{q12}, t1, a, u2}, Nt.Wd.none{}) == Some{Te3.is_eq.is_dead(c2, q12)} : Maybe<&2, Bool>}}(c, q1)); \{}}; \{}} : @i2: Hp.Ex(Nat, a2 => Hp.Ex(Bool, u3 => {w == Nt.Wd.ptr{Nt.Cell.pair{q1}, t1, a2, u3} : Nt.Wd})) -> {run.first(c, w) == Some{t4} : Maybe<&2, Bool>}}(Sh.pointer(i, Nt.Cell.pair{q1}, {==}, t1, Re.trees.of(u, v), w, holds))),
    By.bool(b, b2 => Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b2, Fl.State{d, Te.snoc.snoc(e, u, v), fs}), Nt.Ins.run(n, Sr.Pick(b2, t2, Sl.Ins.stuck()), t3, Ss.Here.state(i), Ss.Fix.fs(x))), ih, St.ends.halt(x, Sn.Code.steps(x), 1n, n, t3, i, Ss.Fix.fs(x))))

# room for a words and c more is room for a words

def sim.split(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: K.Yes(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.split{c, b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      -t1 = Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), if.first(c, m, d, env, k)), ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.split{c, b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.with(d, m, env, k), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, b), Te2.if.first(c, m, i)), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.split(c, Fl.Val.two(v), d, e, fs), t1,
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.two(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => {\{Tuple: good => \{Tuple: g => holds => pair.all(v, n, x, fine, if.first(c, m, d, env, k), t => Fl.Step.split(c, t, d, e, fs), {==}, ls, h, Ssim_at.at.live(x, Nat.add(Fl.Split.room(), room), env, k, m, ls, h, e, fs, at), Ssim_at.at.room(x, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, {==}), Sl.Atom.exp(env, b), a, term, good, g, holds, +q1 => +u => +v2 => +i2 => live => after => +w => +holds2 => good2 => split.run(x, n, c, d, env, k, m, ls, h, e, fs, q1, u, v2, i2, w, Ssim_op.get.new(x, Nat.add(Fl.Split.room(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i2), holds2, pair.point(x, n, d, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, q1, u, v2, i2, live, after, w, holds2, good2, ih))); \{}}; \{}} : @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.two(v), d, e, fs), t1)}(given)))

def dead.word(+q1: Bk.Quan, +d: Bool, +w: Nt.Wd, i: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u} : Nt.Wd}))) -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u}, e) : {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}
      {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q12: Bk.Quan -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, Nt.Wd.ptr{Nt.Cell.pair{q12}, d, a, u}, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q12)} : Maybe<&2, Bool>}}(q1)

def sim.unpair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: K.Yes(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.unpair{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t12 = Sl.Code.gen(d, Te.with.loc3(m, env), k, 2n+m)
      +t11: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t10: Nt.Test = Nt.Test.pair{Bk.Quan.Q0{}}
      -t8 = Te.lab.quan3()
      +t7 = Sl.Exp.flag(Nt.Exp.loc{m})
      -t6 = Te.lab.quan2()
      +t1 = Sn.Gen.code(t12)
      -t5 = Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.let{t7, t1}), ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.unpair{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, t12, Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, b), Te2.let.flag(m, i)), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), t5,
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => {\{Tuple: good => \{Tuple: g => holds => pair.all(v, n, x, fine, Nt.Ins.let{t7, t1}, t => Fl.Step.unpair(t, d, e, fs), {==}, ls, h, Ssim_at.at.live(x, Nat.add(Fl.Split.room(), room), env, k, m, ls, h, e, fs, at), Ssim_at.at.room(x, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, {==}), Sl.Atom.exp(env, b), a, term, good, g, holds, +q1 => +u => +v2 => +i3 => +live => after => +w => +holds2 => +good2 => (+t9: Nt.Wd = Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}; (-t4 = Nt.Test.run(t10, w, Nt.Wd.none{}); (+t3 = Nt.Wds.snoc(ls, w); St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Te.lab.quan(q1)), u), v2), fs}}, Nt.Ins.run(n, Nt.Ins.let{t7, t1}, t3, Ss.Here.state(i3), Ss.Fix.fs(x)), Nt.Ins.run(n, t1, Nt.Wds.snoc(t3, t9), Ss.Here.state(i3), Ss.Fix.fs(x)), Sr.run.let(n, t7, t1, t3, Ss.Here.state(i3), Ss.Fix.fs(x), t9, {\{Bk.Quan.Q0: \{Ss.Here: m2 => r => g0 => _ => _ => g2 => t2 => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m2, r, g0), Nt.Exp.loc{m}, t3), Some{w}, g2) : {Nt.Exp.if.run(Nt.Exp.test.run(t10, _, Some{Nt.Wd.none{}}), Some{t8}, Some{t6}) == Some{t8} : Maybe<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Bool>, t4, Some{True{}}, t2) : {Nt.Exp.if.run(_, Some{t8}, Some{t6}) == Some{t8} : Maybe<&2, Nt.Wd>}; {==}); \{}}; \{Bk.Quan.Q1: \{Ss.Here: m2 => r => g0 => _ => _ => g2 => t2 => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m2, r, g0), Nt.Exp.loc{m}, t3), Some{w}, g2) : {Nt.Exp.if.run(Nt.Exp.test.run(t10, _, Some{Nt.Wd.none{}}), Some{t8}, Some{t6}) == Some{t6} : Maybe<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Bool>, t4, Some{False{}}, t2) : {Nt.Exp.if.run(_, Some{t8}, Some{t6}) == Some{t6} : Maybe<&2, Nt.Wd>}; {==}); \{}}; \{Bk.Quan.Q2: \{Ss.Here: m2 => r => g0 => _ => _ => g2 => t2 => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m2, r, g0), Nt.Exp.loc{m}, t3), Some{w}, g2) : {Nt.Exp.if.run(Nt.Exp.test.run(t10, _, Some{Nt.Wd.none{}}), Some{t8}, Some{t6}) == Some{t6} : Maybe<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Bool>, t4, Some{False{}}, t2) : {Nt.Exp.if.run(_, Some{t8}, Some{t6}) == Some{t6} : Maybe<&2, Nt.Wd>}; {==}); \{}}; \{}}}} : @q12: Bk.Quan -> @i2: Ss.Here -> @g2: {Nt.State.exp(Ss.Here.state(i2), Nt.Exp.loc{m}, t3) == Some{w} : Maybe<&2, Nt.Wd>} -> @t2: {t4 == Some{Cd.Quan.is_dead(q12)} : Maybe<&2, Bool>} -> {Nt.State.exp(Ss.Here.state(i2), t7, t3) == Some{Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q12))}} : Maybe<&2, Nt.Wd>}}(q1, i3, Ssim_op.get.new(x, Nat.add(Fl.Split.room(), room), t11, at, w, i3), dead.word(q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v2}), w, Sh.pointer(i3, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v2}), Re.trees.of(u, v2), w, holds2)))), (+j = {t9 : Nt.Wd}; +p0 = {t11 : Sp.Pt}; +p1 = Sp.Pt.local(p0, w, i3); +a1 = Sp.at.local(x, Fl.Split.room(), room, p0, at, w, i3, live, after); +p2 = Sp.Pt.local(p1, j, i3); +a2 = Sp.at.local(x, 0n, room, p1, a1, j, i3, live, Sh.after.refl(i3)); +l0 = {Te.load.loc(m) : Nt.Exp}; +l1 = {Nt.Exp.load{Nt.Exp.loc{m}, 1n} : Nt.Exp}; -t13 = Se.Exp.holds(l1, Re.Tree.of(v2), t3, i3); +hs = load.pair(x, Nat.add(Fl.Split.room(), room), p0, at, w, i3, q1, u, v2, holds2); +hu = K.p2.fst(Se.Exp.holds(l0, Re.Tree.of(u), t3, i3), t13, hs); +hv = K.p2.snd(Se.Exp.holds(l0, Re.Tree.of(u), t3, i3), t13, hs); +q0 = {Te.lab.quan(q1) : Fl.Val}; +p3 = Sp.Pt.value(p2, Nt.Exp.loc{1n+m}, q0); +a3 = Sp.at.value(x, room, p2, a2, Nt.Exp.loc{1n+m}, q0, Sp.at.last(x, room, p1, a1, j, i3, Re.Tree.of(q0), Ssim_ro.leaf.holds(i3, j, {==})), {==}); +p4 = Sp.Pt.value(p3, l0, u); +a4 = Sp.at.value(x, room, p3, a3, l0, u, Se.exp.next(l0, Re.Tree.of(u), t3, i3, i3, 0n, Sh.after.refl(i3), j, hu), K.and.l(Re.is_good.value(u), Re.is_good.value(v2), good2)); ih(Sp.Pt.value(p4, l1, v2), Sp.at.value(x, room, p4, a4, l1, v2, Se.exp.next(l1, Re.Tree.of(v2), t3, i3, i3, 0n, Sh.after.refl(i3), j, hv), K.and.r(Re.is_good.value(u), Re.is_good.value(v2), good2))))))))); \{}}; \{}} : @given2: St.Given(t11, b, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Fl.Val.two(v), d, e, fs), t5)}(given)))

# A constructor
# -------------

# a code goes on with the value v in a new local, after at most a new words

def ctor.some(n: Nat, +k1: List<&2, Word(8n)>, +d1: Bool, +xs: Gc.Tree, +a: Sv.Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, Sv.Tree.word(Re.Ctor.tree(n, k1, d1, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Sv.either(u => {Nt.Test.run(Nt.Test.none{}, u, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d1, Sl.Tree.of(k1, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k1, 1n+p}, d1, Sv.Ad.a(a), Sv.Ad.u(a)}, {==}, b => s => k => u => {==})

def norm.of.some(t: Maybe<&2, Fl.Val>, +k1: List<&2, Word(8n)>, +a: Sv.Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(Fl.Norm.of(k1, t), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match t:
    case Some{+vs}:
      ctor.some(Fl.Val.length(vs), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs}), Re.Val.tree(vs, True{}), a, y)
    case None{}:
      {==}

# what Code.norm gives is a value for the low language too
def Some.word(t: Maybe<&2, Fl.Val>, +a: Sv.Ad, +y: Nt.Wd) -> Data:
  match t:
    case Some{u}:
      {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}
    case None{}:
      Unit

def norm.res(t: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Ss.exp.state(h, ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +no: {Te.run.is_ctor(w) == Some{False{}} : Maybe<&2, Bool>}, good: K.Yes(Sg.Maybe.good(t)), s: @+a: Sv.Ad -> @+y: Nt.Wd -> Some.word(t, a, y),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.run.norm(x, p, w, h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, t, Ss.run.norm(x, p, w, h))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(t, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t r:
    case +t0 Inl{r0}:
      Sc.fix.more(x, 1n, p, Fl.Step.bind(t0, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), w, g, no, r0)
    case None{} Inr{r0}:
      Sc.fix.none(x, Sn.Code.steps(x), 1n, p, Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), w, g, no, r0)
    case Some{+u} Inr{Tuple{+w1, Tuple{+i, Tuple{e1, Tuple{live, Tuple{after, holds_c}}}}}}:
      +holds = {holds_c : Ss.Here.holds(i, Re.Val.tree(u, False{}), w1)}
      Sc.fix.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.bind(Some{u}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), w, w1, i, g, no, e1, {\{Tuple: +a2 => e2 => (%Equal.sym(Nt.Wd, w1, Sv.word.of(u, a2), e2) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}; s(a2, Sv.Val.word(u, a2))); \{}} : @r2: Hp.Ex(Sv.Ad, a3 => {w1 == Sv.word.of(u, a3) : Nt.Wd}) -> {Nt.Test.run(Nt.Test.none{}, w1, w1) == Some{False{}} : Maybe<&2, Bool>}}(Sv.tree.word(Re.Tree.of(u), i, w1, Sp.tree.value(u), holds)), Ssim_at.bind.point(x, 1n+p, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, u, i, live, after, w1, holds, good, ih))

def no.ctor(+v: Fl.Val, +a: Sv.Ad, term: K.Yes(Fl.Val.is_term(v)), other: K.No(Sv.Is.ctor(v))) -> {Sv.run.is_ctor(v, a) == Some{False{}} : Maybe<&2, Bool>}:
  %other : {Sv.run.is_ctor(v, a) == Some{_} : Maybe<&2, Bool>}
  Sv.test.is_ctor(v, a, Nt.Wd.none{}, term)

# a value that is no constructor, but may be a pair that is one
def norm.other(n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)),
  +g: {Ss.exp.state(h, ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, v, a), +o1: K.No(Sv.Is.ctor(v)), o2: K.No(Maybe.is_some(&2, Fl.View, Fl.Val.view(v))),
  ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sc.fix.zero(x, 1n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, no.ctor(v, a, term, o1))
    case 1n+(+p):
      norm.res(Fl.Val.norm(v), x, p, d, room, env, k, m, ls, h, e, fs, at, ea, Sv.Val.word(v, a), g, no.ctor(v, a, term, o1), Sg.norm.good(v, good), +c => +y => {\{Fl.Val.tup: \{Bk.Quan.Q0: \{Fl.Val.lab: _ => _ => Unit{}; \{Fl.Val.rfl: _ => Unit{}; \{Fl.Val.opq: _ => Unit{}; \{Fl.Val.tup: _ => _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => _ => Unit{}; \{Fl.Val.nat: _ => _ => Unit{}; \{Fl.Val.u32: _ => _ => Unit{}; \{Fl.Val.word: _ => _ => _ => Unit{}; \{Fl.Val.odd: _ => _ => Unit{}; \{Fl.Val.fun: _ => _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => _ => Unit{}; \{Fl.Val.nil: _ => Unit{}; \{Fl.Val.con: _ => _ => _ => Unit{}; \{}}}}}}}}}}}}}}; \{Bk.Quan.Q1: \{Fl.Val.lab: k2 => b => norm.of.some(Fl.Val.fields(15n, b), k2, c, y); \{Fl.Val.rfl: _ => Unit{}; \{Fl.Val.opq: _ => Unit{}; \{Fl.Val.tup: _ => _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => _ => Unit{}; \{Fl.Val.nat: _ => _ => Unit{}; \{Fl.Val.u32: _ => _ => Unit{}; \{Fl.Val.word: _ => _ => _ => Unit{}; \{Fl.Val.odd: _ => _ => Unit{}; \{Fl.Val.fun: _ => _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => _ => Unit{}; \{Fl.Val.nil: _ => Unit{}; \{Fl.Val.con: _ => _ => _ => Unit{}; \{}}}}}}}}}}}}}}; \{Bk.Quan.Q2: \{Fl.Val.lab: k2 => b => norm.of.some(Fl.Val.fields(15n, b), k2, c, y); \{Fl.Val.rfl: _ => Unit{}; \{Fl.Val.opq: _ => Unit{}; \{Fl.Val.tup: _ => _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => _ => Unit{}; \{Fl.Val.nat: _ => _ => Unit{}; \{Fl.Val.u32: _ => _ => Unit{}; \{Fl.Val.word: _ => _ => _ => Unit{}; \{Fl.Val.odd: _ => _ => Unit{}; \{Fl.Val.fun: _ => _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => _ => Unit{}; \{Fl.Val.nil: _ => Unit{}; \{Fl.Val.con: _ => _ => _ => Unit{}; \{}}}}}}}}}}}}}}; \{}}}}; \{Fl.Val.lab: _ => Unit{}; \{Fl.Val.rfl: Unit{}; \{Fl.Val.opq: Unit{}; \{Fl.Val.ctor: +k1 => +vs1 => ctor.some(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), c, y); \{Fl.Val.nat: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => Unit{}; \{Fl.Val.fun: _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => Unit{}; \{Fl.Val.nil: Unit{}; \{Fl.Val.con: _ => _ => Unit{}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> Some.word(Fl.Val.norm(v2), c, y)}(v),
        Ss.norm(x, fine, h, Ssim_at.at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), Ssim_at.at.room(x, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, {==}), v, term, good, o2, Sv.Val.word(v, a), holds, p), ih)

def norm.all(v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)),
  +g: {Ss.exp.state(h, ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.rfl{}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.opq{}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Ssim_at.bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, v, h, Ssim_at.at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(v, a), holds, good, ih))
    case Fl.Val.nat{+n1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Ssim_at.bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, v, h, Ssim_at.at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(v, a), holds, good, ih))
    case Fl.Val.u32{+u1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Ssim_at.bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, v, h, Ssim_at.at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(v, a), holds, good, ih))
    case Fl.Val.word{+n1, +w1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.code.gen(d, env, m, k), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Ssim_at.bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, v, h, Ssim_at.at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(v, a), holds, good, ih))
    case Fl.Val.odd{+k1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.nil{}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      norm.other(n, v, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)

def sim.norm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Norm.room(), room)), +fits: K.Yes(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.norm{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      -t1 = Nt.Ins.run(n, Sl.Ins.norm(Sl.Atom.exp(env, b), Sn.code.gen(d, env, m, k)), ls, Ss.Here.state(h), Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.norm{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), Fl.Norm.room(), i => Sl.Ins.norm(Sl.Atom.exp(env, b), i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Norm.room(), room), at, b, fits, s, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), t1,
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => {\{Tuple: good => \{Tuple: g => holds => norm.all(v, n, x, fine, d, room, env, k, m, ls, h, e, fs, at, Sl.Atom.exp(env, b), a, term, good, g, holds, ih); \{}}; \{}} : @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), t1)}(given)))

# A value that is stored as a pair
# --------------------------------

def Sort.is_value(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case _:
      False{}

def sort.not(-g: Data, -s: Nt.Sort, no: K.No(Sort.is_value(s)), e: {s == Nt.Sort.value{} : Nt.Sort}) -> g:
  K.ff(g, (%no : K.Yes(_); %Equal.sym(Nt.Sort, s, Nt.Sort.value{}, e) : K.Yes(Sort.is_value(_)); {==}))

# the test of a pair says no of any other value
def first.not(c: Bool, w: Nt.Wd, value: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}:
  match c w:
    case _ Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      {==}
    case True{} Nt.Wd.ptr{Nt.Cell.pair{+q1}, +d1, +a1, _}:
      K.ft({Nt.Test.run(Sl.Test.first(c), Nt.Wd.ptr{Nt.Cell.pair{q1}, d1, a1, False{}}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, c, False{}, no))
    case _ Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      {==}
    case _ Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      {==}
    case _ Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      {==}
    case _ Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      {==}
    case _ Nt.Wd.arr{_, _, _, _}:
      {==}
    case True{} Nt.Wd.flat{+ws1, +p1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case _ Nt.Wd.ctor{_}:
      {==}
    case _ Nt.Wd.odd{_}:
      {==}
    case _ Nt.Wd.lab{_}:
      {==}
    case _ Nt.Wd.rfl{}:
      {==}
    case _ Nt.Wd.opq{}:
      {==}
    case _ Nt.Wd.nil{}:
      {==}
    case _ Nt.Wd.nat{_}:
      {==}
    case _ Nt.Wd.word{_, _}:
      {==}
    case _ Nt.Wd.u32{_}:
      {==}
    case _ Nt.Wd.fun{_}:
      {==}
    case _ Nt.Wd.exp{_}:
      {==}
    case True{} Nt.Wd.none{}:
      sort.not({Nt.Test.run(Sl.Test.first(c), w, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.hdr{+n1, +f1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.fwd{+a1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.adr{+a1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.num{+n1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.slot{+a1, +n1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case True{} Nt.Wd.raw{+bs1}:
      sort.not({run.first(c, w) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.ptr{Nt.Cell.pair{+q1}, +d1, +a1, _}:
      K.ft({Nt.Test.run(Sl.Test.first(c), Nt.Wd.ptr{Nt.Cell.pair{q1}, d1, a1, c}, Nt.Wd.none{}) == Some{c} : Maybe<&2, Bool>}, K.inj.of3(c, no))
    case False{} Nt.Wd.flat{+ws1, +p1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.none{}:
      sort.not({Nt.Test.run(Sl.Test.first(c), w, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.hdr{+n1, +f1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.fwd{+a1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.adr{+a1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.num{+n1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.slot{+a1, +n1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)
    case False{} Nt.Wd.raw{+bs1}:
      sort.not({run.first(c, w) == Some{c} : Maybe<&2, Bool>}, Nt.Wd.sort(w), {==}, value)

def pair.no(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), no: K.No(Ss.Is.pair(v))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, if.first(c, m, d, env, k), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x))):
  +w = Sv.Val.word(v, a)
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, if.first(c, m, d, env, k), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, False{}, Sl.Test.first(c), Nt.Exp.loc{m}, Sn.Gen.code(Te.gen.with(d, m, env, k)), Sl.Ins.stuck(), Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x), w, Ssim_op.get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h),
      first.not(c, w, Sv.word.sort(v, a, term), (%no : {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.pair(v, a, Nt.Wd.none{}, term)))),
    St.ends.halt(x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x)))

def pair.on(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +a: Sv.Ad, +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +holds: Sv.holds.of(h, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), Nt.Ins.run(n, if.first(c, m, d, env, k), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.rfl{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.opq{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      split.run(x, n, c, d, env, k, m, ls, h, e, fs, q1, a1, b1, h, Sv.Val.word(v, a), Ssim_op.get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Sv.Val.word(v, a), h), holds, pair.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, q1, a1, b1, h, Ssim_at.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sv.Val.word(v, a), holds, Sg.two.good(Fl.Val.tup{q1, a1, b1}, good), ih))
    case Fl.Val.ctor{+k1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.nat{+n1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.u32{+u1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.word{+n1, +w1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.odd{+k1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.fun{+f1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.exp{+f1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.nil{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})
    case Fl.Val.con{+a1, +b1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, v, a, term, {==})

def sim.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: K.Yes(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.pair{c, b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t4 = Ss.Here.state(h)
      +t2 = if.first(c, m, d, env, k)
      -t1 = Nt.Ins.run(n, Nt.Ins.let{Sl.Atom.exp(env, b), t2}, ls, t4, Ss.Fix.fs(x))
      +s = {Fl.State{Fl.Code.pair{c, b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.with(d, m, env, k), 0n, i => Nt.Ins.let{Sl.Atom.exp(env, b), Te2.if.first(c, m, i)}, ls, t4, Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), t1,
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => (-t3 = Fl.Step.split(c, Fl.Val.pair(v), d, e, fs); {\{Tuple: good => \{Tuple: g => holds => St.ends.same(x, Sn.Code.steps(x), 1n, n, t3, t1, Nt.Ins.run(n, t2, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), t4, Ss.Fix.fs(x)), Sr.run.let(n, Sl.Atom.exp(env, b), t2, ls, t4, Ss.Fix.fs(x), Sv.Val.word(v, a), g), pair.on(v, x, n, c, d, room, env, k, m, ls, h, e, fs, at, a, term, good, holds, ih)); \{}}; \{}} : @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t3, t1)}(given))))
