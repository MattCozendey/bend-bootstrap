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

def and.l(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(a):
  K.and.l(a, b, h)

def and.r(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(b):
  K.and.r(a, b, h)

# Heaps
# -----

def sum.le(+a: Nat, +c: Nat, +b: Nat) -> Gc.Le(Nat.add(a, b), Nat.add(Nat.add(a, c), b)):
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), K.add.assoc(a, c, b)) : Gc.Le(Nat.add(a, b), _)
  K.le.mono(a, b, Nat.add(c, b), Sh.le.up(c, b))

def after.more(+a: Nat, +c: Nat, h: Ss.Here, i: Ss.Here, after: Ss.Here.after(a, h, i)) -> Ss.Here.after(Nat.add(a, c), h, i):
  match h i after:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+m2, +r2, +g2, +new2, +old2} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Nat.add(a, Gc.Regs.hp(r)), Nat.add(Nat.add(a, c), Gc.Regs.hp(r)), l, sum.le(a, c, Gc.Regs.hp(r)))))))

# the same heap
def after.same(+a: Nat, +h: Ss.Here) -> Ss.Here.after(a, h, h):
  after.more(0n, a, h, h, Sh.after.refl(h))

# Values in new locals
# --------------------

# the word i of the pair in the newest local
def load.pair(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(Se.Exp.holds(Nt.Exp.load{Nt.Exp.loc{Sp.Pt.n(p)}, 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), Se.Exp.holds(Nt.Exp.load{Nt.Exp.loc{Sp.Pt.n(p)}, 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v))
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Se.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

# The head and the tail of a list
# -------------------------------

def open.last(+x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +hu: Ss.Here.holds(h, Re.Tree.of(u), w), +hv: Ss.Here.holds(h, Re.Tree.of(v), y),
  live: Ss.Here.live(x, h), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m)), Nt.Wds.snoc(Nt.Wds.snoc(ls, w), y), Ss.Here.state(h), Ss.Fix.fs(x))):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +lv = {live : Ss.Here.live(x, h)}
  +p1 = Sp.Pt.local(p0, w, h)
  +a1 = Sp.at.local(x, 0n, room, p0, at, w, h, lv, Sh.after.refl(h))
  +p2 = Sp.Pt.local(p1, y, h)
  +a2 = Sp.at.local(x, 0n, room, p1, a1, y, h, lv, Sh.after.refl(h))
  +a3 = Sp.at.value(x, room, p2, a2, Nt.Exp.loc{m}, u, Se.exp.next(Nt.Exp.loc{m}, Re.Tree.of(u), Nt.Wds.snoc(ls, w), h, h, 0n, Sh.after.refl(h), y, Sp.at.last(x, room, p0, at, w, h, Re.Tree.of(u), hu)), gu)
  ih(Sp.Pt.value(Sp.Pt.value(p2, Nt.Exp.loc{m}, u), Nt.Exp.loc{1n+m}, v),
    Sp.at.value(x, room, Sp.Pt.value(p2, Nt.Exp.loc{m}, u), a3, Nt.Exp.loc{1n+m}, v, Sp.at.last(x, room, p1, a1, y, h, Re.Tree.of(v), hv), gv))

def open.tail(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), Nt.Wds.snoc(ls, w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{u, v}), Sv.Val.word(Fl.Val.con{u, v}, a)),
  +hu: Ss.Here.holds(h, Re.Tree.of(u), w), +live: Ss.Here.live(x, h), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, a)], h) == Nt.Res.ret{y, Ss.Here.state(h)} : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(v), y))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+y, Tuple{+e2, +hv}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m)), Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x), [Sv.Val.word(Fl.Val.con{u, v}, a)], y, h,
        Sc.exps.one(h, Sl.Atom.exp(env, b), Nt.Wds.snoc(ls, w), Sv.Val.word(Fl.Val.con{u, v}, a), g), e2,
        open.last(x, p, d, room, env, k, m, ls, h, e, fs, at, u, v, w, y, hu, hv, live, gu, gv, ih))

# the word of the atom, with one more local
def again(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: Ss.Here.live(x, h)) -> Hp.Ex(Sv.Ad, a => St.Given(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, h), b, v, a)):
  St.given.word(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, h), b, v, Sn.atom.word(b, Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, h), x, fine, room, Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, live, Sh.after.refl(h)), fits, v, ev))

def open.call(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +c: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), Nt.Wds.snoc(ls, w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, c)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{u, v}), Sv.Val.word(Fl.Val.con{u, v}, c)),
  +hu: Ss.Here.holds(h, Re.Tree.of(u), w), +live: Ss.Here.live(x, h), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x))):
  open.tail(x, fine, p, b, d, room, env, k, m, ls, h, e, fs, at, u, v, c, term, w, g, holds, hu, live, gu, gv,
    Sh.ex.of(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, c)], h) == Nt.Res.ret{y, Ss.Here.state(h)} : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(v), y)),
      Ss.tail(x, fine, h, live, u, v, term, Sv.Val.word(Fl.Val.con{u, v}, c), holds, p)), ih)

def open.next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)),
  +w: Nt.Wd, +hu: Ss.Here.holds(h, Re.Tree.of(u), w), +live: Ss.Here.live(x, h), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  i: Hp.Ex(Sv.Ad, a => St.Given(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, h), b, Fl.Val.con{u, v}, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+c, Tuple{_, Tuple{g, holds}}}:
      open.call(x, fine, p, b, d, room, env, k, m, ls, h, e, fs, at, u, v, c, term, w, g, holds, hu, live, gu, gv, ih)

def open.head(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad,
  ev: {Fl.Atom.val(e, b) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>}, +live: Ss.Here.live(x, h),
  gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{u, v}, a)], h) == Nt.Res.ret{y, Ss.Here.state(h)} : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(u), y))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+y, Tuple{+e2, +hu}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}}, Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}, ls, h, Ss.Fix.fs(x),
        [Sv.Val.word(Fl.Val.con{u, v}, a)], y, h, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, Sv.Val.word(Fl.Val.con{u, v}, a), g), e2,
        open.next(x, fine, p, b, d, room, env, k, m, ls, h, e, fs, at, u, v, term, y, hu, live, gu, gv, again(x, fine, room, env, k, m, ls, h, e, fs, at, b, fits, Fl.Val.con{u, v}, ev, y, live), ih))

def at.live(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{live, _}:
      live

def open.use(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +a: Sv.Ad,
  ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      Inl{(0n, {==})}
    case Fl.Val.rfl{}:
      Inl{(0n, {==})}
    case Fl.Val.opq{}:
      Inl{(0n, {==})}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{(0n, {==})}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.nat{+n1}:
      Inl{(0n, {==})}
    case Fl.Val.u32{+u1}:
      Inl{(0n, {==})}
    case Fl.Val.word{+n1, +w1}:
      Inl{(0n, {==})}
    case Fl.Val.odd{+k1}:
      Inl{(0n, {==})}
    case Fl.Val.fun{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.nil{}:
      Inl{(0n, {==})}
    case Fl.Val.con{+a1, +b1}:
      open.head(x, fine, p, b, fits, d, room, env, k, m, ls, h, e, fs, at, a1, b1, a, ev, and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), good)), g,
        at.live(x, room, env, k, m, ls, h, e, fs, at), and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), good)),
        and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), good),
        Sh.ex.of(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{a1, b1}, a)], h) == Nt.Res.ret{y, Ss.Here.state(h)} : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(a1), y)),
          Ss.head(x, fine, h, at.live(x, room, env, k, m, ls, h, e, fs, at), a1, b1, and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), good)),
            Sv.Val.word(Fl.Val.con{a1, b1}, a), holds, p)), ih)

def open.given(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +a: Sv.Ad,
  ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      open.use(v, x, fine, p, b, fits, d, room, env, k, m, ls, h, e, fs, at, a, ev, good, g, holds, ih)

def sim.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Sn.Sim(x, n, Fl.Code.open{b, d}, p):
  match n p:
    case 0n Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      St.ends.with(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m), 0n, i => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], i}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}))
    case 1n+(+p) Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.open{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m), 0n, i => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], i}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.any(x, fine, Sn.Code.steps(x), 1n, 1n+p, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.open(v, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.open(v, d, e, fs), {==}, {==}),
          +v => +a => ev => given => open.given(v, x, fine, p, b, fits, d, room, env, k, m, ls, h, e, fs, at, a, ev, given, ih)))

# A pair
# ------

# the word of a pair is a pointer
def pair.some(+w: Nt.Wd, -t: Nt.Cell, -d: Bool, i: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
      {==}

# how a code goes on with a pair: with the pair (q1, u, v) in a new local, and the heap i
def Cont(+x: Ss.Fix, +n: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Type:
  @+q1: Bk.Quan -> @+u: Fl.Val -> @+v: Fl.Val -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(Fl.Split.room(), h, i) -> @+w: Nt.Wd -> Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w) ->
    Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, u, v}}), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)))

def cont.use(+x: Ss.Fix, +p: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ea: Nt.Exp, +w0: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w0} : Maybe<&2, Nt.Wd>},
  no: {Nt.Test.run(Nt.Test.is_pair{}, w0, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), +w: Nt.Wd, +i: Ss.Here,
  e: {Ss.Helper.run(x, p, Sl.Rt.split(), [w0], h) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res}, live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Split.room(), h, i), +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w),
  cont: Cont(x, 1n+p, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, f(Some{Fl.Two{q1, u, v}}), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  Sc.fix.ret(x, Sn.Code.steps(x), 1n, p, f(Some{Fl.Two{q1, u, v}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w0, w, i, g, no, e,
    pair.some(w, Nt.Cell.pair{q1}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Sh.pointer(i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds)),
    cont(q1, u, v, i, live, after, w, holds, good))

def pair.res(t: Maybe<&2, Fl.Two>, +x: Ss.Fix, +p: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ea: Nt.Exp, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, good: Ss.T(Sg.Two.good(t)),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.split(), [w], h)), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(t), Ss.Helper.run(x, p, Sl.Rt.split(), [w], h))),
  cont: Cont(x, 1n+p, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, f(t), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t r:
    case +t0 Inl{m}:
      Sc.fix.more(x, 1n, p, f(t0), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w, g, no, m)
    case None{} Inr{m}:
      %Equal.sym(Fl.Step, f(None{}), Fl.Step.stuck{}, stuck) : Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, _, Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      Sc.fix.none(x, Sn.Code.steps(x), 1n, p, Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), w, g, no, m)
    case Some{Fl.Two{+q1, +u, +v}} Inr{Tuple{+w1, Tuple{+i, Tuple{e, Tuple{live, Tuple{after, holds}}}}}}:
      cont.use(x, p, c, f, ls, h, ea, w, g, no, q1, u, v, good, w1, i, e, live, after, holds, cont)

def no.pair(+v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), other: {Ss.Is.pair(v) == False{} : Bool}) -> {Nt.Test.run(Nt.Test.is_pair{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  %other : {Nt.Test.run(Nt.Test.is_pair{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
  Sv.test.pair(v, a, Nt.Wd.none{}, term)

# a value that is no pair, but may be a constructor
def pair.other(n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +other: {Ss.Is.pair(v) == False{} : Bool}, cont: Cont(x, n, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sc.fix.zero(x, 1n, f(Fl.Val.two(v)), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, no.pair(v, a, term, other))
    case 1n+(+p):
      pair.res(Fl.Val.two(v), x, p, c, f, stuck, ls, h, ea, Sv.Val.word(v, a), g, no.pair(v, a, term, other), Sg.two.good(v, good),
        Ss.split(x, fine, h, live, room, v, term, good, other, Sv.Val.word(v, a), holds, p), cont)

# the pair that v is
def pair.all(v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  cont: Cont(x, n, c, f, ls, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      pair.other(n, Fl.Val.lab{k1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.rfl{}:
      pair.other(n, Fl.Val.rfl{}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.opq{}:
      pair.other(n, Fl.Val.opq{}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, a1, b1}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), [ea], c, ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), g, {==},
        cont(q1, a1, b1, h, live, after.same(Fl.Split.room(), h), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), holds, Sg.two.good(Fl.Val.tup{q1, a1, b1}, good)))
    case Fl.Val.ctor{+k1, +vs1}:
      pair.other(n, Fl.Val.ctor{k1, vs1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.nat{+n1}:
      pair.other(n, Fl.Val.nat{n1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.u32{+u1}:
      pair.other(n, Fl.Val.u32{u1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.word{+n1, +w1}:
      pair.other(n, Fl.Val.word{n1, w1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.odd{+k1}:
      pair.other(n, Fl.Val.odd{k1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.fun{+f1, +vs1}:
      pair.other(n, Fl.Val.fun{f1, vs1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.exp{+f1, +vs1}:
      pair.other(n, Fl.Val.exp{f1, vs1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.nil{}:
      pair.other(n, Fl.Val.nil{}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)
    case Fl.Val.con{+a1, +b1}:
      pair.other(n, Fl.Val.con{a1, b1}, x, fine, c, f, stuck, ls, h, live, room, ea, a, term, good, g, holds, {==}, cont)

# Its components
# --------------

def first.live(c: Bool, q1: Bk.Quan, +d: Bool, +a: Nat, +u: Bool) -> {Nt.Test.run(Sl.Test.first(c), Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u}, Nt.Wd.none{}) == Some{Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))} : Maybe<&2, Bool>}:
  match c q1:
    case True{} Bk.Quan.Q0{}:
      {==}
    case True{} Bk.Quan.Q1{}:
      {==}
    case True{} Bk.Quan.Q2{}:
      {==}
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

def first.word(+c: Bool, +q1: Bk.Quan, +d: Bool, +w: Nt.Wd, i: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u} : Nt.Wd}))) ->
  {Nt.Test.run(Sl.Test.first(c), w, Nt.Wd.none{}) == Some{Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u}, e) : {Nt.Test.run(Sl.Test.first(c), _, Nt.Wd.none{}) == Some{Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))} : Maybe<&2, Bool>}
      first.live(c, q1, d, a, u)

# the components in the environment, once the pair is in a local
def pair.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a0: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a0, room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a0, h, i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  +a1 = Sp.at.local(x, a0, room, p0, at, w, i, live, after)
  +l0 = {Nt.Exp.load{Nt.Exp.loc{m}, 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Nt.Exp.loc{m}, 1n} : Nt.Exp}
  +hs = load.pair(x, Nat.add(a0, room), p0, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i), hs)
  +hv = Sh.snd(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i), hs)
  +a2 = Sp.at.value(x, room, p1, a1, l0, u, hu, and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(Sp.Pt.value(p1, l0, u), l1, v), Sp.at.value(x, room, Sp.Pt.value(p1, l0, u), a2, l1, v, hv, and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def split.pick(b: Bool, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  match b:
    case True{}:
      ih
    case False{}:
      St.ends.halt(x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x))

def split.run(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{m}, Nt.Wds.snoc(ls, w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Some{Fl.Two{q1, u, v}}, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +b = Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs}), Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, b, Sl.Test.first(c), Nt.Exp.loc{m}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck(), Nt.Wds.snoc(ls, w), i, Ss.Fix.fs(x), w, g,
      first.word(c, q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, Sh.pointer(i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds))),
    split.pick(b, x, n, d, env, k, m, ls, h, e, fs, u, v, i, w, ih))

def split.cont(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Cont(x, n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, t => Fl.Step.split(c, t, d, e, fs), ls, h):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    split.run(x, n, c, d, env, k, m, ls, h, e, fs, q1, u, v, i, w, get.new(x, Nat.add(Fl.Split.room(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i), holds, pair.point(x, n, d, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, q1, u, v, i, live, after, w, holds, good, ih))

def room.of(r: Gc.Regs, +a: Nat, +c: Nat, room: Gc.Regs.room(r, Nat.add(a, c))) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      K.le.trans(Nat.add(a, hp), Nat.add(Nat.add(a, c), hp), lim, sum.le(a, c, hp), room)

# room for a words and c more is room for a words
def at.room(-x: Ss.Fix, a: Nat, +c: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, c)), some: Ss.T(Nat.is_lt(0n, a))) -> Ss.Here.room(h, a):
  match a h at:
    case 1n+(+p) Ss.Here{_, +r, _, _, _} Tuple{_, Tuple{room, _}}:
      room.of(r, 1n+p, c, room)
    case 0n +h0 _:
      K.ff(Ss.Here.room(h0, 0n), some)

def split.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.two(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(v, n, x, fine, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, t => Fl.Step.split(c, t, d, e, fs), {==}, ls, h, at.live(x, Nat.add(Fl.Split.room(), room), env, k, m, ls, h, e, fs, at), at.room(x, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, {==}), Sl.Atom.exp(env, b), a, term, good, g, holds,
        split.cont(x, n, c, d, room, env, k, m, ls, h, e, fs, at, ih))

def sim.split(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.split{c, b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.split{c, b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), i, Sl.Ins.stuck()}), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.split(c, Fl.Val.two(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.two(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => split.given(x, fine, n, c, b, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, ih)))

# The same with the quantity
# --------------------------

def flag.of(q1: Bk.Quan, i: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}) -> {Nt.State.exp(Ss.Here.state(i), Sl.Exp.flag(e), ls) == Some{Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}} : Maybe<&2, Nt.Wd>}:
  match q1 i:
    case Bk.Quan.Q0{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q1{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q2{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}

def dead.live(q1: Bk.Quan, +d: Bool, +a: Nat, +u: Bool) -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u}, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}:
  match q1:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def dead.word(+q1: Bk.Quan, +d: Bool, +w: Nt.Wd, i: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u} : Nt.Wd}))) -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, Tuple{+u, e}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.pair{q1}, d, a, u}, e) : {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}
      dead.live(q1, d, a, u)

def unpair.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Split.room(), h, i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m, Nt.Wds.snoc(Nt.Wds.snoc(ls, w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), fs}):
  +j = {Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Nt.Wd}
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  +a1 = Sp.at.local(x, Fl.Split.room(), room, p0, at, w, i, live, after)
  +p2 = Sp.Pt.local(p1, j, i)
  +a2 = Sp.at.local(x, 0n, room, p1, a1, j, i, live, Sh.after.refl(i))
  +l0 = {Nt.Exp.load{Nt.Exp.loc{m}, 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Nt.Exp.loc{m}, 1n} : Nt.Exp}
  +hs = load.pair(x, Nat.add(Fl.Split.room(), room), p0, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i), hs)
  +hv = Sh.snd(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i), hs)
  +q0 = {Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Fl.Val}
  +p3 = Sp.Pt.value(p2, Nt.Exp.loc{1n+m}, q0)
  +a3 = Sp.at.value(x, room, p2, a2, Nt.Exp.loc{1n+m}, q0, Sp.at.last(x, room, p1, a1, j, i, Re.Tree.of(q0), Sp.leaf.here(i, j, {==})), {==})
  +p4 = Sp.Pt.value(p3, l0, u)
  +a4 = Sp.at.value(x, room, p3, a3, l0, u, Se.exp.next(l0, Re.Tree.of(u), Nt.Wds.snoc(ls, w), i, i, 0n, Sh.after.refl(i), j, hu), and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(p4, l1, v), Sp.at.value(x, room, p4, a4, l1, v, Se.exp.next(l1, Re.Tree.of(v), Nt.Wds.snoc(ls, w), i, i, 0n, Sh.after.refl(i), j, hv), and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def unpair.run(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{m}, Nt.Wds.snoc(ls, w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m, Nt.Wds.snoc(Nt.Wds.snoc(ls, w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Some{Fl.Two{q1, u, v}}, d, e, fs), Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}, Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m)), Nt.Wds.snoc(Nt.Wds.snoc(ls, w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), Ss.Here.state(i), Ss.Fix.fs(x)),
    Sr.run.let(n, Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}, flag.of(q1, i, Nt.Exp.loc{m}, Nt.Wds.snoc(ls, w), w, g,
      dead.word(q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, Sh.pointer(i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds)))), ih)

def unpair.cont(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Cont(x, n, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}, t => Fl.Step.unpair(t, d, e, fs), ls, h):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    unpair.run(x, n, d, env, k, m, ls, h, e, fs, q1, u, v, i, w, get.new(x, Nat.add(Fl.Split.room(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, i), holds, unpair.point(x, n, d, room, env, k, m, ls, h, e, fs, at, q1, u, v, i, live, after, w, holds, good, ih))

def unpair.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Fl.Val.two(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(v, n, x, fine, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}, t => Fl.Step.unpair(t, d, e, fs), {==}, ls, h, at.live(x, Nat.add(Fl.Split.room(), room), env, k, m, ls, h, e, fs, at), at.room(x, Fl.Split.room(), room, env, k, m, ls, h, e, fs, at, {==}), Sl.Atom.exp(env, b), a, term, good, g, holds,
        unpair.cont(x, n, d, room, env, k, m, ls, h, e, fs, at, ih))

def sim.unpair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.unpair{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.unpair{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), i}), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.pair(Sl.Atom.exp(env, b), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{m}), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+m}, Sl.Exp.loads(2n, m, 0n)}, env), k, 2n+m))}), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => unpair.given(x, fine, n, b, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, ih)))

# A constructor
# -------------

# a code goes on with the value v in a new local, after at most a new words
def bind.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(e, v), fs}):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  ih(Sp.Pt.value(p1, Nt.Exp.loc{m}, v), Sp.at.value(x, room, p1, Sp.at.local(x, a, room, p0, at, w, i, live, after), Nt.Exp.loc{m}, v, Sp.at.last(x, Nat.add(a, room), p0, at, w, i, Re.Tree.of(v), holds), good))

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

def norm.some(v: Fl.Val, +a: Sv.Ad, +y: Nt.Wd) -> Some.word(Fl.Val.norm(v), a, y):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.lab{+k2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.rfl{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.opq{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nat{+n2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.u32{+u2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.word{+n2, +w2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.odd{+k2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.fun{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.exp{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nil{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.con{+a2, +b2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{+k2}, +b}:
      norm.of.some(Fl.Val.fields(15n, b), k2, a, y)
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{+n2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{+u2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{+n2, +w2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{+k2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{+a2, +b2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{+k2}, +b}:
      norm.of.some(Fl.Val.fields(15n, b), k2, a, y)
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{+n2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{+u2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{+n2, +w2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{+k2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{+f2, +vs2}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, +b}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{+a2, +b2}, +b}:
      Unit{}
    case Fl.Val.lab{+k1}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.ctor{+k1, +vs1}:
      ctor.some(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), a, y)
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      Unit{}
    case Fl.Val.fun{+f1, +vs1}:
      Unit{}
    case Fl.Val.exp{+f1, +vs1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a1, +b1}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      {==}

# the word that Rt.norm gives is not none
def gives.some(+i: Ss.Here, +u: Fl.Val, +w: Nt.Wd, s: @+a: Sv.Ad -> @+y: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}, r: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(u), a) : Nt.Wd})) ->
  {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  match r:
    case Tuple{+a, e}:
      %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(u), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
      s(a, Sv.Val.word(u, a))

def norm.use(+x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +u: Fl.Val, good: Ss.T(Re.Val.is_good(u, Re.Place.value{})),
  s: @+a: Sv.Ad -> @+y: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}, +w1: Nt.Wd, +i: Ss.Here,
  e1: {Ss.Helper.run(x, p, Sl.Rt.norm(), [w], h) == Nt.Res.ret{w1, Ss.Here.state(i)} : Nt.Res}, live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Norm.room(), h, i), +holds: Ss.Here.holds(i, Re.Tree.of(u), w1), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(Some{u}, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  Sc.fix.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.bind(Some{u}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), w, w1, i, g, no, e1,
    gives.some(i, u, w1, s, Sv.tree.word(Re.Tree.of(u), i, w1, Sp.tree.value(u), holds)), bind.point(x, 1n+p, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, u, i, live, after, w1, holds, good, ih))

def norm.res(t: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, good: Ss.T(Sg.Maybe.good(t)), s: @+a: Sv.Ad -> @+y: Nt.Wd -> Some.word(t, a, y),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.norm(), [w], h)), Ss.Gives.maybe(x, Fl.Norm.room(), h, t, Ss.Helper.run(x, p, Sl.Rt.norm(), [w], h))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(t, d, e, fs), Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t r:
    case +t0 Inl{r0}:
      Sc.fix.more(x, 1n, p, Fl.Step.bind(t0, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), w, g, no, r0)
    case None{} Inr{r0}:
      Sc.fix.none(x, Sn.Code.steps(x), 1n, p, Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), w, g, no, r0)
    case Some{+u} Inr{Tuple{+w1, Tuple{+i, Tuple{e1, Tuple{live, Tuple{after, holds}}}}}}:
      norm.use(x, p, d, room, env, k, m, ls, h, e, fs, at, ea, w, g, no, u, good, s, w1, i, e1, live, after, holds, ih)

def no.ctor(+v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), other: {Sv.Is.ctor(v) == False{} : Bool}) -> {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  %other : {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
  Sv.test.is_ctor(v, a, Nt.Wd.none{}, term)

# a value that is no constructor, but may be a pair that is one
def norm.other(n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +o1: {Sv.Is.ctor(v) == False{} : Bool}, o2: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool},
  ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sc.fix.zero(x, 1n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, no.ctor(v, a, term, o1))
    case 1n+(+p):
      norm.res(Fl.Val.norm(v), x, p, d, room, env, k, m, ls, h, e, fs, at, ea, Sv.Val.word(v, a), g, no.ctor(v, a, term, o1), Sg.norm.good(v, good), +c => +y => norm.some(v, c, y),
        Ss.norm(x, fine, h, at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), at.room(x, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, {==}), v, term, good, o2, Sv.Val.word(v, a), holds, p), ih)

def norm.all(v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      norm.other(n, Fl.Val.lab{k1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.rfl{}:
      norm.other(n, Fl.Val.rfl{}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.opq{}:
      norm.other(n, Fl.Val.opq{}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      norm.other(n, Fl.Val.tup{q1, a1, b1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{Fl.Val.ctor{k1, vs1}}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.ctor{k1, vs1}, a), g, Sv.test.is_ctor(Fl.Val.ctor{k1, vs1}, a, Nt.Wd.none{}, term),
        bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k1, vs1}, h, at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(Fl.Val.ctor{k1, vs1}, a), holds, good, ih))
    case Fl.Val.nat{+n1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{Fl.Val.nat{n1}}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.nat{n1}, a), g, Sv.test.is_ctor(Fl.Val.nat{n1}, a, Nt.Wd.none{}, term),
        bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, Fl.Val.nat{n1}, h, at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(Fl.Val.nat{n1}, a), holds, good, ih))
    case Fl.Val.u32{+u1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{Fl.Val.u32{u1}}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.u32{u1}, a), g, Sv.test.is_ctor(Fl.Val.u32{u1}, a, Nt.Wd.none{}, term),
        bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{u1}, h, at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(Fl.Val.u32{u1}, a), holds, good, ih))
    case Fl.Val.word{+n1, +w1}:
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{Fl.Val.word{n1, w1}}, d, e, fs), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.word{n1, w1}, a), g, Sv.test.is_ctor(Fl.Val.word{n1, w1}, a, Nt.Wd.none{}, term),
        bind.point(x, n, d, Fl.Norm.room(), room, env, k, m, ls, h, e, fs, at, Fl.Val.word{n1, w1}, h, at.live(x, Nat.add(Fl.Norm.room(), room), env, k, m, ls, h, e, fs, at), after.same(Fl.Norm.room(), h), Sv.Val.word(Fl.Val.word{n1, w1}, a), holds, good, ih))
    case Fl.Val.odd{+k1}:
      norm.other(n, Fl.Val.odd{k1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      norm.other(n, Fl.Val.fun{f1, vs1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      norm.other(n, Fl.Val.exp{f1, vs1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.nil{}:
      norm.other(n, Fl.Val.nil{}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      norm.other(n, Fl.Val.con{a1, b1}, x, fine, d, room, env, k, m, ls, h, e, fs, at, ea, a, term, good, g, holds, {==}, {==}, ih)

def norm.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.norm(Sl.Atom.exp(env, b), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      norm.all(v, n, x, fine, d, room, env, k, m, ls, h, e, fs, at, Sl.Atom.exp(env, b), a, term, good, g, holds, ih)

def sim.norm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Norm.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.norm{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.norm{b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), Fl.Norm.room(), i => Sl.Ins.norm(Sl.Atom.exp(env, b), i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Norm.room(), room), at, b, fits, s, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), Nt.Ins.run(n, Sl.Ins.norm(Sl.Atom.exp(env, b), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => norm.given(x, fine, n, b, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, ih)))

# A value that is stored as a pair
# --------------------------------

def Sort.is_value(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case _:
      False{}

def sort.not(-g: Data, -s: Nt.Sort, no: {Sort.is_value(s) == False{} : Bool}, e: {s == Nt.Sort.value{} : Nt.Sort}) -> g:
  K.ff(g, (%no : {_ == True{} : Bool}; %Equal.sym(Nt.Sort, s, Nt.Sort.value{}, e) : {Sort.is_value(_) == True{} : Bool}; {==}))

# the test of a pair says no of any other value
def first.not(c: Bool, w: Nt.Wd, value: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Sl.Test.first(c), w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match c w:
    case True{} Nt.Wd.ptr{Nt.Cell.ctor{+k1, +n1}, +d1, +a1, +uw1761}:
      {==}
    case True{} Nt.Wd.ptr{Nt.Cell.pair{+q1}, +d1, +a1, +uw1762}:
      K.ft({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.ptr{Nt.Cell.pair{q1}, d1, a1, False{}}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, True{}, False{}, no))
    case True{} Nt.Wd.ptr{Nt.Cell.con{}, +d1, +a1, +uw1763}:
      {==}
    case True{} Nt.Wd.ptr{Nt.Cell.fun{}, +d1, +a1, +uw1764}:
      {==}
    case True{} Nt.Wd.ptr{Nt.Cell.exp{}, +d1, +a1, +uw1765}:
      {==}
    case True{} Nt.Wd.ptr{Nt.Cell.frame{}, +d1, +a1, +uw1766}:
      {==}
    case True{} Nt.Wd.arr{+a1, +s1, +z1, +uw1767}:
      {==}
    case True{} Nt.Wd.flat{+ws1, +p1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.flat{ws1, p1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.flat{ws1, p1}), {==}, value)
    case True{} Nt.Wd.ctor{+k1}:
      {==}
    case True{} Nt.Wd.odd{+k1}:
      {==}
    case True{} Nt.Wd.lab{+k1}:
      {==}
    case True{} Nt.Wd.rfl{}:
      {==}
    case True{} Nt.Wd.opq{}:
      {==}
    case True{} Nt.Wd.nil{}:
      {==}
    case True{} Nt.Wd.nat{+n1}:
      {==}
    case True{} Nt.Wd.word{+n1, +w1}:
      {==}
    case True{} Nt.Wd.u32{+w1}:
      {==}
    case True{} Nt.Wd.fun{+f1}:
      {==}
    case True{} Nt.Wd.exp{+f1}:
      {==}
    case True{} Nt.Wd.none{}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.none{}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.none{}), {==}, value)
    case True{} Nt.Wd.hdr{+n1, +f1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.hdr{n1, f1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.hdr{n1, f1}), {==}, value)
    case True{} Nt.Wd.fwd{+a1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.fwd{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.fwd{a1}), {==}, value)
    case True{} Nt.Wd.adr{+a1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.adr{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.adr{a1}), {==}, value)
    case True{} Nt.Wd.num{+n1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.num{n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.num{n1}), {==}, value)
    case True{} Nt.Wd.slot{+a1, +n1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.slot{a1, n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.slot{a1, n1}), {==}, value)
    case True{} Nt.Wd.raw{+bs1}:
      sort.not({Nt.Test.run(Sl.Test.first(True{}), Nt.Wd.raw{bs1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.raw{bs1}), {==}, value)
    case False{} Nt.Wd.ptr{Nt.Cell.ctor{+k1, +n1}, +d1, +a1, +uw1768}:
      {==}
    case False{} Nt.Wd.ptr{Nt.Cell.pair{+q1}, +d1, +a1, +uw1769}:
      K.ft({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.ptr{Nt.Cell.pair{q1}, d1, a1, False{}}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, True{}, False{}, no))
    case False{} Nt.Wd.ptr{Nt.Cell.con{}, +d1, +a1, +uw1770}:
      {==}
    case False{} Nt.Wd.ptr{Nt.Cell.fun{}, +d1, +a1, +uw1771}:
      {==}
    case False{} Nt.Wd.ptr{Nt.Cell.exp{}, +d1, +a1, +uw1772}:
      {==}
    case False{} Nt.Wd.ptr{Nt.Cell.frame{}, +d1, +a1, +uw1773}:
      {==}
    case False{} Nt.Wd.arr{+a1, +s1, +z1, +uw1774}:
      {==}
    case False{} Nt.Wd.flat{+ws1, +p1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.flat{ws1, p1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.flat{ws1, p1}), {==}, value)
    case False{} Nt.Wd.ctor{+k1}:
      {==}
    case False{} Nt.Wd.odd{+k1}:
      {==}
    case False{} Nt.Wd.lab{+k1}:
      {==}
    case False{} Nt.Wd.rfl{}:
      {==}
    case False{} Nt.Wd.opq{}:
      {==}
    case False{} Nt.Wd.nil{}:
      {==}
    case False{} Nt.Wd.nat{+n1}:
      {==}
    case False{} Nt.Wd.word{+n1, +w1}:
      {==}
    case False{} Nt.Wd.u32{+w1}:
      {==}
    case False{} Nt.Wd.fun{+f1}:
      {==}
    case False{} Nt.Wd.exp{+f1}:
      {==}
    case False{} Nt.Wd.none{}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.none{}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.none{}), {==}, value)
    case False{} Nt.Wd.hdr{+n1, +f1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.hdr{n1, f1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.hdr{n1, f1}), {==}, value)
    case False{} Nt.Wd.fwd{+a1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.fwd{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.fwd{a1}), {==}, value)
    case False{} Nt.Wd.adr{+a1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.adr{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.adr{a1}), {==}, value)
    case False{} Nt.Wd.num{+n1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.num{n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.num{n1}), {==}, value)
    case False{} Nt.Wd.slot{+a1, +n1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.slot{a1, n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.slot{a1, n1}), {==}, value)
    case False{} Nt.Wd.raw{+bs1}:
      sort.not({Nt.Test.run(Sl.Test.first(False{}), Nt.Wd.raw{bs1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.raw{bs1}), {==}, value)

def pair.no(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), no: {Ss.Is.pair(v) == False{} : Bool}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x))):
  +w = Sv.Val.word(v, a)
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, False{}, Sl.Test.first(c), Nt.Exp.loc{m}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck(), Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x), w, get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h),
      first.not(c, w, Sv.word.sort(v, a, term), (%no : {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.pair(v, a, Nt.Wd.none{}, term)))),
    St.ends.halt(x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x)))

# the components of a good pair are good
def two.of(+q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.tup{q1, u, v}, Re.Place.value{}))) -> Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})):
  Sg.two.good(Fl.Val.tup{q1, u, v}, good)

def pair.on(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.lab{k1}, a, term, {==})
    case Fl.Val.rfl{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.rfl{}, a, term, {==})
    case Fl.Val.opq{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.opq{}, a, term, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      split.run(x, n, c, d, env, k, m, ls, h, e, fs, q1, a1, b1, h, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), h), holds, pair.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, q1, a1, b1, h, at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), holds, two.of(q1, a1, b1, good), ih))
    case Fl.Val.ctor{+k1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k1, vs1}, a, term, {==})
    case Fl.Val.nat{+n1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.nat{n1}, a, term, {==})
    case Fl.Val.u32{+u1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{u1}, a, term, {==})
    case Fl.Val.word{+n1, +w1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.word{n1, w1}, a, term, {==})
    case Fl.Val.odd{+k1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.odd{k1}, a, term, {==})
    case Fl.Val.fun{+f1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.fun{f1, vs1}, a, term, {==})
    case Fl.Val.exp{+f1, +vs1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.exp{f1, vs1}, a, term, {==})
    case Fl.Val.nil{}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.nil{}, a, term, {==})
    case Fl.Val.con{+a1, +b1}:
      pair.no(x, n, c, d, room, env, k, m, ls, h, e, fs, at, Fl.Val.con{a1, b1}, a, term, {==})

def pair.given(+x: Ss.Fix, +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.let{Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.let{Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x), Sv.Val.word(v, a), g),
        pair.on(v, x, n, c, d, room, env, k, m, ls, h, e, fs, at, a, term, good, holds, ih))

def sim.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.pair{c, b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.pair{c, b, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m), 0n, i => Nt.Ins.let{Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), i, Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), Nt.Ins.run(n, Nt.Ins.let{Sl.Atom.exp(env, b), Nt.Ins.if{Sl.Test.first(c), Nt.Exp.loc{m}, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, m, 0n), env), k, 1n+m)), Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.pair(v), d, e, fs), {==}, {==}),
          +v => +a => ev => term => given => pair.given(x, n, c, b, d, room, env, k, m, ls, h, e, fs, at, v, a, term, given, ih)))
