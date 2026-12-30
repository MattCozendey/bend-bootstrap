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
import ./sim_atoms.bend as Sa
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./rt_help.bend as Rh
import ../../Flow/proofs/view.bend as Fv

# Heaps
# -----

def after.more(+a: Nat, +c: Nat, h: Ss.Here, i: Ss.Here, after: Ss.Here.after(a, h, i)) -> Ss.Here.after(Nat.add(a, c), h, i):
  match h i after:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+m2, +r2, +g2, +new2, +old2} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Nat.add(a, Gc.Regs.hp(r)), Nat.add(Nat.add(a, c), Gc.Regs.hp(r)), l, Sa.sum.le(a, c, Gc.Regs.hp(r)))))))

# the same heap
def after.same(+a: Nat, +h: Ss.Here) -> Ss.Here.after(a, h, h):
  after.more(0n, a, h, h, Sh.after.refl(h))

# Values in new locals
# --------------------

# the word i of the pair in the newest local
def load.pair(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(Se.Exp.holds(Nt.Exp.load{Sp.Pt.loc(p), 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), Se.Exp.holds(Nt.Exp.load{Sp.Pt.loc(p), 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v))
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Se.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

# The head and the tail of a list
# -------------------------------

def Open.code(+pt: Sp.Pt, +d: Fl.Code) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))

def open.last(+x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +hu: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +hv: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), y),
  live: Ss.Here.live(x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Nt.Ins.run(1n+p, Open.code(pt, d), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), y), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  +lv = {live : Ss.Here.live(x, Sp.Pt.h(pt))}
  +p1 = Sp.Pt.local(pt, w, Sp.Pt.h(pt))
  +a1 = Sp.at.local(x, 0n, room, pt, at, w, Sp.Pt.h(pt), lv, Sh.after.refl(Sp.Pt.h(pt)))
  +p2 = Sp.Pt.local(p1, y, Sp.Pt.h(pt))
  +a2 = Sp.at.local(x, 0n, room, p1, a1, y, Sp.Pt.h(pt), lv, Sh.after.refl(Sp.Pt.h(pt)))
  +a3 = Sp.at.value(x, room, p2, a2, Sp.Pt.loc(pt), u, Se.exp.next(Sp.Pt.loc(pt), Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.h(pt), 0n, Sh.after.refl(Sp.Pt.h(pt)), y, Sp.at.last(x, room, pt, at, w, Sp.Pt.h(pt), Re.Tree.of(u), hu)), gu)
  ih(Sp.Pt.value(Sp.Pt.value(p2, Sp.Pt.loc(pt), u), Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v),
    Sp.at.value(x, room, Sp.Pt.value(p2, Sp.Pt.loc(pt), u), a3, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v, Sp.at.last(x, room, p1, a1, y, Sp.Pt.h(pt), Re.Tree.of(v), hv), gv))

def open.tail(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd,
  +g: {Nt.State.exp(Sp.Pt.state(pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.con{u, v}), Sv.Val.word(Fl.Val.con{u, v}, a)),
  +hu: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +live: Ss.Here.live(x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, Sp.Pt.state(pt)} : Nt.Res}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), y))), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  match r:
    case Tuple{+y, Tuple{+e2, +hv}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Ss.Fix.fs(x), [Sv.Val.word(Fl.Val.con{u, v}, a)], y, Sp.Pt.h(pt),
        Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sv.Val.word(Fl.Val.con{u, v}, a), g), e2,
        open.last(x, p, d, room, pt, at, u, v, w, y, hu, hv, live, gu, gv, ih))

# the word of the atom, with one more local
def again(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: Ss.Here.live(x, Sp.Pt.h(pt))) -> Hp.Ex(Sv.Ad, a => St.Given(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, a)):
  St.given.word(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, Sn.atom.word(b, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), x, fine, room, Sp.at.local(x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, Sh.after.refl(Sp.Pt.h(pt))), fits, v, ev))

def open.call(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +c: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd,
  +g: {Nt.State.exp(Sp.Pt.state(pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, c)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.con{u, v}), Sv.Val.word(Fl.Val.con{u, v}, c)),
  +hu: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +live: Ss.Here.live(x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  open.tail(x, fine, p, b, d, room, pt, at, u, v, c, term, w, g, holds, hu, live, gu, gv,
    Sh.ex.of(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, c)], Sp.Pt.h(pt)) == Nt.Res.ret{y, Sp.Pt.state(pt)} : Nt.Res}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), y)),
      Ss.tail(x, fine, Sp.Pt.h(pt), live, u, v, term, Sv.Val.word(Fl.Val.con{u, v}, c), holds, p)), ih)

def open.next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)),
  +w: Nt.Wd, +hu: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), w), +live: Ss.Here.live(x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  i: Hp.Ex(Sv.Ad, a => St.Given(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, Fl.Val.con{u, v}, a)), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Nt.Ins.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  match i:
    case Tuple{+c, Tuple{_, Tuple{g, holds}}}:
      open.call(x, fine, p, b, d, room, pt, at, u, v, c, term, w, g, holds, hu, live, gu, gv, ih)

def open.head(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)), +g: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>}, +live: Ss.Here.live(x, Sp.Pt.h(pt)),
  gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{u, v}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, Sp.Pt.state(pt)} : Nt.Res}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), y))), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}})):
  match r:
    case Tuple{+y, Tuple{+e2, +hu}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x),
        [Sv.Val.word(Fl.Val.con{u, v}, a)], y, Sp.Pt.h(pt), Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(Fl.Val.con{u, v}, a), g), e2,
        open.next(x, fine, p, b, d, room, pt, at, u, v, term, y, hu, live, gu, gv, again(x, fine, room, pt, at, b, fits, Fl.Val.con{u, v}, ev, y, live), ih))

def open.use(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}})):
  Fv.val.at.f(12n, Fl.Step, v, u => Fl.Step.open(u, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), _ => Fl.Step.wrong{},
    u => st => {Sp.Pt.val(pt, b) == Some{u} : Maybe<&2, Fl.Val>} -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+ge: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(u, a)} : Maybe<&2, Nt.Wd>} -> @+hl: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, a)) -> (Sn.Continue(x, 1n+p, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, st, Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}})),
    _ => _ => _ => _ => _ => _ => Inl{(0n, {==})}, {==},
    a1 => b1 => ev0 => g0 => ge => hl => ih0 =>
      open.head(x, fine, p, b, fits, d, room, pt, at, a1, b1, a, ev0, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)), ge,
        Sa.at.live(x, room, pt, at), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)),
        K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0),
        Sh.ex.of(Nt.Wd, y => Gc.And({Ss.Helper.run(x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{a1, b1}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, Sp.Pt.state(pt)} : Nt.Res}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(a1), y)),
          Ss.head(x, fine, Sp.Pt.h(pt), Sa.at.live(x, room, pt, at), a1, b1, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)),
            Sv.Val.word(Fl.Val.con{a1, b1}, a), hl, p)), ih0))(ev, good, g, holds, ih)

def open.given(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, given: St.Given(pt, b, v, a), ih: Sn.Continue(x, 1n+p, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Open.code(pt, d)}})):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      open.use(v, x, fine, p, b, fits, d, room, pt, at, a, ev, good, g, holds, ih)

def sim.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Continue(x, n, d, room)) ->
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
          +v => +a => ev => given => open.given(v, x, fine, p, b, fits, d, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, a, ev, given, ih)))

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
  Fv.val.at.f(3n, Bool, v, u => Ss.Is.pair(u), _ => False{},
    u => b => {f(None{}) == Fl.Step.stuck{} : Fl.Step} -> @+t0: Ss.T(Fl.Val.is_term(u)) -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+ge: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(u, a)} : Maybe<&2, Nt.Wd>} -> @+hl: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, a)) -> Cont(x, n, c, f, ls, h) -> @+e0: {Ss.Is.pair(u) == b : Bool} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(u)), Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))),
    u => st0 => t0 => g0 => ge => hl => ct => e0 => pair.other(n, u, x, fine, c, f, st0, ls, h, live, room, ea, a, t0, g0, ge, hl, e0, ct), {==},
    q1 => a1 => b1 => _ => _ => g0 => ge => hl => ct => _ =>
      Sc.fix.has(x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, a1, b1}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), [ea], c, ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), ge, {==},
        ct(q1, a1, b1, h, live, after.same(Fl.Split.room(), h), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), hl, Sg.two.good(Fl.Val.tup{q1, a1, b1}, g0))))(stuck, term, good, g, holds, cont, {==})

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
def pair.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a0: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a0, room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a0, Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}):
  +p1 = Sp.Pt.local(pt, w, i)
  +a1 = Sp.at.local(x, a0, room, pt, at, w, i, live, after)
  +l0 = {Nt.Exp.load{Sp.Pt.loc(pt), 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Sp.Pt.loc(pt), 1n} : Nt.Exp}
  +hs = load.pair(x, Nat.add(a0, room), pt, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +hv = Sh.snd(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +a2 = Sp.at.value(x, room, p1, a1, l0, u, hu, K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(Sp.Pt.value(p1, l0, u), l1, v), Sp.at.value(x, room, Sp.Pt.value(p1, l0, u), a2, l1, v, hv, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def Split.code(+pt: Sp.Pt, +d: Fl.Code) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)))

def split.pick(b: Bool, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}), Nt.Ins.run(n, Sr.Pick(b, Split.code(pt, d), Sl.Ins.stuck()), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  match b:
    case True{}:
      ih
    case False{}:
      St.ends.halt(x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Ss.Fix.fs(x))

def Split.ins(+pt: Sp.Pt, +c: Bool, +d: Fl.Code) -> Nt.Ins:
  Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(pt), Sl.Exp.any(), Split.code(pt, d), Sl.Ins.stuck()}

def split.run(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +pt: Sp.Pt, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Some{Fl.Two{q1, u, v}}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +b = Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}), Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Split.code(pt, d), Sl.Ins.stuck()), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x)),
    St.run.one(n, b, Sl.Test.first(c), Sp.Pt.loc(pt), Split.code(pt, d), Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Ss.Fix.fs(x), w, g,
      first.word(c, q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, Sh.pointer(i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds))),
    split.pick(b, x, n, d, pt, u, v, i, w, ih))

def split.cont(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Split.room(), room)), ih: Sn.Continue(x, n, d, room)) -> Cont(x, n, Split.ins(pt, c, d), t => Fl.Step.split(c, t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    split.run(x, n, c, d, pt, q1, u, v, i, w, get.new(x, Nat.add(Fl.Split.room(), room), pt, at, w, i), holds, pair.point(x, n, d, Fl.Split.room(), room, pt, at, q1, u, v, i, live, after, w, holds, good, ih))

def split.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Sl.Ins.pair(Sp.Pt.exp(pt, b), Split.ins(pt, c, d)))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(v, n, x, fine, Split.ins(pt, c, d), t => Fl.Step.split(c, t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), {==}, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Split.room(), room), pt, at), Sa.at.room(x, Fl.Split.room(), room, pt, at, {==}), Sp.Pt.exp(pt, b), a, term, good, g, holds,
        split.cont(x, n, c, d, room, pt, at, ih))

def sim.split(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.split{c, b, d}, p):
  +s = {Fl.State{Fl.Code.split{c, b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Fl.Split.room(), i => Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), i, Sl.Ins.stuck()}), Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn.Pt.run(x, p, n, Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))), Sl.Ins.stuck()})),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => split.given(x, fine, n, c, b, d, room, p, at, v, a, term, given, ih)))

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

def unpair.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Split.room(), room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Split.room(), Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)}):
  +j = {Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Nt.Wd}
  +p1 = Sp.Pt.local(pt, w, i)
  +a1 = Sp.at.local(x, Fl.Split.room(), room, pt, at, w, i, live, after)
  +p2 = Sp.Pt.local(p1, j, i)
  +a2 = Sp.at.local(x, 0n, room, p1, a1, j, i, live, Sh.after.refl(i))
  +l0 = {Nt.Exp.load{Sp.Pt.loc(pt), 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Sp.Pt.loc(pt), 1n} : Nt.Exp}
  +hs = load.pair(x, Nat.add(Fl.Split.room(), room), pt, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +hv = Sh.snd(Se.Exp.holds(l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), Se.Exp.holds(l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +q0 = {Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Fl.Val}
  +p3 = Sp.Pt.value(p2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, q0)
  +a3 = Sp.at.value(x, room, p2, a2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, q0, Sp.at.last(x, room, p1, a1, j, i, Re.Tree.of(q0), Sp.leaf.here(i, j, {==})), {==})
  +p4 = Sp.Pt.value(p3, l0, u)
  +a4 = Sp.at.value(x, room, p3, a3, l0, u, Se.exp.next(l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, i, 0n, Sh.after.refl(i), j, hu), K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(p4, l1, v), Sp.at.value(x, room, p4, a4, l1, v, Se.exp.next(l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, i, 0n, Sh.after.refl(i), j, hv), K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def unpair.run(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn.Sim(x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Some{Fl.Two{q1, u, v}}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt))), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), Ss.Here.state(i), Ss.Fix.fs(x)),
    Sr.run.let(n, Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}, flag.of(q1, i, Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), w, g,
      dead.word(q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, Sh.pointer(i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds)))), ih)

def unpair.cont(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Split.room(), room)), ih: Sn.Continue(x, n, d, room)) -> Cont(x, n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, t => Fl.Step.unpair(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    unpair.run(x, n, d, pt, q1, u, v, i, w, get.new(x, Nat.add(Fl.Split.room(), room), pt, at, w, i), holds, unpair.point(x, n, d, room, pt, at, q1, u, v, i, live, after, w, holds, good, ih))

def unpair.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Sl.Ins.pair(Sp.Pt.exp(pt, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(v, n, x, fine, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, t => Fl.Step.unpair(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), {==}, Sp.Pt.ls(pt), Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Split.room(), room), pt, at), Sa.at.room(x, Fl.Split.room(), room, pt, at, {==}), Sp.Pt.exp(pt, b), a, term, good, g, holds,
        unpair.cont(x, n, d, room, pt, at, ih))

def sim.unpair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.unpair{b, d}, p):
  +s = {Fl.State{Fl.Code.unpair{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(p)}, Sl.Exp.loads(2n, Sp.Pt.n(p), 0n)}, Sp.Pt.env(p)), Sp.Pt.k(p), 2n+Sp.Pt.n(p)), Fl.Split.room(), i => Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(p)), i}), Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, v => Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn.Pt.run(x, p, n, Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(p)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(p)}, Sl.Exp.loads(2n, Sp.Pt.n(p), 0n)}, Sp.Pt.env(p)), Sp.Pt.k(p), 2n+Sp.Pt.n(p)))})),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => unpair.given(x, fine, n, b, d, room, p, at, v, a, term, given, ih)))

# A constructor
# -------------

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

def norm.some.tup(q: Bk.Quan, a0: Fl.Val, +b: Fl.Val, +a: Sv.Ad, +y: Nt.Wd) -> Some.word(Fl.Val.norm(Fl.Val.tup{q, a0, b}), a, y):
  match q:
    case Bk.Quan.Q0{}: Fv.val.at.f(0n, Data, a0, u => Some.word(Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, u, b}), a, y), _ => Unit, _ => r => r, _ => Unit{}, {==}, _ => Unit{})
    case Bk.Quan.Q1{}: Fv.val.at.f(0n, Data, a0, u => Some.word(Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, u, b}), a, y), _ => Unit, _ => r => r, _ => Unit{}, {==}, k2 => norm.of.some(Fl.Val.fields(15n, b), k2, a, y))
    case Bk.Quan.Q2{}: Fv.val.at.f(0n, Data, a0, u => Some.word(Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, u, b}), a, y), _ => Unit, _ => r => r, _ => Unit{}, {==}, k2 => norm.of.some(Fl.Val.fields(15n, b), k2, a, y))

def norm.some(v: Fl.Val, +a: Sv.Ad, +y: Nt.Wd) -> Some.word(Fl.Val.norm(v), a, y):
  match v:
    case Fl.Val.tup{+q1, +a0, +b}: norm.some.tup(q1, a0, b, a, y)
    case Fl.Val.ctor{+k1, +vs1}: ctor.some(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), a, y)
    case Fl.Val.nat{+n1}: {==}
    case Fl.Val.u32{U32{_}}: {==}
    case Fl.Val.word{+n1, +w1}: {==}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.con{_, _}: Unit{}

# the word that Rt.norm gives is not none
def gives.some(+i: Ss.Here, +u: Fl.Val, +w: Nt.Wd, s: @+a: Sv.Ad -> @+y: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}, r: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(u), a) : Nt.Wd})) ->
  {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  match r:
    case Tuple{+a, e}:
      %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(u), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
      s(a, Sv.Val.word(u, a))

def norm.use(+x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>},
  no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +u: Fl.Val, good: Ss.T(Re.Val.is_good(u, Re.Place.value{})),
  s: @+a: Sv.Ad -> @+y: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}, +w1: Nt.Wd, +i: Ss.Here,
  e1: {Ss.Helper.run(x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt)) == Nt.Res.ret{w1, Ss.Here.state(i)} : Nt.Res}, live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Norm.room(), Sp.Pt.h(pt), i), +holds: Ss.Here.holds(i, Re.Tree.of(u), w1), ih: Sn.Continue(x, 1n+p, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(Some{u}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  Sc.fix.ret(x, Sn.Code.steps(x), 1n, p, Fl.Step.bind(Some{u}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), w, w1, i, g, no, e1,
    gives.some(i, u, w1, s, Sv.tree.word(Re.Tree.of(u), i, w1, Sp.tree.value(u), holds)), Sa.bind.point(x, 1n+p, d, Fl.Norm.room(), room, pt, at, u, i, live, after, w1, holds, good, ih))

def norm.res(t: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>},
  +no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, good: Ss.T(Sg.Maybe.good(t)), s: @+a: Sv.Ad -> @+y: Nt.Wd -> Some.word(t, a, y),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt))), Ss.Gives.maybe(x, Fl.Norm.room(), Sp.Pt.h(pt), t, Ss.Helper.run(x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt)))), ih: Sn.Continue(x, 1n+p, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match t r:
    case +t0 Inl{r0}:
      Sc.fix.more(x, 1n, p, Fl.Step.bind(t0, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), w, g, no, r0)
    case None{} Inr{r0}:
      Sc.fix.none(x, Sn.Code.steps(x), 1n, p, Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), w, g, no, r0)
    case Some{+u} Inr{Tuple{+w1, Tuple{+i, Tuple{e1, Tuple{live, Tuple{after, holds}}}}}}:
      norm.use(x, p, d, room, pt, at, ea, w, g, no, u, good, s, w1, i, e1, live, after, holds, ih)

def no.ctor(+v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), other: {Sv.Is.ctor(v) == False{} : Bool}) -> {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  %other : {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
  Sv.test.is_ctor(v, a, Nt.Wd.none{}, term)

# a value that is no constructor, but may be a pair that is one
def norm.other(n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), +o1: {Sv.Is.ctor(v) == False{} : Bool}, o2: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool},
  ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match n:
    case 0n:
      Sc.fix.zero(x, 1n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), Sv.Val.word(v, a), g, no.ctor(v, a, term, o1))
    case 1n+(+p):
      norm.res(Fl.Val.norm(v), x, p, d, room, pt, at, ea, Sv.Val.word(v, a), g, no.ctor(v, a, term, o1), Sg.norm.good(v, good), +c => +y => norm.some(v, c, y),
        Ss.norm(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Norm.room(), room), pt, at), Sa.at.room(x, Fl.Norm.room(), room, pt, at, {==}), v, term, good, o2, Sv.Val.word(v, a), holds, p), ih)

def norm.hit(+v: Fl.Val, +n: Nat, +x: Ss.Fix, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), +t1: {Sv.Is.ctor(v) == True{} : Bool}, ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  Sc.fix.has(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), Sv.Val.word(v, a), g, (%t1 : {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.is_ctor(v, a, Nt.Wd.none{}, term)),
    Sa.bind.point(x, n, d, Fl.Norm.room(), room, pt, at, v, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Norm.room(), room), pt, at), after.same(Fl.Norm.room(), Sp.Pt.h(pt)), Sv.Val.word(v, a), holds, good, ih))

def norm.all(v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Sp.Pt.state(pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match v:
    case Fl.Val.ctor{+k1, +vs1}: norm.hit(Fl.Val.ctor{k1, vs1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}: norm.hit(Fl.Val.nat{n1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.u32{+u1}: norm.hit(Fl.Val.u32{u1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}: norm.hit(Fl.Val.word{n1, w1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.lab{+k1}: norm.other(n, Fl.Val.lab{k1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.rfl{}: norm.other(n, Fl.Val.rfl{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.opq{}: norm.other(n, Fl.Val.opq{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}: norm.other(n, Fl.Val.tup{q1, a1, b1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.odd{+k1}: norm.other(n, Fl.Val.odd{k1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}: norm.other(n, Fl.Val.fun{f1, vs1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}: norm.other(n, Fl.Val.exp{f1, vs1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.nil{}: norm.other(n, Fl.Val.nil{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.con{+a1, +b1}: norm.other(n, Fl.Val.con{a1, b1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)

def norm.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Norm.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Sl.Ins.norm(Sp.Pt.exp(pt, b), Sn.Pt.bind(pt, d)))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      norm.all(v, n, x, fine, d, room, pt, at, Sp.Pt.exp(pt, b), a, term, good, g, holds, ih)

def sim.norm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Fl.Norm.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.norm{b, d}, p):
  +s = {Fl.State{Fl.Code.norm{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Fl.Norm.room(), i => Sl.Ins.norm(Sp.Pt.exp(p, b), i), Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Norm.room(), room), at, b, fits, s, v => Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn.Pt.run(x, p, n, Sl.Ins.norm(Sp.Pt.exp(p, b), Sn.Pt.bind(p, d))),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => norm.given(x, fine, n, b, d, room, p, at, v, a, term, given, ih)))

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

def first.ok(c: Bool, +w: Nt.Wd, t: {Nt.Test.run(Sl.Test.first(True{}), w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, f: {Nt.Test.run(Sl.Test.first(False{}), w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Sl.Test.first(c), w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match c:
    case True{}: t
    case False{}: f

# the test of a pair says no of any other value
def first.not(c: Bool, w: Nt.Wd, value: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Sl.Test.first(c), w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k1, +n1}, +d1, +a1, +u1}: first.ok(c, Nt.Wd.ptr{Nt.Cell.ctor{k1, n1}, d1, a1, u1}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.pair{+q1}, +d1, +a1, +u1}: K.ft({Nt.Test.run(Sl.Test.first(c), Nt.Wd.ptr{Nt.Cell.pair{q1}, d1, a1, u1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, True{}, False{}, no))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d1, +a1, +u1}: first.ok(c, Nt.Wd.ptr{Nt.Cell.con{}, d1, a1, u1}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d1, +a1, +u1}: first.ok(c, Nt.Wd.ptr{Nt.Cell.fun{}, d1, a1, u1}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d1, +a1, +u1}: first.ok(c, Nt.Wd.ptr{Nt.Cell.exp{}, d1, a1, u1}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d1, +a1, +u1}: first.ok(c, Nt.Wd.ptr{Nt.Cell.frame{}, d1, a1, u1}, {==}, {==})
    case Nt.Wd.arr{+a1, +s1, +z1, +u1}: first.ok(c, Nt.Wd.arr{a1, s1, z1, u1}, {==}, {==})
    case Nt.Wd.ctor{+k1}: first.ok(c, Nt.Wd.ctor{k1}, {==}, {==})
    case Nt.Wd.odd{+k1}: first.ok(c, Nt.Wd.odd{k1}, {==}, {==})
    case Nt.Wd.lab{+k1}: first.ok(c, Nt.Wd.lab{k1}, {==}, {==})
    case Nt.Wd.rfl{}: first.ok(c, Nt.Wd.rfl{}, {==}, {==})
    case Nt.Wd.opq{}: first.ok(c, Nt.Wd.opq{}, {==}, {==})
    case Nt.Wd.nil{}: first.ok(c, Nt.Wd.nil{}, {==}, {==})
    case Nt.Wd.nat{+n1}: first.ok(c, Nt.Wd.nat{n1}, {==}, {==})
    case Nt.Wd.word{+n1, +w1}: first.ok(c, Nt.Wd.word{n1, w1}, {==}, {==})
    case Nt.Wd.u32{+w1}: first.ok(c, Nt.Wd.u32{w1}, {==}, {==})
    case Nt.Wd.fun{+f1}: first.ok(c, Nt.Wd.fun{f1}, {==}, {==})
    case Nt.Wd.exp{+f1}: first.ok(c, Nt.Wd.exp{f1}, {==}, {==})
    case Nt.Wd.flat{+ws1, +p1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.flat{ws1, p1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.flat{ws1, p1}), {==}, value)
    case Nt.Wd.none{}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.none{}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.none{}), {==}, value)
    case Nt.Wd.hdr{+n1, +f1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.hdr{n1, f1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.hdr{n1, f1}), {==}, value)
    case Nt.Wd.fwd{+a1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.fwd{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.fwd{a1}), {==}, value)
    case Nt.Wd.adr{+a1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.adr{a1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.adr{a1}), {==}, value)
    case Nt.Wd.num{+n1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.num{n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.num{n1}), {==}, value)
    case Nt.Wd.slot{+a1, +n1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.slot{a1, n1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.slot{a1, n1}), {==}, value)
    case Nt.Wd.raw{+bs1}: sort.not({Nt.Test.run(Sl.Test.first(c), Nt.Wd.raw{bs1}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.raw{bs1}), {==}, value)

def pair.no(+x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), no: {Ss.Is.pair(v) == False{} : Bool}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  +w = Sv.Val.word(v, a)
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.state(pt), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.state(pt), Ss.Fix.fs(x)),
    St.run.one(n, False{}, Sl.Test.first(c), Sp.Pt.loc(pt), Split.code(pt, d), Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Ss.Fix.fs(x), w, get.new(x, room, pt, at, w, Sp.Pt.h(pt)),
      first.not(c, w, Sv.word.sort(v, a, term), (%no : {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.pair(v, a, Nt.Wd.none{}, term)))),
    St.ends.halt(x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Ss.Fix.fs(x)))

# the components of a good pair are good
def two.of(+q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, good: Ss.T(Re.Val.is_good(Fl.Val.tup{q1, u, v}, Re.Place.value{}))) -> Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})):
  Sg.two.good(Fl.Val.tup{q1, u, v}, good)

def pair.on(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  Fv.val.at.f(3n, Gc.And(Maybe<&2, Fl.Two>, Bool), v, u => (Fl.Val.pair(u), Ss.Is.pair(u)), _ => (None{}, False{}),
    u => p => @+t0: Ss.T(Fl.Val.is_term(u)) -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+hl: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, a)) -> (Sn.Continue(x, n, d, room)) -> @+e0: {Ss.Is.pair(u) == Sh.snd(Maybe<&2, Fl.Two>, Bool, p) : Bool} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Sh.fst(Maybe<&2, Fl.Two>, Bool, p), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(u, a)), Sp.Pt.state(pt), Ss.Fix.fs(x))),
    u => t0 => _ => _ => _ => e0 => pair.no(x, n, c, d, room, pt, at, u, a, t0, e0), {==},
    q1 => a1 => b1 => _ => g0 => hl => ih0 => _ =>
      split.run(x, n, c, d, pt, q1, a1, b1, Sp.Pt.h(pt), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), get.new(x, room, pt, at, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), Sp.Pt.h(pt)), hl, pair.point(x, n, d, 0n, room, pt, at, q1, a1, b1, Sp.Pt.h(pt), Sa.at.live(x, room, pt, at), Sh.after.refl(Sp.Pt.h(pt)), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), hl, two.of(q1, a1, b1, g0), ih0)))(term, good, holds, ih, {==})

def pair.given(+x: Ss.Fix, +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Nt.Ins.let{Sp.Pt.exp(pt, b), Split.ins(pt, c, d)})):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn.Pt.run(x, pt, n, Nt.Ins.let{Sp.Pt.exp(pt, b), Split.ins(pt, c, d)}), Nt.Ins.run(n, Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.state(pt), Ss.Fix.fs(x)), Sr.run.let(n, Sp.Pt.exp(pt, b), Split.ins(pt, c, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Sv.Val.word(v, a), g),
        pair.on(v, x, n, c, d, room, pt, at, a, term, good, holds, ih))

def sim.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.pair{c, b, d}, p):
  +s = {Fl.State{Fl.Code.pair{c, b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), 0n, i => Nt.Ins.let{Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), i, Sl.Ins.stuck()}}, Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn.Pt.run(x, p, n, Nt.Ins.let{Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))), Sl.Ins.stuck()}}),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => pair.given(x, n, c, b, d, room, p, at, v, a, term, given, ih)))
