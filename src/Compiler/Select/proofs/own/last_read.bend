# Rt.strict and Rt.byte in a lane whose memory may grow
# ====================================================
#
# open.run and open.field of own_ctor_open.bend and goes of own_done_byte.bend, for the heap of last.bend.

import Base
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ./sim_spec.bend as SsQ
import ../sim_val.bend as Sv
import ../../impl.bend as Sl
import ../sim_arm.bend as Sm
import ./sim_arm.bend as SmQ
import ../done_spec.bend as Ds
import ../../../Runtime/impl.bend as Rt
import ./rt_fields.bend as RfQ
import ../done_read.bend as Dr
import ./own_ctor_open.bend as CoN
import ../done_byte.bend as Dy
import ./own_done_byte.bend as DyN
import ./last.bend as Ls
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow

# The registers at the start do not matter
# ----------------------------------------
#
# None of these says anything of them, but Bend sees it only when the value is known

def list.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, h: Ow.Holds.list(Ls.at(l, r1, p1), zs, m, new, old, a)) -> Ow.Holds.list(Ls.at(l, r2, p2), zs, m, new, old, a):
  match zs h:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Tuple{p, q}:
      (p, list.move(l, r1, p1, r2, p2, rest, m, new, old, 1n+a, q))
    case Gc.Tree.leaf{_} e:
      match e:
    case Gc.Tree.cell{_, _, _} e:
      match e:

def made.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, u: Fl.Val, c: Ss.Here, +j: Nat, h: CoN.Made(Ls.deep.at(l, r1, p1), u, c, j)) -> CoN.Made(Ls.deep.at(l, r2, p2), u, c, j):
  match u c h:
    case Fl.Val.ctor{_, +vs} Ss.Here{+m, _, +g, +new, +old} Tuple{p, Tuple{q, s}}:
      (p, (list.move(l, r1, p1, r2, p2, Re.Val.tree(vs, True{}), m, new, old, j, q), s))
    case Fl.Val.odd{_} Ss.Here{_, _, _, _, _} _:
      Unit{}
    case Fl.Val.lab{_} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.rfl{} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.opq{} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.tup{_, _, _} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.nat{_} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.u32{_} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.word{_, _} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.fun{_, _} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.exp{_, _} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.nil{} Ss.Here{_, _, _, _, _} e:
      match e:
    case Fl.Val.con{_, _} Ss.Here{_, _, _, _, _} e:
      match e:

def holds.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, c: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, h: SsQ.Here.holds(Ls.at(l, r1, p1), c, z, w)) -> SsQ.Here.holds(Ls.at(l, r2, p2), c, z, w):
  match c:
    case Ss.Here{_, _, _, _, _}:
      h

def opened.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, h: CoN.Opened(Ls.deep.at(l, r1, p1), c, u, w)) -> CoN.Opened(Ls.deep.at(l, r2, p2), c, u, w):
  match h:
    case Inl{Tuple{+j, Tuple{e, Tuple{a, Tuple{b, s}}}}}:
      Inl{(j, (e, (a, (b, holds.move(l, r1, p1, r2, p2, c, Re.Tree.of(u), Sv.Val.word(u, j), s)))))}
    case Inr{Tuple{+j, Tuple{e, m}}}:
      Inr{(j, (e, made.move(l, r1, p1, r2, p2, u, c, j, m)))}

def then.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +r0: Nt.Res, h: DyN.Then(Ls.deep.at(l, r1, p1), b, x, n, d, ls, Ss.Here{m, r, g, new, old}, r0)) ->
  DyN.Then(Ls.deep.at(l, r2, p2), b, x, n, d, ls, Ss.Here{m, r, g, new, old}, r0):
  match b:
    case Some{_}:
      h
    case None{}:
      h

def goes.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +x: Ss.Fix, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r0: Nt.Res, h: CoN.Goes(Ls.deep.at(l, r1, p1), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, u, r0)) ->
  CoN.Goes(Ls.deep.at(l, r2, p2), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, u, r0):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+m2, Tuple{+w, Tuple{e, Tuple{b, o}}}}}:
      Inr{(m2, (w, (e, (b, opened.move(l, r1, p1, r2, p2, Ss.Here{m2, r, g, new, old}, u, w, o)))))}

def byte.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +x: Ss.Fix, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r0: Nt.Res, h: DyN.Goes(Ls.deep.at(l, r1, p1), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, v, r0)) ->
  DyN.Goes(Ls.deep.at(l, r2, p2), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, v, r0):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+m2, Tuple{b, t}}}:
      Inr{(m2, (b, then.move(l, r1, p1, r2, p2, Ds.Val.byte(v), x, n, d, ls, m2, r, g, new, old, r0, t)))}

def field.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, h: SmQ.Field(Ls.at(l, r1, p1), Ss.Here{m, r, g, new, old}, ls, e, k, i, f)) ->
  SmQ.Field(Ls.at(l, r2, p2), Ss.Here{m, r, g, new, old}, ls, e, k, i, f):
  match h:
    case Tuple{+w, Tuple{a, b}}:
      (w, (a, b))

# The lemmas
# ----------

def open.run(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), h: Ss.Here, live: Ls.Here.live(own9, x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> CoN.Goes(Ls.deep(own9), x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ.Runs(Ls.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      goes.move(own9, r, Hp.Eng.pages(g), Ls.none(), 0n, x, m, r, g, new, old, a, k, n, d, ls, Dr.Val.read(v), RfQ.Runs(Ls.own(own9), x, n, Rt.Ctor(e, d), ls, Ss.Here{m, r, g, new, old}), CoN.open.run(Ls.deep.at(own9, r, Hp.Eng.pages(g)), x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g)), x, fine), Ss.Here{m, r, g, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g, new, old}, live), spare, v, term, good, w, holds, a, k, past, n, e, d, ls, ev))

def open.field(+own9: Ls.Lane(), +u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), c: Ss.Here, live: Ls.Here.live(own9, x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: CoN.Opened(Ls.deep(own9), c, u, w)) -> SmQ.Field(Ls.own(own9), c, ls, e, k, i, f):
  match c:
    case Ss.Here{+m, +r, +g9, +new, +old}:
      field.move(own9, r, Hp.Eng.pages(g9), Ls.none(), 0n, m, r, g9, new, old, ls, e, k, i, f, CoN.open.field(Ls.deep.at(own9, r, Hp.Eng.pages(g9)), u, i, x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g9)), x, fine), Ss.Here{m, r, g9, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g9, new, old}, live), ls, e, k, f, w, g, label, at, nn, opened.move(own9, Ls.none(), 0n, r, Hp.Eng.pages(g9), Ss.Here{m, r, g9, new, old}, u, w, o)))

def byte.goes(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), h: Ss.Here, live: Ls.Here.live(own9, x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w),
  +ev: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> DyN.Goes(Ls.deep(own9), x, h, a, k, n, d, ls, v, RfQ.Runs(Ls.own(own9), x, n, Dy.Byte.ins(d), ls, h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      byte.move(own9, r, Hp.Eng.pages(g), Ls.none(), 0n, x, m, r, g, new, old, a, k, n, d, ls, v, RfQ.Runs(Ls.own(own9), x, n, Dy.Byte.ins(d), ls, Ss.Here{m, r, g, new, old}), DyN.goes(Ls.deep.at(own9, r, Hp.Eng.pages(g)), x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g)), x, fine), Ss.Here{m, r, g, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g, new, old}, live), spare, v, term, good, a, k, past, n, d, ls, w, holds, ev, o))
