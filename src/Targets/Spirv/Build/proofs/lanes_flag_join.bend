# A lane says that it gave its task up: all that is not of the lane stays
# ======================================================================
#
# As Buts.law of ./lanes_rest_all.bend, for the turn of ./lanes_flag.bend: what the lane writes in a record is one half 6 or 7, and it is 1.
#
#   both     LEMMA: one place of the turn, without what the lane itself has

import Base
import ./lanes_sole.bend as So
import ./lanes_sole_rest.bend as Lr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_cells.bend as Ce
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_tasks_law.bend as Tw
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_opens.bend as Op
import ./lanes_rest_flags.bend as Fg
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_due.bend as Du
import ./lanes_rest_lines.bend as Li
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_memory.bend as Mo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_real.bend as Rl
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_flag.bend as Fw
import ./lanes_rest_fresh.bend as Rf
import ./lanes_flag_deal.bend as Fd
import ./lanes_flag_tasks.bend as Ft
import ./lanes_flag_others.bend as Fo
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_heard.bend as Hd

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# nobody of the others asks anything of this record, and who does not wait for it does not speak of it
def Right(+id: Nat, +i: U32, +l: Nat, +a: S.All) -> Data:
  Gc.And(Fw.Six(i), Gc.And(No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(N.All.tasks(a), l)), id)), Gc.Alt(S.Yes(S.Nats.has(N.Tasks.lefts(N.All.tasks(a)), id)), No(S.Nats.has(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), id)))))

def records(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Right(id0, i0, l, a), n1: Al.Ids.noted(a, cs), n2: Al.Ids.noted(a, cs2), sw: So.Sole(u, N.Prog.two(g), e) -> So.Sole(w, N.Prog.two(g), e), sa: N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs, u),
  h: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u), N.Noted(N.Numbers(a), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), u), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), u), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(a)), u))))) ->
  Gc.And(N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs2, w), Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), w), N.Noted(N.Numbers(a), N.Cells.notes(cs2))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), w),
    Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), w), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(a)), w))))):
  match rr n1 n2 sa h:
    case Tuple{+h6, Tuple{_, +wh}} Tuple{a1, Tuple{a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}} Tuple{so, sa} Tuple{Tuple{h1, _}, Tuple{h2, Tuple{h3, hf}}}:
      +ts = N.All.tasks(a)
      +sd = S.Said.ids(N.All.said(a))
      +fl = List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts))
      ((sw(so), Sd.saids.law()(g)(q)(s)(r)(e)(wd)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.said(a))(1n+l)(K.le.refl(1n+l))(hr)(re)(a1)(b1)(Fw.values(sd, id0, i0, h6))(over)(sa)), ((Fg.quiet.law()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(S.Tasks.wants(ts))(sd)(re)(a2)(b2)(Fw.quiets(S.Tasks.wants(ts), id0, i0, h6))(h1), Rj.noted.all(S.Tasks.owns(ts), S.Tasks.wants(ts), sd, cs2, Rj.noted.left(S.Tasks.owns(ts), N.Tasks.open(ts), cs2, b3), b2, b1)), (Op.opens.law()(g)(q)(s)(r)(e)(wd)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(N.Tasks.open(ts))(List.append(&2, Nat, S.Tasks.owns(ts), sd))(1n+l)(K.le.refl(1n+l))(hw)(hr)(mb)(h2),
        (Fw.flags(fl, fl, g, l, id0, i0, ls, gone, cs, cs2, u, w, N.Tasks.lefts(ts), st, re, wh, Fg.subs.all(fl), a3, b3, h3),
          Rf.fresh.law()(g)(q)(s)(r)(e)(wd)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(fl)(S.Tasks.owns(ts))(1n+l)(K.le.refl(1n+l))(hw)(hr)(mb)(re)(a3)(b3)(over)(Fw.freshes(fl, id0, i0, N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(ts), w, h6))(hf)))))

def worked(+id0: Nat, +i0: U32, +l: Nat, +a: S.All, rr: Right(id0, i0, l, a)) -> Rr.Works(Fw.Rs(id0, i0), S.Tasks.owns(N.All.tasks(a))):
  match rr:
    case Tuple{h6, _}:
      Fo.works(id0, i0, S.Tasks.owns(N.All.tasks(a)), h6)

def lanes(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Right(id0, i0, l, a), pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), cl: N.Class.now(u, N.Prog.two(g)),
  h: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c)) -> Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs2, w, p, k, c):
  match rr:
    case Tuple{h6, _}:
      Fo.lanes(Nat.sub(N.Lanes.most(), 1n), g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), m, p, k, c, {==}, st, re, h6, mb, (pi, cl), K.le.refl(1n+l), hw, hr, h)

def tasks(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, Fw.Rs(id0, i0), gone, cs, u), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Right(id0, i0, l, a), od: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), +mb: Re.Links.boards(ls), +hv: Du.Has(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, r),
  h: N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u)) -> N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w):
  match rr:
    case Tuple{h6, Tuple{no, _}}:
      Ft.tasks(nr, g, q, s, r, e, wd, l, id0, i0, ls, gone, cs, cs2, u, w, st, N.All.tasks(a), S.Said.ids(N.All.said(a)), hw, hr, h6, Inl{ba}, hv, re, no, mb, h)

def others(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, Fw.Rs(id0, i0), gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: Right(id0, i0, l, a), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, Fw.Rs(id0, i0), cs, cs2, w),
  +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +mi: Re.Links.miss(ls), +mb: Re.Links.boards(ls), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), l1: Ce.Real.law(), l2: Ce.Told.law(), h: Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs, u, p, k, c)) -> Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, to}}, Tuple{Tuple{od, _}, on}}, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{+ec, +la}}}}}:
      +ov2 = Re.right.over(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w, over)
      Rj.others.of(nr, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, Rj.after(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st), l1(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(re), Rj.told(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, re, l2, tn, to), on, tasks(nr, g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, ba, ov2, re, rr, od, mb, ((st, mb), (re, (m, (p, (k, (c, ((pi, cl), rp))))))), tk), records(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, mb, ov2, re, rr, n1, n2, so => Lr.state(N.Turn{g, q, s, r, e, wd}, 1n+l, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, e, a, p, k, c, st, re, n1, over, ec, la, so), sa, rc),
        Rj.echo(l, g, q, s, r, e, wd, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, N.All.tasks(a), S.Said.ids(N.All.said(a)), hw, hr, mb, re, worked(id0, i0, l, a, rr), ec), lanes(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, mb, ov2, re, rr, pi, cl, la))

def body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, Fw.Rs(id0, i0), gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: Right(id0, i0, l, a), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, Fw.Rs(id0, i0), cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), l1: Ce.Real.law(), l2: Ce.Told.law(), h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c):
  match h:
    case Tuple{+o, Tuple{Tuple{Tuple{b1, bl}, b2}, Tuple{Tuple{b3, Tuple{b4, Tuple{bn, ba2}}}, Tuple{b5, Tuple{Tuple{Tuple{b6, +b7}, b8}, Tuple{+b9, Tuple{+pi, b10}}}}}}}:
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +mb = {Rj.boards.miss(ls, mi) : Re.Links.boards(ls)}
      +cl = Rj.class(u, two, b7)
      +re = Rj.real.of(nr, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, o)
      +l64 = K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), Rj.number(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st))
      (others(nr, g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, ba, over, rr, n1, n2, tn, pi, cl, mi, mb, rp, l1, l2, o), (((Bo.boards()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(l)(r)(e)(ts)(l64)(hr)(b1), Li.lines.before(g, l, Fw.Rs(id0, i0), ls, gone, cs, u, w, r, e, l64, Li.pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st), bl)), Bo.pages()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(Nat.sub(l, 1n))(r)(e)(p)(k)(c)(m)(pi)(cl)(Rj.pred(l))(hr)(b2)),
        ((Bo.mode()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(ts)(l)(m)(l64)(hr)(b3), (b4, (Rj.new(l, g, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, m, bn), Fi.asked(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mi, m, ba2)))), (Mo.memory()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(m)(N.All.check(a))(re)(gr)(ck)(b5),
          (((Rj.link(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), e, {==}, b6), Fi.root()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(b7)), Rj.idle(l, g, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mi, re, r, ts, b8)), (Rj.link(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), m, {==}, b9), (Fi.pieces()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(gr)(ar)(ba)(m)(p)(k)(c)(b9)(pi), b10)))))))

def reads(+g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +mb: Re.Links.boards(ls), +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), rr: Right(id0, i0, l, a), h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c):
  match rr h:
    case Tuple{+h6, _} Tuple{Tuple{r1, Tuple{r2, Tuple{rh, +rp}}}, Tuple{r3, r4}}:
      +ts = N.All.tasks(a)
      ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(r1), (Fd.deal.of(g, l, id0, i0, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, 1n+l, w0, K.le.refl(1n+l), hw, Fd.behind(g, l, id0, i0, ls, gone, cs, u, w, cs2, ts, Wo.pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mb), h6, st), hr, ((st, mb), (re, (m, (p, (k, (c, ((pi, cl), rp))))))), Wo.pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mb), r2), (Hd.heard(l, g, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, wd, m, p, k, c, st, mi, rh), Fi.read()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(hr)(gr)(ar)(p)(k)(c)(rp)))),
        (Rj.said.first(l, N.Firsts(u, N.Prog.two(g), r, e, wd, m, p, k, c), N.Firsts(w, N.Prog.two(g), r, e, wd, m, p, k, c), r3, f => Bo.firsts()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(wd)(m)(p)(k)(c)(hr)(f)), Bo.banks()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(r4)))

def both(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, Fw.Rs(id0, i0), gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: Right(id0, i0, l, a), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, Fw.Rs(id0, i0), cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), +hb: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), +hd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c), x: Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), N.Class.now(u, N.Prog.two(g))))) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c)):
  match x:
    case Tuple{+re, Tuple{+pi, +cl}}:
      (body(nr, g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, mi, hw, hr, ba, over, rr, n1, n2, tn, gr, ar, Rj.read.in(g, l, q, s, r, e, wd, w0, a, cs, u, m, p, k, c, hd), ck, Rl.real(), Td.told(), hb), reads(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, mi, Rj.boards.miss(ls, mi), gr, ar, re, pi, cl, hw, h0, hr, rr, hd))
