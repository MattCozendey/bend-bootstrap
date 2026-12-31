# All that is not of the lane stays: the join
# ===========================================
#
# LEMMA rest: Rest.law of ./lanes_rest_all.bend from the laws of the single clauses. Three of them are premises here: Real.law and Told.law of ./lanes_rest_cells.bend, and Tasks.law of ./lanes_rest_tasks.bend.

import Base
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
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_opens.bend as Op
import ./lanes_rest_flags.bend as Fg
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_memory.bend as Mo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_all.bend as Al

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Small facts
# -----------

def every(ys: List<&2, U32>, +xs: List<&2, U32>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+y, rest}:
      Re.Told.has(xs, y) && every(rest, xs)

def has.if(b: Bool, +c: Bool, +y: U32, +i: U32, +xs: List<&2, U32>, +e: {U32.is_eq(y, i) == b : Bool}, +h: S.Yes(Re.Told.has(xs, y)), +n: No(Re.Told.has(xs, i)), next: No(c)) -> No(Bool.or(b, c)):
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Re.Told.has(xs, i), False{}, Equal.sym(Bool, Re.Told.has(xs, i), True{}, (%Q.eq.of(y, i, e) : S.Yes(Re.Told.has(xs, _)); h)), n)
    case False{}:
      next

def has.sub(ys: List<&2, U32>, +xs: List<&2, U32>, +i: U32, +h: S.Yes(every(ys, xs)), +n: No(Re.Told.has(xs, i))) -> No(Re.Told.has(ys, i)):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      has.if(U32.is_eq(y, i), Re.Told.has(rest, i), y, i, xs, {==}, K.and.l(Re.Told.has(xs, y), every(rest, xs), h), n, has.sub(rest, xs, i, K.and.r(Re.Told.has(xs, y), every(rest, xs), h), n))

# who writes none of the words that the state names writes none of the boards
def boards.miss(ls: List<&2, U32>, h: Re.Links.apart(ls, Re.Told.links())) -> Re.Links.apart(ls, Re.Bank.links()):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{+i, rest} Tuple{n, r}:
      (has.sub(Re.Bank.links(), Re.Told.links(), i, {==}, n), boards.miss(rest, r))

def nat.if(b: Bool, +c: Bool, +d: Bool, h: No(Bool.or(b, d)), next: No(d) -> No(c)) -> No(Bool.or(b, c)):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def nat.left(xs: Re.Nats(), +ys: Re.Nats(), +i: Nat, +h: No(S.Nats.has(List.append(&2, Nat, xs, ys), i))) -> No(S.Nats.has(xs, i)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      nat.if(Nat.is_eq(i, x), S.Nats.has(rest, i), S.Nats.has(List.append(&2, Nat, rest, ys), i), h, n => nat.left(rest, ys, i, n))

def harmless.left(rs: Re.Recs(), +xs: Re.Nats(), +ys: Re.Nats(), +u: Mm.Buffers, h: Re.Recs.harmless(rs, List.append(&2, Nat, xs, ys), u)) -> Re.Recs.harmless(rs, xs, u):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, _, _}, rest} Tuple{Inl{n}, r}:
      (Inl{nat.left(xs, ys, id, n)}, harmless.left(rest, xs, ys, u, r))
    case Con{Re.Rec{_, _, _}, rest} Tuple{Inr{a}, r}:
      (Inr{a}, harmless.left(rest, xs, ys, u, r))

def pred(l: Nat) -> Gc.Alt({Nat.sub(l, 1n) == 0n : Nat}, Gc.Le(1n+Nat.sub(l, 1n), l)):
  match l:
    case 0n:
      Inl{{==}}
    case 1n++i:
      Inr{K.sub.le(i, 0n)}

def class(+u: Mm.Buffers, +two: Nat, h: N.Root.now(u, two)) -> N.Class.now(u, two):
  match h:
    case Tuple{_, c}:
      c

# the spaces and the places after the turn
def After(+g: N.Prog, +cs2: S.Cells) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), cs2), Gc.And(N.Spaces.order(N.Cells.lanes(cs2), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs2))))

def after(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> After(g, cs2):
  match cs cs2 h:
    case S.Cells{_, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, fine}, Tuple{_, Tuple{_, Tuple{Tuple{o, f}, _}}}}, _}}}:
      (fine, (o, f))

def number(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Gc.Le(1n+l, 64n):
  match h:
    case Tuple{Tuple{a, _}, _}:
      a

# those that count are some of all
def but.pick(b: Bool, +t: S.Task, +r: Re.Tasks(), +tu: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, a: N.Task.now(tu, o, said, cs, u, t), h: N.Tasks.now(r, tu, o, said, cs, u)) -> N.Tasks.now(Bool.pick(Re.Tasks(), b, Con{t, r}, r), tu, o, said, cs, u):
  match b:
    case True{}:
      (a, h)
    case False{}:
      h

def but(ts: Re.Tasks(), +l: Nat, +tu: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Tasks.now(ts, tu, o, said, cs, u)) -> N.Tasks.now(Re.Tasks.but(ts, l), tu, o, said, cs, u):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{a, r}:
      but.pick(Re.Hand.not(Re.Hand.lanes(hd), l), S.Task{own, hd, p, es}, Re.Tasks.but(rest, l), tu, o, said, cs, u, a, but(rest, l, tu, o, said, cs, u, r))

# The clauses on others
# ---------------------

def echo(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), +said: Re.Nats(), +hw: Gc.Le(wd, 64n), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)) ->
  Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs2), ts, said)):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st h:
      Ot.echoes()(g)(q)(s)(r)(e)(wd)(1n+i)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(ts)(said)(2n+i)({==})(K.le.refl(2n+i))(hw)(h)

def told(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), lw: Ce.Told.law(), n: Al.Told.new(g, rs, cs, cs2, w), h: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs)) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2):
  match n:
    case Tuple{+js, Tuple{+ns, Tuple{+ks, Tuple{Tuple{e1, Tuple{e2, had}}, t}}}}:
      lw(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(js)(ns)(ks)(e1)(e2)(had)(re)(t)(h)

def records(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u), n1: Al.Ids.noted(a, cs), n2: Al.Ids.noted(a, cs2), sa: N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs, u),
  h: Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), u), N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), u)))) ->
  Gc.And(N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs2, w), Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), w), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), w),
    N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), w)))):
  match rr n1 n2 h:
    case Tuple{_, Tuple{_, Tuple{va, Tuple{qu, ze}}}} Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}} Tuple{h1, Tuple{h2, h3}}:
      +ts = N.All.tasks(a)
      +sd = S.Said.ids(N.All.said(a))
      (Sd.saids.law()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.said(a))(1n+l)(K.le.refl(1n+l))(hr)(re)(a1)(b1)(va)(over)(sa), (Fg.quiet.law()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(S.Tasks.wants(ts))(sd)(re)(a2)(b2)(qu)(h1), (Op.opens.law()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.Tasks.open(ts))(List.append(&2, Nat, S.Tasks.owns(ts), sd))(1n+l)(K.le.refl(1n+l))(hw)(h2),
        Fg.flags.law()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)))(N.Tasks.lefts(ts))(re)(a3)(b3)(ze)(h3))))

def lanes(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u), pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c), cl: N.Class.now(u, N.Prog.two(g)),
  h: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c)) -> Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs2, w, p, k, c):
  match rr:
    case Tuple{_, Tuple{kn, _}}:
      Ot.lanes()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(Nat.sub(N.Lanes.most(), 1n))(N.All.tasks(a))(S.Said.ids(N.All.said(a)))(1n+l)(p)(k)(c)(m)(pi)(cl)({==})(K.le.refl(1n+l))(hw)(re)(kn)(over)(h)

def tasks(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u), od: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), lw: Tk.Tasks.law(),
  h: N.Tasks.now(N.All.tasks(a), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u)) -> N.Tasks.now(Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w):
  match rr:
    case Tuple{ha, _}:
      lw(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.tasks(a))(1n+l)(S.Said.ids(N.All.said(a)))(K.le.refl(1n+l))(hw)(hr)(ba)(od)(re)(ha)(over)(but(N.All.tasks(a), l, N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u, h))

def others.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, af: After(g, cs2), r1: N.Cells.real(N.Prog.layout(g), w, cs2), t1: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2), on: S.All.once(a), tk: N.Tasks.now(Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w),
  rc: Gc.And(N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs2, w), Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), w), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), w),
    N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), w)))), ec: Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs2), N.All.tasks(a), S.Said.ids(N.All.said(a)))),
  la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs2, w, p, k, c)) -> Al.Others.but(N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match af rc:
    case Tuple{f1, Tuple{f2, f3}} Tuple{c1, c2}:
      (((f1, (r1, t1)), ((f2, f3), on)), (tk, (c1, (c2, (ec, la)))))

# LEMMA
def others(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, ls, u), +rr: Al.Recs.right(rs, l, a, u), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, rs, cs, cs2, w),
  +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c), +cl: N.Class.now(u, N.Prog.two(g)), l1: Ce.Real.law(), l2: Ce.Told.law(), l3: Tk.Tasks.law(), h: N.Others.now(N.Turn{g, q, s, r, e, wd}, 1n+l, a, N.All.tasks(a), cs, u, p, k, c)) -> Al.Others.but(N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, to}}, Tuple{Tuple{od, _}, on}}, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{ec, la}}}}}:
      others.of(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, after(g, l, rs, ls, gone, cs, cs2, u, w, st), l1(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(re), told(g, l, rs, ls, gone, cs, cs2, u, w, st, re, l2, tn, to), on, tasks(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, ba, over, re, rr, od, l3, tk), records(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, over, re, rr, n1, n2, sa, rc),
        echo(l, g, q, s, r, e, wd, rs, ls, gone, cs, cs2, u, w, st, N.All.tasks(a), S.Said.ids(N.All.said(a)), hw, ec), lanes(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, over, re, rr, pi, cl, la))

# The first lane
# --------------

def idle(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +ts: Re.Tasks(), h: N.Root.idle(g, ts, cs, u)) -> Al.Not.first(l, N.Root.idle(g, ts, cs2, w)):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st h:
      Fi.idle()(g)(1n+i)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(ts)({==})(h)

def real.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, h: N.Others.now(N.Turn{g, q, s, r, e, wd}, 1n+l, a, N.All.tasks(a), cs, u, p, k, c)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{re, _}}, _}, _}:
      re

def link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +i: U32, +x: U32, +t: S.Yes(Re.Told.has(Re.Told.links(), i)), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(i)(x)(t)(h)

# LEMMA
def body(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, ls, u), +rr: Al.Recs.right(rs, l, a, u), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, rs, cs, cs2, w),
  gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), l1: Ce.Real.law(), l2: Ce.Told.law(), l3: Tk.Tasks.law(), h: L.Body(N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Al.Body.but(N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c):
  match h:
    case Tuple{+o, Tuple{Tuple{b1, b2}, Tuple{Tuple{b3, b4}, Tuple{b5, Tuple{Tuple{Tuple{b6, +b7}, b8}, Tuple{b9, Tuple{+pi, b10}}}}}}}:
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +mb = {boards.miss(ls, mi) : Re.Links.boards(ls)}
      +cl = class(u, two, b7)
      +l64 = K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), number(g, l, rs, ls, gone, cs, cs2, u, w, st))
      (others(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, ba, over, rr, n1, n2, tn, pi, cl, l1, l2, l3, o), ((Bo.boards()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(l)(r)(e)(ts)(l64)(hr)(b1), Bo.pages()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(Nat.sub(l, 1n))(r)(e)(p)(k)(c)(m)(pi)(cl)(pred(l))(hr)(b2)),
        ((Bo.mode()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(ts)(l)(m)(l64)(hr)(b3), b4), (Mo.memory()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(m)(N.All.check(a))(real.of(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, o))(gr)(ck)(b5),
          (((link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), e, {==}, b6), Fi.root()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(b7)), idle(l, g, rs, ls, gone, cs, cs2, u, w, st, mi, ts, b8)), (link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), m, {==}, b9), (Fi.pieces()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(m)(p)(k)(c)(pi), b10)))))))

def said.first(l: Nat, -P: Data, -R: Data, h: N.Said.first(l, P), f: P -> R) -> N.Said.first(l, R):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{a}:
      Inr{f(a)}

# LEMMA
def reads(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mb: Re.Links.boards(ls), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), rr: Al.Recs.right(rs, l, a, u), h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c):
  match rr h:
    case Tuple{ha, _} Tuple{Tuple{r1, r2}, Tuple{r3, r4}}:
      +ts = N.All.tasks(a)
      ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(r1), Bo.deal()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hw)(hr)(harmless.left(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.wants(Re.Tasks.but(ts, l)), u, ha))(r2)),
        (said.first(l, N.Firsts(u, N.Prog.two(g), r, e, wd, m, p, k, c), N.Firsts(w, N.Prog.two(g), r, e, wd, m, p, k, c), r3, f => Bo.firsts()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(wd)(m)(p)(k)(c)(hr)(f)), Bo.banks()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(r4)))

# LAW, from three of the laws of the clauses
def rest(l1: Ce.Real.law(), l2: Ce.Told.law(), l3: Tk.Tasks.law()) -> Al.Rest.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +m => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => +ba => +over => +rr => +n1 => +n2 => +tn => gr => ck => hb => hd =>
    (body(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, mi, hw, hr, ba, over, rr, n1, n2, tn, gr, ck, l1, l2, l3, hb), reads(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, boards.miss(ls, mi), hw, h0, hr, rr, hd))
