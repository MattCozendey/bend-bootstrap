# All that is not of the lane stays: the join
# ===========================================
#
# LAW rest: Rest.law of ./lanes_rest_all.bend from the laws of the single clauses.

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
import ./lanes_rest_tasks_law.bend as Tw
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_opens.bend as Op
import ./lanes_rest_flags.bend as Fg
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_boards.bend as Bo
import ./lanes_calm.bend as Cm
import ./lanes_rest_due.bend as Du
import ./lanes_rest_lines.bend as Li
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_heard.bend as Hd
import ./lanes_rest_memory.bend as Mo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_real.bend as Rl
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_all.bend as Al
import ./lanes_rest_fresh.bend as Rf
import ./lanes_sole.bend as Ec
import ./lanes_sole_step.bend as Eo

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

def noted.one(ids: Re.Nats(), +cs: S.Cells, h: Rr.Noted(ids, cs)) -> N.Noted(ids, N.Cells.notes(cs)):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{a, r}:
      (a, noted.one(rest, cs, r))

def noted.left(xs: Re.Nats(), +ys: Re.Nats(), +cs: S.Cells, h: Rr.Noted(List.append(&2, Nat, xs, ys), cs)) -> Rr.Noted(xs, cs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{a, r}:
      (a, noted.left(rest, ys, cs, r))

def noted.both(xs: Re.Nats(), +ys: Re.Nats(), +cs: S.Cells, h: Rr.Noted(xs, cs), +k: N.Noted(ys, N.Cells.notes(cs))) -> N.Noted(List.append(&2, Nat, xs, ys), N.Cells.notes(cs)):
  match xs h:
    case Nil{} _:
      k
    case Con{+id, rest} Tuple{a, r}:
      (a, noted.both(rest, ys, cs, r, k))

def noted.all(+xs: Re.Nats(), +ys: Re.Nats(), +zs: Re.Nats(), +cs: S.Cells, a: Rr.Noted(xs, cs), b: Rr.Noted(ys, cs), c: Rr.Noted(zs, cs)) -> N.Noted(List.append(&2, Nat, xs, List.append(&2, Nat, ys, zs)), N.Cells.notes(cs)):
  noted.both(xs, List.append(&2, Nat, ys, zs), cs, a, noted.both(ys, zs, cs, b, noted.one(zs, cs, c)))

def pred(l: Nat) -> Gc.Alt({Nat.sub(l, 1n) == 0n : Nat}, Gc.Le(1n+Nat.sub(l, 1n), l)):
  match l:
    case 0n:
      Inl{{==}}
    case 1n++i:
      Inr{K.sub.le(i, 0n)}

def class(+u: Mm.Buffers, +two: Nat, h: N.Root.now(u, two)) -> N.Class.now(u, two):
  match h:
    case Tuple{_, Tuple{c, _}}:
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
def but.pick(+nr: Maybe<&2, N.Far>, b: Bool, +t: S.Task, +r: Re.Tasks(), +tu: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, a: N.Task.now.far(nr, tu, o, said, cs, u, t), h: N.Tasks.now.far(nr, r, tu, o, said, cs, u)) -> N.Tasks.now.far(nr, Bool.pick(Re.Tasks(), b, Con{t, r}, r), tu, o, said, cs, u):
  match b:
    case True{}:
      (a, h)
    case False{}:
      h

def but(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +l: Nat, +tu: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Tasks.now.far(nr, ts, tu, o, said, cs, u)) -> N.Tasks.now.far(nr, Re.Tasks.but(ts, l), tu, o, said, cs, u):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{a, r}:
      but.pick(nr, Re.Hand.not(Re.Hand.lanes(hd), l), S.Task{own, hd, p, es}, Re.Tasks.but(rest, l), tu, o, said, cs, u, a, but(nr, rest, l, tu, o, said, cs, u, r))

# The clauses on others
# ---------------------

def echo(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Rr.Works(rs, S.Tasks.owns(ts)), h: Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said))) ->
  Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs2), ts, said)):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st h:
      Ot.echoes()(g)(q)(s)(r)(e)(wd)(1n+i)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(ts)(said)(2n+i)({==})(K.le.refl(2n+i))(hw)(hr)(mb)(re)(wk)(h)

# the same, and no two lanes owe the same offer
def owed(+l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Rr.Works(rs, S.Tasks.owns(ts)),
  h: Gc.And(Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), Ec.Sole(N.Lanes.most(), u, N.Prog.two(g), e)), la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, ts, said, cs, u, p, k, c)) ->
  Gc.And(Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs2), ts, said)), Ec.Sole(N.Lanes.most(), w, N.Prog.two(g), e)):
  match h:
    case Tuple{+ec, so}:
      (echo(l, g, q, s, r, e, wd, rs, ls, gone, cs, cs2, u, w, st, ts, said, hw, hr, mb, re, wk, ec), Eo.sole(g, l, rs, ls, gone, cs, cs2, u, w, N.Turn{g, q, s, r, e, wd}, 1n+l, e, ts, said, p, k, c, st, re, wk, over, ec, la, so))

def works(+rs: Re.Recs(), +l: Nat, +a: S.All, +u: Mm.Buffers, +t: N.Turn, +w: Mm.Buffers, h: Al.Recs.right(rs, l, a, u, t, w)) -> Rr.Works(rs, S.Tasks.owns(N.All.tasks(a))):
  match h:
    case Tuple{_, Tuple{Tuple{_, wk}, _}}:
      wk

def told(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), lw: Ce.Told.law(), n: Al.Told.new(g, rs, cs, cs2, w), h: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs)) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2):
  match n:
    case Tuple{+js, Tuple{+ns, Tuple{+ks, Tuple{Tuple{e1, Tuple{e2, had}}, t}}}}:
      lw(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(js)(ns)(ks)(e1)(e2)(had)(re)(t)(h)

# the flags and the results of the offers
def flag.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +ids: Re.Nats(), +owns: Re.Nats(), +lefts: Re.Nats(), +a3: Rr.Noted(ids, cs), +b3: Rr.Noted(ids, cs2),
  m: Gc.And(Rr.Zeros(rs, ids), Rr.Freshes(rs, ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w)), h: Gc.And(N.Flags.now(ids, lefts, u), N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, u))) -> Gc.And(N.Flags.now(ids, lefts, w), N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w)):
  match m h:
    case Tuple{ze, fr} Tuple{h3, h4}:
      (Fg.flags.law()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(ids)(lefts)(re)(a3)(b3)(ze)(h3), Rf.fresh.law()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(ids)(owns)(1n+l)(K.le.refl(1n+l))(hw)(hr)(mb)(re)(a3)(b3)(over)(fr)(h4))

def flag(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +ids: Re.Nats(), +owns: Re.Nats(), +lefts: Re.Nats(), +a3: Rr.Noted(ids, cs), +b3: Rr.Noted(ids, cs2),
  m: Rr.Marks(rs, ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w), h: Gc.And(N.Flags.now(ids, lefts, u), N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, u))) -> Gc.And(N.Flags.now(ids, lefts, w), N.Fresh.now(ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w)):
  flag.of(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, st, hw, hr, mb, over, re, ids, owns, lefts, a3, b3, Rf.marks(rs, ids, N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w, m), h)

def records(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), n1: Al.Ids.noted(a, cs), n2: Al.Ids.noted(a, cs2), sa: N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs, u),
  h: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u), N.Noted(N.Numbers(a), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), u), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), u), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(a)), u))))) ->
  Gc.And(N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs2, w), Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), w), N.Noted(N.Numbers(a), N.Cells.notes(cs2))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), w),
    Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), w), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(a)), w))))):
  match rr n1 n2 h:
    case Tuple{_, Tuple{_, Tuple{va, Tuple{qu, ze}}}} Tuple{a1, Tuple{a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}} Tuple{Tuple{h1, _}, Tuple{h2, h3}}:
      +ts = N.All.tasks(a)
      +sd = S.Said.ids(N.All.said(a))
      (Sd.saids.law()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.said(a))(1n+l)(K.le.refl(1n+l))(hr)(re)(a1)(b1)(va)(over)(sa), ((Fg.quiet.law()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(S.Tasks.wants(ts))(sd)(re)(a2)(b2)(qu)(h1), noted.all(S.Tasks.owns(ts), S.Tasks.wants(ts), sd, cs2, noted.left(S.Tasks.owns(ts), N.Tasks.open(ts), cs2, b3), b2, b1)), (Op.opens.law()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.Tasks.open(ts))(List.append(&2, Nat, S.Tasks.owns(ts), sd))(1n+l)(K.le.refl(1n+l))(hw)(hr)(mb)(h2),
        flag(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, st, hw, hr, mb, over, re, List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), S.Tasks.owns(ts), N.Tasks.lefts(ts), a3, b3, ze, h3))))

def lanes(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +mb: Re.Links.boards(ls), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), cl: N.Class.now(u, N.Prog.two(g)),
  h: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c)) -> Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs2, w, p, k, c):
  match rr:
    case Tuple{_, Tuple{Tuple{kn, wk}, _}}:
      Ot.buts()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(Nat.sub(N.Lanes.most(), 1n))(N.All.tasks(a))(S.Said.ids(N.All.said(a)))(1n+l)(p)(k)(c)(m)(pi)(cl)({==})(K.le.refl(1n+l))(hw)(re)(kn)(wk)(over)(hr)(mb)(h)

def tasks(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, rs, ls, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), od: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), +mi: Re.Links.miss(ls), +de: Tk.Dealt(g, N.Other(r), cs, u),
  h: N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u)) -> N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w):
  match rr:
    case Tuple{ha, _}:
      Tw.tasks()(nr)(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.tasks(a))(1n+l)(S.Said.ids(N.All.said(a)))(K.le.refl(1n+l))(hw)(hr)(ba)(od)(re)(ha)(mi)(de)(h)

def others.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, af: After(g, cs2), r1: N.Cells.real(N.Prog.layout(g), w, cs2), t1: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2), on: S.All.once(a), tk: N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w),
  rc: Gc.And(N.Saids.now(N.All.said(a), N.Turn{g, q, s, r, e, wd}, 1n+l, cs2, w), Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), w), N.Noted(N.Numbers(a), N.Cells.notes(cs2))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), w),
    Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), w), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(a)), w))))), ec: Gc.And(Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs2), N.All.tasks(a), S.Said.ids(N.All.said(a)))), Ec.Sole(N.Lanes.most(), w, N.Prog.two(g), e)),
  la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs2, w, p, k, c)) -> Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match af rc:
    case Tuple{f1, Tuple{f2, f3}} Tuple{c1, c2}:
      (((f1, (r1, t1)), ((f2, f3), on)), (tk, (c1, (c2, (ec, la)))))

# LEMMA
def others(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, rs, ls, u, w), +rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, rs, cs, cs2, w),
  +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +mi: Re.Links.miss(ls), +mb: Re.Links.boards(ls), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), l1: Ce.Real.law(), l2: Ce.Told.law(), h: Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs, u, p, k, c)) -> Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, to}}, Tuple{Tuple{od, _}, on}}, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{ec, +la}}}}}:
      others.of(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, after(g, l, rs, ls, gone, cs, cs2, u, w, st), l1(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(re), told(g, l, rs, ls, gone, cs, cs2, u, w, st, re, l2, tn, to), on, tasks(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, ba, over, re, rr, od, mi, (m, (p, (k, (c, (rp, pi))))), tk), records(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, mb, over, re, rr, n1, n2, sa, rc),
        owed(l, g, q, s, r, e, wd, rs, ls, gone, cs, cs2, u, w, st, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, hw, hr, mb, over, re, works(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w, rr), ec, la), lanes(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, mb, over, re, rr, pi, cl, la))

# The first lane
# --------------

def idle(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +r: U32, +ts: Re.Tasks(), h: Al.Not.first(l, Gc.And(N.Root.idle(g, ts, cs, u), N.Echo.first(1n, u, N.Prog.two(g), r)))) -> Al.Not.first(l, Gc.And(N.Root.idle(g, ts, cs2, w), N.Echo.first(1n, w, N.Prog.two(g), r))):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st Tuple{h, a}:
      (Fi.idle()(g)(1n+i)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(re)(ts)({==})(h), Fi.echo(1n, g, 1n+i, rs, ls, gone, cs, cs2, u, w, st, {==}, r, a))

def new(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +m: U32, h: Al.Not.first(l, N.New.now(u, N.Prog.two(g), m))) -> Al.Not.first(l, N.New.now(w, N.Prog.two(g), m)):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st h:
      Fi.new(g, 1n+i, rs, ls, gone, cs, cs2, u, w, st, {==}, m, h)

def real.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, h: Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs, u, p, k, c)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{re, _}}, _}, _}:
      re

def link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +i: U32, +x: U32, +t: S.Yes(Re.Told.has(Re.Told.links(), i)), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(i)(x)(t)(h)

# LEMMA
def body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, rs, ls, u, w), +rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, rs, cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), l1: Ce.Real.law(), l2: Ce.Told.law(), h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c):
  match h:
    case Tuple{+o, Tuple{Tuple{Tuple{b1, bl}, b2}, Tuple{Tuple{b3, Tuple{b4, Tuple{bn, ba2}}}, Tuple{b5, Tuple{Tuple{Tuple{b6, +b7}, b8}, Tuple{+b9, Tuple{+pi, b10}}}}}}}:
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +mb = {boards.miss(ls, mi) : Re.Links.boards(ls)}
      +cl = class(u, two, b7)
      +re = real.of(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, o)
      +l64 = K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), number(g, l, rs, ls, gone, cs, cs2, u, w, st))
      (others(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, ba, over, rr, n1, n2, tn, pi, cl, mi, mb, rp, l1, l2, o), (((Bo.boards()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(l)(r)(e)(ts)(l64)(hr)(b1), Li.lines.before(g, l, rs, ls, gone, cs, u, w, r, e, l64, Li.pre(g, l, rs, ls, gone, cs, cs2, u, w, st), bl)), Bo.pages()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(Nat.sub(l, 1n))(r)(e)(p)(k)(c)(m)(pi)(cl)(pred(l))(hr)(b2)),
        ((Bo.mode()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(ts)(l)(m)(l64)(hr)(b3), (b4, (new(l, g, rs, ls, gone, cs, cs2, u, w, st, m, bn), Fi.asked(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, m, ba2)))), (Mo.memory()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(m)(N.All.check(a))(re)(gr)(ck)(b5),
          (((link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), e, {==}, b6), Fi.root()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(b7)), idle(l, g, rs, ls, gone, cs, cs2, u, w, st, mi, re, r, ts, b8)), (link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), m, {==}, b9), (Fi.pieces()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(gr)(ar)(ba)(m)(p)(k)(c)(b9)(pi), b10)))))))

def said.first(l: Nat, -P: Data, -R: Data, h: N.Said.first(l, P), f: P -> R) -> N.Said.first(l, R):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{a}:
      Inr{f(a)}

# LEMMA
def reads(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +mb: Re.Links.boards(ls), +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c):
  match rr h:
    case Tuple{ha, _} Tuple{Tuple{r1, Tuple{r2, Tuple{rh, +rp}}}, Tuple{r3, r4}}:
      +ts = N.All.tasks(a)
      ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(r1), (Du.deal()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hw)(hr)(harmless.left(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.wants(Re.Tasks.but(ts, l)), u, ha))(re)(m)(p)(k)(c)(pi)(cl)(rp)(r2), (Hd.heard(l, g, rs, ls, gone, cs, cs2, u, w, wd, m, p, k, c, st, mi, rh), Fi.read()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(hr)(gr)(ar)(p)(k)(c)(rp)))),
        (said.first(l, N.Firsts(u, N.Prog.two(g), r, e, wd, m, p, k, c), N.Firsts(w, N.Prog.two(g), r, e, wd, m, p, k, c), r3, f => Bo.firsts()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(wd)(m)(p)(k)(c)(hr)(f)), Bo.banks()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(r4)))

def mode.in(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) ->
  Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), N.Class.now(u, N.Prog.two(g)))):
  match h:
    case Tuple{Tuple{Tuple{Tuple{_, Tuple{re, _}}, _}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{cl, _}}}, _}, Tuple{_, Tuple{pi, _}}}}}}}:
      (re, (pi, cl))

def read.in(+g: N.Prog, +l: Nat, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, rp}}}, _}:
      rp

def both(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, rs, ls, u, w), +rr: Al.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: Al.Ids.noted(a, cs), +n2: Al.Ids.noted(a, cs2), +tn: Al.Told.new(g, rs, cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), +hb: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), +hd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c), x: Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), N.Class.now(u, N.Prog.two(g))))) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c)):
  match x:
    case Tuple{+re, Tuple{+pi, +cl}}:
      (body(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, mi, hw, hr, ba, over, rr, n1, n2, tn, gr, ar, read.in(g, l, q, s, r, e, wd, w0, a, cs, u, m, p, k, c, hd), ck, Rl.real(), Td.told(), hb), reads(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, mi, boards.miss(ls, mi), gr, ar, re, pi, cl, hw, h0, hr, rr, hd))

# what the lane l itself has is left out
def not.first(l: Nat, -P: Data, h: P) -> Al.Not.first(l, P):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      h

def forget(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c):
  match h:
    case Tuple{Tuple{o1, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{Tuple{ec, sl}, la}}}}}, Tuple{b1, Tuple{Tuple{b3, Tuple{b4, Tuple{bn, b5}}}, Tuple{b6, Tuple{Tuple{b7, b8}, b9}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {N.All.tasks(a) : Re.Tasks()}
      +vs = {S.Said.ids(N.All.said(a)) : Re.Nats()}
      ((o1, (but(nr, ts, l, t, 1n+l, vs, cs, u, tk), (sa, (rc, ((not.first(l, N.Echo.now(t, 1n+l, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, vs), ec), sl), Ot.forget(Nat.sub(N.Lanes.most(), 1n), l, t, g, e, 1n+l, ts, vs, cs, u, p, k, c, la)))))),
        (b1, ((Cm.forget(l, u, N.Prog.two(g), r, e, ts, l, m, b3), (b4, (not.first(l, N.New.now(u, N.Prog.two(g), m), bn), b5))), (b6, ((b7, not.first(l, Gc.And(N.Root.idle(g, ts, cs, u), N.Echo.first(1n, u, N.Prog.two(g), r)), b8)), b9)))))

# LAW
def rest.but() -> Al.Buts.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +m => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => +ba => +over => +rr => +n1 => +n2 => +tn => +gr => +ar => ck => +hb => +hd =>
    both(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, mi, hw, h0, hr, ba, over, rr, n1, n2, tn, gr, ar, ck, hb, hd, mode.in(nr, g, l, q, s, r, e, wd, a, cs, u, m, p, k, c, hb))

# LAW
def rest() -> Al.Rest.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +m => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => +ba => +over => +rr => +n1 => +n2 => +tn => +gr => +ar => ck => hb => +hd =>
    rest.but()(nr)(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(a)(w0)(m)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(over)(rr)(n1)(n2)(tn)(gr)(ar)(ck)(forget(nr, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, hb))(hd)
