import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_now.bend as N
import ./lanes_lane.bend as La
import ./lanes_areas.bend as Ar
import ./lanes_goes.bend as Go
import ./lanes_ground.bend as E
import ./lanes_ground_memory.bend as Mg
import ./lanes_enter_step.bend as Es
import ./lanes_enter_first.bend as Ef
import ./lanes_first_step.bend as Fz
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_records.bend as Rc
import ./lanes_rest_told_only.bend as To
import ./lanes_room.bend as Ro2
import ./lanes_room_state.bend as Rs

# THE REST OF THE STATE BEHIND A LANE WHOSE SPACE MOVED IN THE CALL
# =================================================================
#
# Rest.law of ./lanes_rest_all.bend for a lane that writes some halves of records and words of its slice, and then has the space that ./lanes_room.bend gives it: `rest`. A lane that gives work back (by a failure, or as its work
# has ended) comes to this state.

def Lanes() -> Data:
  List<&2, S.Lane>

# The end of the memory
# ---------------------

def top.le(old: Nat, e: Nat, hi: Nat, h: Gc.Le(e, hi), g: Gc.Le(old, hi)) -> Gc.Le(Nat.add(Nat.sub(e, old), old), hi):
  match old e hi h g:
    case 0n +e +hi h _:
      %Equal.sym(Nat, Nat.add(Nat.sub(e, 0n), 0n), Nat.sub(e, 0n), K.add.zero(Nat.sub(e, 0n))) : Gc.Le(_, hi)
      %Equal.sym(Nat, Nat.sub(e, 0n), e, K.sub.zero(e)) : Gc.Le(_, hi)
      h
    case 1n++q 0n +hi _ g:
      g
    case 1n++q 1n++p 0n h _:
      K.ff(Gc.Le(Nat.add(Nat.sub(1n+p, 1n+q), 1n+q), 0n), h)
    case 1n++q 1n++p 1n++j h g:
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), K.add.succ(Nat.sub(p, q), q)) : Gc.Le(_, 1n+j)
      top.le(q, p, j, h, g)

def within.grown(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, +hi: Nat, +le: Gc.Le(e, hi), h: Ap.Within(Ap.app(S.Space.spans(y, s), Nil{}), 0n, hi)) -> Ap.Within(Ap.app(S.Space.spans(y, Ro2.Grown(s, e, nx)), Nil{}), 0n, hi):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, _}, _} Tuple{a, Tuple{b, Tuple{Tuple{_, d}, _}}}:
      (a, (b, ((Li.le.zero(old), top.le(old, e, hi, le, K.le.trans(old, Nat.add(Nat.sub(end, old), old), hi, K.le.right(Nat.sub(end, old), old), d))), Unit{})))

def ends.at(+y: Rt.Layout, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +w: Mm.Buffers, +n: U32, +n2: U32, +of: Ap.Of(ss, 0n, s), +en: {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, eq: {n2 == n : U32}, le: Gc.Le(e, U32.to_nat(U32.shrn(n2, 1n))), h: Ap.Within(Re.Own.spans(ss, 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n)))) ->
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Re.Own.spans(P.Lanes.put(ss, 0n, Ro2.Grown(s, e, nx)), 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n))))):
  +hi = U32.to_nat(U32.shrn(n, 1n))
  +s2 = Ro2.Grown(s, e, nx)
  (n, (en, (%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), Ap.app(S.Space.spans(y, s2), Nil{}), Es.own(P.Lanes.put(ss, 0n, s2), y, 0n, s2, Ef.of(ss, 0n, s2))) : Ap.Within(_, 0n, hi);
    within.grown(y, s, e, nx, hi, (%eq : Gc.Le(e, U32.to_nat(U32.shrn(_, 1n))); le), (%Es.own(ss, y, 0n, s, of) : Ap.Within(_, 0n, hi); h)))))

def ends.join(+y: Rt.Layout, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +of: Ap.Of(ss, 0n, s), +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, ho: Ro2.Holds(u, e), h: Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Re.Own.spans(ss, 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n)))))) ->
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Re.Own.spans(P.Lanes.put(ss, 0n, Ro2.Grown(s, e, nx)), 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n))))):
  match ho h:
    case Tuple{+n2, Tuple{+e2, le}} Tuple{+n, Tuple{+en, wi}}:
      ends.at(y, ss, s, e, nx, w, n, n2, of, en, K.some.inj(U32, n2, n, Equal.trans(Maybe<&2, U32>, Some{n2}, W.Size(u, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(u, 1), Some{n2}, e2), Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(w, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), sz), en))), le, wi)

def ends(l: Nat, +g: N.Prog, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, of: Ap.Of(ss, l, s), +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, ho: Ro2.Holds(u, e), re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss})) ->
  Re.Ends.right(l, g, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w):
  match l of:
    case 0n +of:
      ends.join(N.Prog.layout(g), ss, s, e, nx, u, w, of, sz, ho, Fz.ends(g, S.Cells{m, shown, notes, ss}, u, w, sz, re))
    case 1n+_ _:
      Unit{}

# What is a note
# --------------

def noted.con(+x: Nat, +xs: Re.Nats(), +ys: Re.Nats(), +ns: H.Spots(), a: Gc.Spots.has(ns, x, S.Record.words()), h: Gc.And(N.Noted(xs, ns), N.Noted(ys, ns))) -> Gc.And(N.Noted(Con{x, xs}, ns), N.Noted(ys, ns)):
  match h:
    case Tuple{b, c}:
      ((a, b), c)

def noted.left(xs: Re.Nats(), +ys: Re.Nats(), +ns: H.Spots(), h: N.Noted(List.append(&2, Nat, xs, ys), ns)) -> Gc.And(N.Noted(xs, ns), N.Noted(ys, ns)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{+x, +rest} Tuple{a, t}:
      noted.con(x, rest, ys, ns, a, noted.left(rest, ys, ns, t))

def noted.app(xs: Re.Nats(), +ys: Re.Nats(), +ns: H.Spots(), h: N.Noted(xs, ns), g: N.Noted(ys, ns)) -> N.Noted(List.append(&2, Nat, xs, ys), ns):
  match xs h:
    case Nil{} _:
      g
    case Con{+x, +rest} Tuple{a, t}:
      (a, noted.app(rest, ys, ns, t, g))

def noted.cells(xs: Re.Nats(), +cs: S.Cells, h: N.Noted(xs, N.Cells.notes(cs))) -> Rc.Noted(xs, cs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, t}:
      (a, noted.cells(rest, cs, t))

def open.entries(es: List<&2, S.Entry>, +ns: H.Spots(), h: N.Noted(S.Entries.ids(es), ns)) -> N.Noted(S.Entries.open(es), ns):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} h:
      open.entries(rest, ns, h)
    case Con{S.Entry{_, _, S.Phase.open{}, _}, rest} Tuple{a, t}:
      (a, open.entries(rest, ns, t))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, rest} Tuple{_, t}:
      open.entries(rest, ns, t)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, rest} Tuple{_, t}:
      open.entries(rest, ns, t)

def open.one(+ps: Re.Nats(), +es: List<&2, S.Entry>, +rest: Re.Tasks(), +ns: H.Spots(), h: N.Noted(List.append(&2, Nat, ps, List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest))), ns), ih: N.Noted(S.Tasks.wants(rest), ns) -> N.Noted(N.Tasks.open(rest), ns)) -> N.Noted(List.append(&2, Nat, S.Entries.open(es), N.Tasks.open(rest)), ns):
  +a = {noted.left(S.Entries.ids(es), S.Tasks.wants(rest), ns, L.snd(N.Noted(ps, ns), N.Noted(List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), ns), noted.left(ps, List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), ns, h))) : Gc.And(N.Noted(S.Entries.ids(es), ns), N.Noted(S.Tasks.wants(rest), ns))}
  noted.app(S.Entries.open(es), N.Tasks.open(rest), ns, open.entries(es, ns, L.fst(N.Noted(S.Entries.ids(es), ns), N.Noted(S.Tasks.wants(rest), ns), a)), ih(L.snd(N.Noted(S.Entries.ids(es), ns), N.Noted(S.Tasks.wants(rest), ns), a)))

# an offer that nobody has yet is one that somebody wants
def open.noted(ts: Re.Tasks(), +ns: H.Spots(), h: N.Noted(S.Tasks.wants(ts), ns)) -> N.Noted(N.Tasks.open(ts), ns):
  match ts:
    case Nil{}:
      Unit{}
    case Con{S.Task{_, _, +p, +es}, +rest}:
      open.one(S.Point.ids(p), es, rest, ns, h, k => open.noted(rest, ns, k))

# LEMMA
def ids(+a: S.All, +cs: S.Cells, h: N.Noted(N.Numbers(a), N.Cells.notes(cs))) -> Al.Ids.noted(a, cs):
  +ts = N.All.tasks(a)
  +ns = N.Cells.notes(cs)
  +sa = S.Said.ids(N.All.said(a))
  +x = {noted.left(S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), sa), ns, h) : Gc.And(N.Noted(S.Tasks.owns(ts), ns), N.Noted(List.append(&2, Nat, S.Tasks.wants(ts), sa), ns))}
  +z = {noted.left(S.Tasks.wants(ts), sa, ns, L.snd(N.Noted(S.Tasks.owns(ts), ns), N.Noted(List.append(&2, Nat, S.Tasks.wants(ts), sa), ns), x)) : Gc.And(N.Noted(S.Tasks.wants(ts), ns), N.Noted(sa, ns))}
  +wa = L.fst(N.Noted(S.Tasks.wants(ts), ns), N.Noted(sa, ns), z)
  (noted.cells(sa, cs, L.snd(N.Noted(S.Tasks.wants(ts), ns), N.Noted(sa, ns), z)), (noted.cells(S.Tasks.wants(ts), cs, wa),
    noted.cells(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), cs, noted.app(S.Tasks.owns(ts), N.Tasks.open(ts), ns, L.fst(N.Noted(S.Tasks.owns(ts), ns), N.Noted(List.append(&2, Nat, S.Tasks.wants(ts), sa), ns), x), open.noted(ts, ns, wa)))))

# What the state says of the cells
# --------------------------------

def Has(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), Gc.And(N.Spaces.few(N.Cells.lanes(cs)), Gc.And(S.All.once(a), Gc.And(N.Noted(N.Numbers(a), N.Cells.notes(cs)), N.Memory.now(g, q, cs, u, m, N.All.check(a))))))))

# LEMMA
def has(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: La.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Has(g, q, a, cs, u, m):
  match h:
    case Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, w}, on}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, n}, _}, _}}}}, Tuple{_, Tuple{_, Tuple{me, _}}}}:
      (f, (re, (o, (w, (on, (n, me))))))

# The state
# ---------

def told(+g: N.Prog, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: Al.Told.new(g, rs, S.Cells{S.Puts.on(Ro2.Zeros(Ro2.First(s)), m), shown, notes, ss}, To.With(rs, S.Cells{S.Puts.on(Ro2.Zeros(Ro2.First(s)), m), shown, notes, ss}), w)) ->
  Al.Told.new(g, rs, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w):
  h

def recs.mem(rs: Re.Recs(), +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w)) -> Re.Recs.now(rs, S.Cells{m2, shown, notes, ss}, u, w):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{_, _, _}, rest} Tuple{a, Tuple{b, t}}:
      (a, (b, recs.mem(rest, m, m2, shown, notes, ss, u, w, t)))

def space.fit(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, of: Ap.Of(ss, l, s), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Space.fit(y, s):
  L.snd(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), Sh.own(y, m, shown, notes, ss, l, s, of, h))

def space.order(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, of: Ap.Of(ss, l, s), h: N.Spaces.order(ss, y)) -> Es.Order(y, s):
  L.fst(Es.Order(y, s), Unit, Es.order.out(y, l, s, Nil{}, Ar.order.of(ss, y, l, s, of, h)))

# LEMMA: the step
def step(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +of: Ap.Of(ss, l, s), +en: Ro2.Ends(l, s, e), ho: Ro2.Holds(u, e),
  +kp: Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, ls, Nil{}), u, w), +lf: Re.Links.fine(ls), +rn: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), +mf: Re.Memory.fits(u), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +od: N.Spaces.order(ss, N.Prog.layout(g)), +fw: N.Spaces.few(ss)) ->
    Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), u, w):
  +y = N.Prog.layout(g)
  +sz = {Rr.size.keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, ls, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  ((hl, ro), (kp, (Ro2.step.of(y, rs, m, shown, notes, ss, l, s, e, nx, ws, of, en, space.fit(y, m, shown, notes, ss, l, s, of, h), space.order(y, ss, l, s, of, od), h, od, fw, hl), ((Inl{{==}}, rn), (lf, (ends(l, g, rs, m, shown, notes, ss, s, e, nx, u, w, of, sz, ho, re), Fz.fits.of(u, w, sz, mf)))))))

def alone(l: Nat, +g: N.Prog, +r: U32, +rs: Re.Recs(), +cs: S.Cells, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers) -> Ro.Alone.right(l, g, r, Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u):
  match l:
    case 0n:
      (Ro2.Grown(s, e, nx), Ro2.there(rs, cs, 0n, s, e, nx))
    case 1n+_:
      Inl{{==}}

# what the lane has, from Room.law and from what it wrote
def Moves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +a: S.All, +cs: S.Cells, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn) -> Data:
  Gc.And(Gc.And(Ap.Of(N.Cells.lanes(cs), l, s), Gc.And(Ro2.Ends(l, s, e), Gc.And(Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), Ro2.Holds(u, e)))), Gc.And(Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, Nil{}), u, w), Gc.And(Re.Links.fine(ls), Re.Links.miss(ls))),
    Gc.And(Re.Recs.now(rs, cs, u, w), Gc.And(Al.Recs.right(rs, l, a, u, t, w), Gc.And(Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), Gc.And(Re.Back.fine(l, g, rs, Nil{}, cs, u), Re.Memory.fits(u)))))))

def rest.of(rest: Al.Rest.law(), +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(N.All.check(a)), up: E.Ends.up(u, w),
  mv: Moves(g, l, rs, ls, a, S.Cells{m, shown, notes, ss}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), ha: Has(g, q, a, S.Cells{m, shown, notes, ss}, u, mo), body: La.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c)) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, mo, p, k, c)):
  match mv ha:
    case Tuple{Tuple{+of, Tuple{+en, Tuple{+pa, +ho}}}, Tuple{Tuple{+kp, Tuple{+lf, +mi}}, Tuple{+rn, Tuple{rr, Tuple{ov, Tuple{ba, +mf}}}}}} Tuple{+h, Tuple{+re, Tuple{+od, Tuple{+fw, Tuple{_, Tuple{+no, +me}}}}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Ro2.Now(rs, cs, l, s, e, nx) : S.Cells}
      +mz = {S.Puts.on(Ro2.Zeros(Ro2.First(s)), m) : H.Mem()}
      +ck = N.All.check(a)
      +sz = {Rr.size.keeps(Re.Zones(g, l, cs, rs, ls, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      +st = {step(g, rs, ls, m, shown, notes, ss, l, s, e, nx, u, w, hl, ro, ws, of, en, ho, kp, lf, rn, mf, h, re, od, fw) : Re.Step(g, l, rs, ls, Nil{}, cs, c2, u, w)}
      rest(nr)(g)(q)(s0)(r)(e0)(wd)(l)(rs)(ls)(Nil{})(cs)(c2)(u)(w)(a)(w0)(mo)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(ov)(rr)(ids(a, cs, no))(ids(a, c2, no))(
        told(g, rs, m, shown, notes, ss, l, s, e, nx, u, w, sz, To.new(g, rs, S.Cells{mz, shown, notes, ss}, u, w, sz, re, recs.mem(rs, m, mz, shown, notes, ss, u, w, rn), Fz.fits.of(u, w, sz, mf))))(
        Rs.grows(g, q, rs, m, shown, notes, ss, l, s, e, nx, u, w, mo, ck, lay, of, en, hk, pa, h, rn, me))(alone(l, g, r, rs, cs, s, e, nx, u))(Rs.check(l, g, q, rs, ls, m, shown, notes, ss, s, e, nx, u, w, mo, ck, lay, of, hk, pa, h, rn, st, mi, re, up, me))(body)(reads)

# LEMMA: all that is not of the lane stays, for the cells behind the turn
def rest(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, cs: S.Cells, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
  rule: Al.Rest.law(), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(N.All.check(a)), up: E.Ends.up(u, w),
  mv: Moves(g, l, rs, ls, a, cs, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), +body: La.Body.far(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, cs, u, mo, p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, cs, u, mo, p, k, c)) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, Ro2.Now(rs, cs, l, s, e, nx), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, Ro2.Now(rs, cs, l, s, e, nx), w, mo, p, k, c)):
  match cs mv body reads:
    case S.Cells{+m, +shown, +notes, +ss} mv +body reads:
      rest.of(rule, nr, g, q, s0, r, e0, wd, l, rs, ls, m, shown, notes, ss, s, e, nx, u, w, a, w0, mo, p, k, c, hw, h0, hr, hl, ro, lay, ws, hk, up, mv, has(nr, g, q, s0, r, e0, wd, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c, body), body, reads)
