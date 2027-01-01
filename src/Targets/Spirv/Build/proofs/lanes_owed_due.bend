import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_lines.bend as Ln
import ./lanes_rest_room.bend as Rm
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_due.bend as Od

# The first lane says what it owes: the offers that somebody gets
# ==============================================================
#
# As ./lanes_rest_due.bend, for a turn of the first lane before which the lanes still have all of theirs. So the lane that gets the offer may be the first one.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mine(+id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}

# the same turn is one of the lane 1, and the lanes have the same spaces, and the buffer 0 is the same
def More(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Step(g, 1n, rs, ls, gone, cs, cs2, u, w), Gc.And(Re.Links.boards(ls), Gc.And(Sc.Buffer.same(w, u, 0), {N.Cells.lanes(cs2) == N.Cells.lanes(cs) : List<&2, S.Lane>})))

def Behind(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks()) -> Data:
  Gc.And(Gc.And(Wo.Pre(g, 0n, rs, ls, gone, cs, u, w), Re.Recs.harmless(rs, S.Tasks.owns(ts), u)), Gc.And(Re.Cells.step(N.Prog.layout(g), 0n, rs, gone, cs, cs2), Gc.And(Re.Gone.right(0n, g, gone, cs, u), Re.Recs.now(rs, cs, u, w))))

def owned(ts: Re.Tasks(), +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>, h: N.Task.in(ts, Mine(id, f, fs, i, p, es))) -> S.Yes(S.Nats.has(S.Tasks.owns(ts), id)):
  match ts h:
    case Nil{} no:
      Empty.absurd(S.Yes(S.Nats.has(S.Tasks.owns(Nil{}), id)), no)
    case Con{+x, +rest} Inl{e}:
      %Equal.sym(S.Task, x, Mine(id, f, fs, i, p, es), e) : S.Yes(S.Nats.has(S.Tasks.owns(Con{_, rest}), id))
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, S.Nats.has(S.Tasks.owns(rest), id)))
      {==}
    case Con{S.Task{None{}, _, _, _}, +rest} Inr{r}:
      owned(rest, id, f, fs, i, p, es, r)
    case Con{S.Task{Some{S.Own{+j, _, _}}, _, _, _}, +rest} Inr{r}:
      Od.or.right(Nat.is_eq(id, j), S.Nats.has(S.Tasks.owns(rest), id), owned(rest, id, f, fs, i, p, es, r))

def same.space(+cs: S.Cells, +cs2: S.Cells, +t: S.Space, +e: {N.Cells.lanes(cs2) == N.Cells.lanes(cs) : List<&2, S.Lane>}, h: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{t} : Maybe<&2, S.Space>}) -> {S.Spaces.of(N.Cells.lanes(cs2), 0n) == Some{t} : Maybe<&2, S.Space>}:
  %Equal.sym(List<&2, S.Lane>, N.Cells.lanes(cs2), N.Cells.lanes(cs), e) : {S.Spaces.of(_, 0n) == Some{t} : Maybe<&2, S.Space>}
  h

def rests(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +t: S.Space, +ei: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{t} : Maybe<&2, S.Space>}, +e: Sc.Buffer.same(w, u, 0), pr: Od.Pre(g, 1n, rs, ls, gone, cs, cs2, u, w), +a: N.Room.rests(N.Prog.nums(g), cs, u, t)) -> N.Room.rests(N.Prog.nums(g), cs2, w, t):
  match pr:
    case Tuple{Tuple{+kn, +pa}, _}:
      Rm.rests(g, 1n, rs, ls, gone, cs, cs2, u, w, 0n, t, u, w, {==}, ei, kn, pa, {==}, {==}, Ot.idle(u, w, e, N.Prog.nums(g), t, Fi.idle.in(g, cs, u, t, Rm.rests.in(cs, N.Prog.nums(g), u, t, a))), a)

def still.first(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, 1n, rs, ls, gone, cs, cs2, u, w), +v: Mm.Buffers, +y: S.View.of(u, 0n, N.Prog.two(g), v), +s: N.Lane.still(0n, v, N.Prog.two(g))) -> Od.Still(N.Prog.two(g), 0n, w):
  match st:
    case Tuple{Tuple{_, +rm}, Tuple{+kp, Tuple{_, Tuple{_, Tuple{+fi, _}}}}}:
      Od.still.of(0n, N.Prog.two(g), w, v, s, V.view(g, 1n, rs, ls, gone, cs, u, w, 0n, v, fi, rm, {==}, {==}, kp, y))

# the first lane waits
def waits.first(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: U32, +st: Re.Step(g, 1n, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +mb: Re.Links.boards(ls), +sb: Sc.Buffer.same(w, u, 0), +se: {N.Cells.lanes(cs2) == N.Cells.lanes(cs) : List<&2, S.Lane>},
  h: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, 0n, cs, u)) -> N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, 0n, cs2, w):
  match h:
    case Tuple{Tuple{+v, Tuple{+y, +s}}, Tuple{Inl{Tuple{a, b}}, d}}:
      (still.first(g, rs, ls, gone, cs, cs2, u, w, st, v, y, s), (Inl{(Ot.made(u, w, sb, N.Prog.two(g), e, a), Ot.blank(u, w, sb, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, b))}, d))
    case Tuple{Tuple{+v, Tuple{+y, +s}}, Tuple{Inr{Tuple{+t, Tuple{+ei, +r}}}, d}}:
      (still.first(g, rs, ls, gone, cs, cs2, u, w, st, v, y, s), (Inr{(t, (same.space(cs, cs2, t, se, ei), rests(g, rs, ls, gone, cs, cs2, u, w, t, ei, sb, Od.pre(g, 1n, rs, ls, gone, cs, cs2, u, w, st, re, mb), r)))}, d))

def waits.at(n: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hn: Gc.Le(1n+n, 64n), +r: U32, +hr: S.Yes(U32.is_lt(r, 2)), +e: U32, mo: More(g, rs, ls, gone, cs, cs2, u, w), hv: Od.Has(g, 0n, rs, ls, gone, cs, cs2, u, w, r), h: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, n, cs, u)) -> N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, n, cs2, w):
  match n hn mo hv h:
    case 0n _ Tuple{+st, Tuple{+mb, Tuple{+sb, +se}}} Tuple{_, Tuple{+re, _}} h:
      waits.first(g, rs, ls, gone, cs, cs2, u, w, N.Other(r), e, st, re, mb, sb, se, h)
    case 1n+(+i) +hn _ +hv h:
      Od.waits.at(1n+i, g, 0n, rs, ls, gone, cs, cs2, u, w, {==}, hn, r, hr, e, hv, h)

def due(t: S.Task, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +hw: Gc.Le(wd, 64n), +be: Behind(g, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +mo: More(g, rs, ls, gone, cs, cs2, u, w), +hv: Od.Has(g, 0n, rs, ls, gone, cs, cs2, u, w, r), i: N.Task.in(ts, t), h: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs, u, t)) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs2, w, t):
  match t be h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+n}, +p, +es} Tuple{Tuple{+st, +ha}, Tuple{+cst, Tuple{+gr, +rn}}} Tuple{Tuple{Tuple{+h0, +h1}, wa}, Tuple{c, Tuple{rec, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+hk, Tuple{sh, Tuple{Tuple{+len, wi}, Tuple{+tk, sl}}}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +hx = {K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (((h0, h1), waits.at(n, g, rs, ls, gone, cs, cs2, u, w, K.le.trans(1n+n, wd, 64n, h1, hw), r, hr, e, mo, hv, wa)), (c, (Rd.at(g, 0n, rs, gone, cs, cs2, u, w, S.Tasks.owns(ts), id, S.Offer.frame(f), fs, owned(ts, id, f, fs, n, p, es, i), ha, cst, gr, rn, rec),
        (xs, (j, (k, (hk, (Bo.shown(xs, g, 0n, rs, ls, gone, cs, u, w, 0n, b, e, hx, st, sh), (Ln.wide(xs, g, 0n, rs, ls, gone, cs, u, w, N.Other(r), wd, Ln.other(r, hr), st, (len, wi)), (tk, Bo.place(b, 1n+k, g, 0n, rs, ls, gone, cs, u, w, j, S.Bytes(id), K.le.trans(1n+j, List.length(&2, U32, xs), 64n, Bo.offer.lane(xs, n, j, k, tk), hx), hk, st, sl)))))))))))
    case S.Task{None{}, _, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ no:
      no

def takers(n: Nat, +k: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +xs: List<&2, U32>, +hw: Gc.Le(wd, 64n), +be: Behind(g, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +mo: More(g, rs, ls, gone, cs, cs2, u, w), +hv: Od.Has(g, 0n, rs, ls, gone, cs, cs2, u, w, r), h: N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs, u, xs, ts)) -> N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs2, w, xs, ts):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Inl{a}, c}:
      (Inl{a}, takers(p, 1n+k, g, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, hw, be, hr, mo, hv, c))
    case 1n+p Tuple{Inr{Inl{a}}, c}:
      (Inr{Inl{a}}, takers(p, 1n+k, g, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, hw, be, hr, mo, hv, c))
    case 1n+p Tuple{Inr{Inr{Tuple{+t, Tuple{+i, Tuple{a, d}}}}}, c}:
      (Inr{Inr{(t, (i, (a, due(t, g, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, hw, be, hr, mo, hv, i, d))))}}, takers(p, 1n+k, g, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, hw, be, hr, mo, hv, c))

def deal.of(+g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +hw: Gc.Le(wd, 64n), +be: Behind(g, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +mo: More(g, rs, ls, gone, cs, cs2, u, w), +hv: Od.Has(g, 0n, rs, ls, gone, cs, cs2, u, w, r), +st: Wo.Pre(g, 0n, rs, ls, gone, cs, u, w), h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+c, d}}}:
      +hx = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(wd, w0), c) : Gc.Le(_, 64n); K.le.trans(Nat.min(wd, w0), wd, 64n, Mx.min.l(wd, w0), hw)) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (Bo.shown(xs, g, 0n, rs, ls, gone, cs, u, w, 0n, U32.is_eq(N.Other(r), 1), e, hx, st, a), (c, takers(Nat.sub(wd, o), o, g, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, hw, be, hr, mo, hv, d))))
