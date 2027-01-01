import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/limits.bend as Lt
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
import ./lanes_areas.bend as Ar
import ./lanes_goes.bend as Go
import ./lanes_goes_skips.bend as Gs
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_ground_memory.bend as Mg
import ./lanes_memory.bend as Em
import ./lanes_enter_step.bend as Es
import ./lanes_enter_first.bend as Ef
import ./lanes_first_step.bend as Fz
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Ahe
import ./lanes_rest_all.bend as Al
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_held.bend as He
import ./lanes_rest_memory.bend as Rm
import ./lanes_rest_told_only.bend as To
import ./lanes_room.bend as Ro2

# THE STATE BEHIND A LANE WHOSE SPACE MOVED IN THE CALL
# =====================================================
#
# What Rest.law of ./lanes_rest_all.bend asks, for the cells Now of ./lanes_room.bend: the step, the pages, the limits, and for the first lane the clause on the checkpoint.

def Lanes() -> Data:
  List<&2, S.Lane>

def Some.call(+ck: Maybe<&2, Ss.Call>) -> Data:
  Hp.Ex(Ss.Call, c => {ck == Some{c} : Maybe<&2, Ss.Call>})

# The writes
# ----------

def in.sub(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, +l: Gc.Le(a, b), +r: Gc.Le(Nat.add(k, b), Nat.add(n, a)), h: S.In(ps, a, n)) -> S.In(ps, b, k):
  match ps h:
    case Nil{} e:
      Empty.absurd(S.In(Nil{}, b, k), e)
    case Con{Gc.Spot{+x, +j}, _} Inl{Tuple{c, d}}:
      Inl{(K.le.trans(x, a, b, c, l), K.le.trans(Nat.add(k, b), Nat.add(n, a), Nat.add(j, x), r, d))}
    case Con{Gc.Spot{_, _}, rest} Inr{t}:
      Inr{in.sub(rest, a, n, b, k, l, r, t)}

def six.of(w: Nat, +id: Nat, h: Gc.Le(1n+w, 6n)) -> Gc.Le(1n+Nat.add(w, id), Nat.add(6n, id)):
  match w h:
    case 0n _:
      K.le.right(5n, id)
    case 1n _:
      K.le.right(4n, id)
    case 2n _:
      K.le.right(3n, id)
    case 3n _:
      K.le.right(2n, id)
    case 4n _:
      K.le.right(1n, id)
    case 5n _:
      K.le.refl(id)
    case 6n+k h:
      K.ff(Gc.Le(1n+Nat.add(6n+k, id), Nat.add(6n, id)), h)

# the records are notes
def recs.in(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, r: Re.Recs.now(rs, cs, u, w)) -> S.Puts.in(To.Puts(rs), N.Cells.notes(cs)):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{Tuple{x, k}, Tuple{_, t}}:
      +j = U32.to_nat(U32.shrn(i, 1n))
      (in.sub(N.Cells.notes(cs), id, 6n, Nat.add(j, id), 1n, K.le.right(j, id), six.of(j, id, Pl.half.six(i, k)), Ar.has.in(N.Cells.notes(cs), id, 6n, x)), recs.in(rest, cs, u, w, t))

def lane.in(l: Nat, +y: Rt.Layout, +s: S.Space, +vs: List<&2, S.Put>, h: S.Puts.in(vs, S.Space.spans(y, s))) -> S.Puts.in(vs, S.Lane.spans(l, y, s)):
  match l:
    case 0n:
      To.puts.more(vs, Gc.Spot{Nt.Flat.at(), 1n}, S.Space.spans(y, s), h)
    case 1n+_:
      h

def wrote(+y: Rt.Layout, +rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: H.Mem(), +l: Nat, +s: S.Space, r: Re.Recs.now(rs, cs, u, w)) -> S.Wrote(m, S.Puts.on(To.Puts(rs), S.Puts.on(Ro2.Zeros(Ro2.First(s)), m)), Tu.Own(y, l, s, N.Cells.notes(cs), 0n)):
  +zs = {Ro2.Zeros(Ro2.First(s)) : List<&2, S.Put>}
  +ns = {N.Cells.notes(cs) : H.Spots()}
  +os = {S.Lane.spans(l, y, s) : H.Spots()}
  +o0 = {[Gc.Spot{Ap.Space.old(s), 0n}] : H.Spots()}
  (List.append(&2, S.Put, zs, To.Puts(rs)), (Equal.sym(H.Mem(), S.Puts.on(List.append(&2, S.Put, zs, To.Puts(rs)), m), S.Puts.on(To.Puts(rs), S.Puts.on(zs, m)), Ap.puts.app(zs, To.Puts(rs), m)),
    Ap.puts.in.app(zs, To.Puts(rs), Tu.Own(y, l, s, ns, 0n), Es.puts.wide(zs, o0, os, ns, lane.in(l, y, s, zs, Ro2.zeros.in(y, s))), To.puts.left(o0, To.Puts(rs), Ap.app(os, ns), To.puts.left(os, To.Puts(rs), ns, recs.in(rs, cs, u, w, r))))))

# The registers
# -------------

def grown.same(s: S.Space, +e: Nat, +nx: Nt.Wd) -> Go.Same(s, Ro2.Grown(s, e, nx)):
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      ({==}, ({==}, ({==}, {==})))

def regs.go(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Gc.Regs, +r2: Gc.Regs, h: Some.call(ck), p: Mg.Paged(y, r2)) -> Go.Regs.go(y, q, ck, l, r, r2):
  match h:
    case Tuple{+c, k}:
      Inr{(p, Inr{(%Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, k) : Em.First(q, _, r2); Unit{})})}

def spares.some(+y: Rt.Layout, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +m2: H.Mem(), h: Some.call(ck)) -> Tu.Spares(ck, y, m, m2):
  match h:
    case Tuple{+c, k}:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, k) : Tu.Spares(_, y, m, m2)
      Unit{}

# LEMMA: the clause on the memory, for the cells behind the turn. u and w: the buffers around the records of the lane, bs: any
def memory(+g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +lay: Gc.Layout.fine(N.Prog.layout(g)), +of: Ap.Of(ss, l, s), +hk: Some.call(ck),
  pa: Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), now: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, bs, mo, ck)) -> N.Memory.now(g, q, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), bs, mo, ck):
  +y = N.Prog.layout(g)
  +s2 = Ro2.Grown(s, e, nx)
  Go.called(g, q, l, m, shown, notes, ss, S.Puts.on(To.Puts(rs), S.Puts.on(Ro2.Zeros(Ro2.First(s)), m)), notes, s, s2, 0n, bs, bs, mo, ck, lay, h, of, grown.same(s, e, nx), regs.go(y, q, ck, l, Go.Space.regs(s), Go.Space.regs(s2), hk, pa),
    wrote(y, rs, S.Cells{m, shown, notes, ss}, u, w, m, l, s, r), Go.had.refl(notes), spares.some(y, ck, m, S.Puts.on(To.Puts(rs), S.Puts.on(Ro2.Zeros(Ro2.First(s)), m)), hk), Gs.links.refl(Tu.Marks(), bs, N.Prog.two(g)), Gs.quiet.refl(y, notes, ss, bs), now)

# The pages
# ---------

def cover.more(ps: H.Spots(), +x: Gc.Spot, +qs: H.Spots(), h: P.Cover(ps, qs)) -> P.Cover(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Gc.Spot{+b, +j} Tuple{i, t}:
      (Inr{i}, cover.more(rest, Gc.Spot{b, j}, qs, t))

def cover.app(ps: H.Spots(), +qs: H.Spots()) -> P.Cover(ps, List.append(&2, Gc.Spot, ps, qs)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Sh.in.first(a, n, List.append(&2, Gc.Spot, rest, qs)), cover.more(rest, Gc.Spot{a, n}, List.append(&2, Gc.Spot, rest, qs), cover.app(rest, qs)))

def own.same(+ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +s2: S.Space, of: Ap.Of(ss, l, s), +e: {S.Space.spans(y, s2) == S.Space.spans(y, s) : H.Spots()}) -> {Re.Own.spans(P.Lanes.put(ss, l, s2), l, y) == Re.Own.spans(ss, l, y) : H.Spots()}:
  Equal.trans(H.Spots(), Re.Own.spans(P.Lanes.put(ss, l, s2), l, y), Ap.app(S.Space.spans(y, s2), Nil{}), Re.Own.spans(ss, l, y), Es.own(P.Lanes.put(ss, l, s2), y, l, s2, Ef.of(ss, l, s2)),
    (%Equal.sym(H.Spots(), S.Space.spans(y, s2), S.Space.spans(y, s), e) : {Ap.app(_, Nil{}) == Re.Own.spans(ss, l, y) : H.Spots()}; Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es.own(ss, y, l, s, of))))

def end.same(+j: Nat, +s: S.Space, +e: Nat, h: Ro2.Ends(1n+j, s, e)) -> {e == N.Space.last(s) : Nat}:
  match h:
    case Inl{q}:
      q
    case Inr{Tuple{z, _}}:
      K.zero.succ({e == N.Space.last(s) : Nat}, j, Equal.sym(Nat, 1n+j, 0n, z))

def grows.lane(l: Nat, +g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +ck: Maybe<&2, Ss.Call>, of: Ap.Of(ss, l, s), en: Ro2.Ends(l, s, e), hk: Some.call(ck)) -> Ro.Grows.lane(l, g, q, Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), ck):
  match l of en:
    case 0n _ _:
      Unit{}
    case 1n++j of en:
      +y = N.Prog.layout(g)
      +s2 = Ro2.Grown(s, e, nx)
      +os = {Re.Own.spans(ss, 1n+j, y) : H.Spots()}
      +oe = {own.same(ss, y, 1n+j, s, s2, of, Ro2.spans.grown(y, s, e, nx, end.same(j, s, e, en))) : {Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y) == os : H.Spots()}}
      (hk, ((%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y), os, oe) : P.Cover(_, List.append(&2, Gc.Spot, os, Nil{})); cover.app(os, Nil{})),
        ((%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 1n+j, s2), 1n+j, y), os, oe) : P.Cover(Re.Places.rest(_), List.append(&2, Gc.Spot, Re.Places.rest(os), Nil{})); cover.app(Re.Places.rest(os), Nil{})), Unit{})))

def pages.of(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: N.Memory.now(g, q, cs, v, mo, ck)) -> Gc.And(N.Spaces.pages(N.Cells.lanes(cs), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(cs), N.Prog.layout(g), q, ck)):
  match h:
    case Tuple{_, p}:
      p

def check.of(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: N.Memory.now(g, q, cs, v, mo, ck)) -> N.Check.now(g, q, cs, v, mo, ck):
  match h:
    case Tuple{c, _}:
      c

# LEMMA
def grows(+g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +lay: Gc.Layout.fine(N.Prog.layout(g)), +of: Ap.Of(ss, l, s), en: Ro2.Ends(l, s, e), +hk: Some.call(ck),
  pa: Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), now: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, u, mo, ck)) ->
    Ro.Grows(l, g, q, Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), ck):
  Inr{(pages.of(g, q, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), u, mo, ck, memory(g, q, rs, m, shown, notes, ss, l, s, e, nx, u, w, u, mo, ck, lay, of, hk, pa, h, r, now)), grows.lane(l, g, q, rs, m, shown, notes, ss, s, e, nx, ck, of, en, hk))}

# The buffers of the first lane
# -----------------------------

# as moved of ./lanes_rest_memory.bend, for any lane: the cells stay, and the memory of the first lane gets no shorter
def moved(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +q: Ss.Fix, +mo: U32, +c: Ss.Call, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c}):
  match h:
    case Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{rm, to}}}}}}}:
      +cs = {S.Cells{m, shown, ns, ss} : S.Cells}
      +hd = E.held(g, q, m, shown, ns, ss, u, c, b, a)
      +li = {Rm.sames(E.Marks(), g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), Rm.held.somes(g, q, m, u, c, b, hd)) : E.Links.same(E.Marks(), u, w, N.Prog.two(g))}
      (b, (E.check(g, q, m, shown, ns, ss, w, c, b, E.stays(g, q, m, m, u, w, c, b, Nil{}, li, up, Unit{}, Unit{}, (Nil{}, ({==}, Unit{})), hd)),
        (k, ((n, (Wo.first(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)), (Wo.first(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Rm.rests.link(ss, g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, mo, Some{c}, b, rs1), (Rm.room.link(ss, g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, c, b, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, to, Tu.link.top(u, w, N.Prog.two(g), li), Rm.region.of(g, l, rs, ls, Nil{}, m, shown, ns, ss, cs2, u, w, c, b, mo, Rm.step.last(g, l, rs, ls, Nil{}, m, shown, ns, ss, cs2, u, w, st), Tu.held.old(g, q, m, u, c, b, hd), Inr{lo}, He.known(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, re), k), {==}))))))))

def moved.now(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, hk: Some.call(ck), +h: N.Memory.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Memory.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match hk:
    case Tuple{+c, +k}:
      +cs = {S.Cells{m, shown, ns, ss} : S.Cells}
      ((%Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, k) : N.Check.now(g, q, cs, w, mo, _); moved(g, l, rs, ls, m, shown, ns, ss, cs2, u, w, st, mi, re, up, lo, q, mo, c, (%k : N.Check.now(g, q, cs, u, mo, _); check.of(g, q, cs, u, mo, ck, h)))), pages.of(g, q, cs, u, mo, ck, h))

# LEMMA: the clause on the checkpoint, when the first lane has the turn. up: its memory got no shorter
def check(l: Nat, +g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +lay: Gc.Layout.fine(N.Prog.layout(g)), +of: Ap.Of(ss, l, s), +hk: Some.call(ck),
  pa: Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), +h: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), r: Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), +st: Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), u, w), +mi: Re.Links.miss(ls),
  +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), up: E.Ends.up(u, w), now: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, u, mo, ck)) -> Ro.Check.right(l, g, q, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, mo, ck):
  match l of st:
    case 0n +of +st:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Ro2.Now(rs, cs, 0n, s, e, nx) : S.Cells}
      check.of(g, q, c2, w, mo, ck, memory(g, q, rs, m, shown, notes, ss, 0n, s, e, nx, u, w, w, mo, ck, lay, of, hk, pa, h, r, moved.now(g, 0n, rs, ls, m, shown, notes, ss, c2, u, w, st, mi, re, up, Ahe.above(N.Prog.layout(g), lay), q, mo, ck, hk, now)))
    case 1n+_ _ _:
      Unit{}
