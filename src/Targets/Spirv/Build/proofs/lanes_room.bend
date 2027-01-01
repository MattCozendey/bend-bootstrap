import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/limits.bend as Lt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_now.bend as N
import ./lanes_watch.bend as Wa
import ./lanes_goes.bend as Go
import ./lanes_ground_memory.bend as Mg
import ./lanes_enter_step.bend as Es
import ./lanes_enter_first.bend as Ef
import ./lanes_rest.bend as Re
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_told_only.bend as To
import ./lanes_stands_piece.bend as Pi

# THE ROOM: a lane that fails in the middle of a call still has a space without a task
# ====================================================================================
#
# In a call the registers of a lane move against the space that the state says. Of what Clean of ../../Machine/group.bend reads (N.Space.idle), only two move: where a result goes (next), and for the first lane the end of its memory,
# which only grows (Grow.by of ../../../../Compiler/Runtime/impl.bend). The old space of the first lane is behind all that is shown, all notes and all other spaces (S.Cells.last), so what it grew by is free.
# Room.law is a named premise: an invariant of the walk N.Since. From it, a lane that fails says its space again (rests), and this is a step of the cells (step, grown.fine).

def Lanes() -> Data:
  List<&2, S.Lane>

# The space
# ---------

# the space s with the end e, and the next result at nx
def Grown(s: S.Space, +e: Nat, +nx: Nt.Wd) -> S.Space:
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +r, +from, +to, +top, +full, _, _}, +lay}:
      S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, e, nx}, lay}

def Ends(+l: Nat, +s: S.Space, +e: Nat) -> Data:
  Gc.Alt({e == N.Space.last(s) : Nat}, Gc.And({l == 0n : Nat}, Gc.Le(N.Space.last(s), e)))

# the memory has the word before e
def Holds(+v: Mm.Buffers, +e: Nat) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(e, U32.to_nat(U32.shrn(n, 1n)))))

# the two words of its watched frames that count are numbers
def Counts(+n: Lr.Nums, +v: Mm.Buffers, +s: S.Space) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, x => Gc.And(Ls.Has(n, Nt.Wd.num{a}, v, 1, Nat.sub(S.Space.watch(s, 0n), 1n)), Ls.Has(n, Nt.Wd.num{x}, v, 1, S.Space.watch(s, 958n)))))

# what only the first lane has
def First.has(l: Nat, C: Data) -> Data:
  match l:
    case 0n:
      C
    case 1n+_:
      Unit

# v is the view of the lane l, whose space the state says as s. The end of a helper does not move, so its pages are those of the state
def Moved(+g: N.Prog, +l: Nat, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, e => Hp.Ex(Nt.Wd, nx => Gc.And(Gc.And(Ends(l, s, e), Gc.And(First.has(l, Mg.Paged(N.Prog.layout(g), Go.Space.regs(Grown(s, e, nx)))), Holds(v, e))), Gc.And(N.Space.idle(N.Prog.nums(g), v, Grown(s, e, nx)), Counts(N.Prog.nums(g), v, s)))))

# LAW, open: an invariant of the walk of a call (N.Since). The lane works for an offer: no other lane gives work back. What the state says of the memory is for the first lane: in the turn of a helper the first lane can have begun the next epoch
def Room.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+i: Maybe<&2, N.Far> -> @+l: Nat -> @+o: S.Own -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+cs: S.Cells -> @+s: S.Space -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> ->
    S.Cells.fine(N.Prog.layout(g), cs) -> N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)) -> N.Cells.real(N.Prog.layout(g), bs, cs) -> First.has(l, N.Memory.now(g, q, cs, bs, mo, ck)) -> S.View.of(bs, l, N.Prog.two(g), v) -> Ap.Of(N.Cells.lanes(cs), l, s) -> N.Lane.goes.far(i, g, l, Some{o}, c, es, cs, s, v) -> Moved(g, l, s, v)

# The cells
# ---------

def fit.up(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, le: Gc.Le(N.Space.last(s), e), h: S.Space.fit(y, s)) -> S.Space.fit(y, Grown(s, e, nx)):
  match s le h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} le Tuple{b, Inl{(a, (c, (d, (f, g))))}}:
      (b, Inl{(a, (c, (d, (f, K.le.trans(top, end, e, g, le)))))})
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} +le Tuple{b, Inr{(a, (c, (d, (f, (g, (i, (j, z)))))))}}:
      (b, Inr{(a, (c, (d, (f, (g, (i, (K.le.trans(Nat.add(Rt.Layout.spare(y), l), end, e, j, le), K.le.trans(top, end, e, z, le))))))))})

def order.up(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, h: Es.Order(y, s)) -> Es.Order(y, Grown(s, e, nx)):
  match s h:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} h:
      h

def ends.up(+l: Nat, +s: S.Space, +e: Nat, h: Ends(l, s, e)) -> Gc.Le(N.Space.last(s), e):
  match h:
    case Inl{+q}:
      %Equal.sym(Nat, e, N.Space.last(s), q) : Gc.Le(N.Space.last(s), _)
      K.le.refl(N.Space.last(s))
    case Inr{Tuple{_, le}}:
      le

# the nursery does not start behind its end
def begins(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, lay: S.Lay, h: S.Space.fit(y, S.Space{start, lim, base, old, r, lay})) -> Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)):
  match r lay h:
    case Gc.Regs{+hp, +l, _, _, _, _, _, _} S.Lay{+new, _} Tuple{_, Inl{(_, (c, (d, _)))}}:
      K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Ap.fit.le(new, start, hp, c), d)
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{_, Inr{(_, (c, _))}}:
      c

def Three(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +j: Nat) -> H.Spots():
  [Sh.Watch(base), Sh.Sub(start, Sh.Near(y, lim)), Gc.Spot{old, j}]

def watch.end(+base: Nat, +lo: Gc.Le(S.Watch.words(), base)) -> Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base):
  %Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, K.le.sub(S.Watch.words(), base, lo)) : Gc.Le(_, base)
  K.le.refl(base)

def three.are(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +j: Nat, +lo: Gc.Le(S.Watch.words(), base), +bs: Gc.Le(base, start), +sn: Gc.Le(start, Sh.Near(y, lim)), +no: Gc.Le(Sh.Near(y, lim), old)) -> P.Are(Three(y, start, lim, base, old, j)):
  +we = {Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())) : Nat}
  +w = watch.end(base, lo)
  ((Inl{K.le.trans(we, base, start, w, bs)}, (Inl{K.le.trans(we, base, old, w, K.le.trans(base, start, old, bs, K.le.trans(start, Sh.Near(y, lim), old, sn, no)))}, Unit{})),
    ((Inl{K.le.trans(Nat.add(Nat.sub(Sh.Near(y, lim), start), start), Sh.Near(y, lim), old, Sh.sub.end(start, Sh.Near(y, lim), sn), no)}, Unit{}), (Unit{}, Unit{})))

def cover.self(+a: Nat, +i: Nat, +b: Nat, +j: Nat, +c: Nat, +k: Nat) -> P.Cover([Gc.Spot{a, i}, Gc.Spot{b, j}, Gc.Spot{c, k}], [Gc.Spot{a, i}, Gc.Spot{b, j}, Gc.Spot{c, k}]):
  (Sh.in.first(a, i, [Gc.Spot{b, j}, Gc.Spot{c, k}]), (Sh.in.second(a, i, b, j, [Gc.Spot{c, k}]), (Sh.in.third(a, i, b, j, c, k), Unit{})))

# the first lane is the first one of the list
def Behind(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +rest: Lanes(), +a: Nat) -> Data:
  Gc.And(S.Spots.below(shown, a), Gc.And(S.Spots.below(notes, a), S.Spots.below(S.Spaces.spans(rest, y), a)))

def Led(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space) -> Data:
  Hp.Ex(Lanes(), r => Gc.And({ss == Con{S.Lane{0n, s}, r} : Lanes()}, Behind(y, shown, notes, r, Ap.Space.old(s))))

def led.at(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +s0: S.Space, +s: S.Space, +rest: Lanes(), +e: {s0 == s : S.Space}, h: Behind(y, shown, notes, rest, Ap.Space.old(s0))) -> Led(y, shown, notes, Con{S.Lane{0n, s0}, rest}, s):
  %e : Led(y, shown, notes, Con{S.Lane{0n, s0}, rest}, _)
  (rest, ({==}, h))

def led(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: Lanes(), +s: S.Space, e: Ap.Of(ss, 0n, s), h: S.Cells.last(y, shown, notes, ss)) -> Led(y, shown, notes, ss, s):
  match ss h:
    case Nil{} h:
      Empty.absurd(Led(y, shown, notes, Nil{}, s), h)
    case Con{S.Lane{0n, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} Tuple{_, h}:
      led.at(y, shown, notes, S.Space{start, lim, base, old, r, lay}, s, rest, K.some.inj(S.Space, S.Space{start, lim, base, old, r, lay}, s, e), h)
    case Con{S.Lane{1n++p, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} Tuple{z, _}:
      K.zero.succ(Led(y, shown, notes, Con{S.Lane{1n+p, S.Space{start, lim, base, old, r, lay}}, rest}, s), p, Equal.sym(Nat, 1n+p, 0n, z))

# The end stays
# -------------

def spans.grown(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, q: {e == N.Space.last(s) : Nat}) -> {S.Space.spans(y, Grown(s, e, nx)) == S.Space.spans(y, s) : H.Spots()}:
  match s q:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, _}, _} +q:
      %Equal.sym(Nat, e, end, q) : {[Sh.Watch(base), Sh.Sub(start, Sh.Near(y, lim)), Gc.Spot{old, Nat.sub(_, old)}] == [Sh.Watch(base), Sh.Sub(start, Sh.Near(y, lim)), Gc.Spot{old, Nat.sub(end, old)}] : H.Spots()}
      {==}

def spans.if(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: Lanes(), +y: Rt.Layout, e: Ap.Next(rest, l, s0, s, b), +q: {S.Space.spans(y, s2) == S.Space.spans(y, s) : H.Spots()}, ih: Ap.Of(rest, l, s) -> {S.Spaces.spans(P.Lanes.put(rest, l, s2), y) == S.Spaces.spans(rest, y) : H.Spots()}) ->
  {S.Spaces.spans(Bool.pick(Lanes(), b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}), y) == S.Spaces.spans(Con{S.Lane{k, s0}, rest}, y) : H.Spots()}:
  match b e:
    case True{} e:
      %Equal.sym(S.Space, s0, s, K.some.inj(S.Space, s0, s, e)) : {S.Spaces.spans(Con{S.Lane{l, s2}, rest}, y) == S.Spaces.spans(Con{S.Lane{k, _}, rest}, y) : H.Spots()}
      %q : {List.append(&2, Gc.Spot, S.Space.spans(y, s2), S.Spaces.spans(rest, y)) == List.append(&2, Gc.Spot, _, S.Spaces.spans(rest, y)) : H.Spots()}
      {==}
    case False{} e:
      %Equal.sym(H.Spots(), S.Spaces.spans(P.Lanes.put(rest, l, s2), y), S.Spaces.spans(rest, y), ih(e)) : {List.append(&2, Gc.Spot, S.Space.spans(y, s0), _) == S.Spaces.spans(Con{S.Lane{k, s0}, rest}, y) : H.Spots()}
      {==}

def spans.put(ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +y: Rt.Layout, e: Ap.Of(ss, l, s), +q: {S.Space.spans(y, s2) == S.Space.spans(y, s) : H.Spots()}) -> {S.Spaces.spans(P.Lanes.put(ss, l, s2), y) == S.Spaces.spans(ss, y) : H.Spots()}:
  match ss:
    case Nil{}:
      K.none.some(S.Space, {S.Spaces.spans([S.Lane{l, s2}], y) == Nil{} : H.Spots()}, s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      spans.if(Nat.is_eq(k, l), k, l, s0, s, s2, rest, y, e, q, g => spans.put(rest, l, s, s2, y, g, q))

def last.first(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +rest: Lanes(), s: S.Space, +e: Nat, +nx: Nt.Wd, h: Behind(y, shown, notes, rest, Ap.Space.old(s))) -> S.Cells.last(y, shown, notes, Con{S.Lane{0n, Grown(s, e, nx)}, rest}):
  match s h:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} h:
      ({==}, h)

def last.led(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, h: Led(y, shown, notes, ss, s)) -> S.Cells.last(y, shown, notes, P.Lanes.put(ss, 0n, Grown(s, e, nx))):
  match h:
    case Tuple{+r, Tuple{q, be}}:
      %Equal.sym(Lanes(), ss, Con{S.Lane{0n, s}, r}, q) : S.Cells.last(y, shown, notes, P.Lanes.put(_, 0n, Grown(s, e, nx)))
      last.first(y, shown, notes, r, s, e, nx, be)

def last.other(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: Lanes(), +j: Nat, +s: S.Space, +s2: S.Space, of: Ap.Of(ss, 1n+j, s), +q: {S.Space.spans(y, s2) == S.Space.spans(y, s) : H.Spots()}, h: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, shown, notes, P.Lanes.put(ss, 1n+j, s2)):
  match ss of h:
    case Nil{} _ h:
      Empty.absurd(S.Cells.last(y, shown, notes, P.Lanes.put(Nil{}, 1n+j, s2)), h)
    case Con{S.Lane{0n, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} of Tuple{z, Tuple{a, Tuple{b, c}}}:
      (z, (a, (b, (%Equal.sym(H.Spots(), S.Spaces.spans(P.Lanes.put(rest, 1n+j, s2), y), S.Spaces.spans(rest, y), spans.put(rest, 1n+j, s, s2, y, of, q)) : S.Spots.below(_, old); c))))
    case Con{S.Lane{1n++p, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} _ Tuple{z, _}:
      K.zero.succ(S.Cells.last(y, shown, notes, P.Lanes.put(Con{S.Lane{1n+p, S.Space{start, lim, base, old, r, lay}}, rest}, 1n+j, s2)), p, Equal.sym(Nat, 1n+p, 0n, z))

def last.same(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, of: Ap.Of(ss, l, s), +q: {e == N.Space.last(s) : Nat}, h: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Grown(s, e, nx))):
  match l of:
    case 0n of:
      last.led(y, shown, notes, ss, s, e, nx, led(y, shown, notes, ss, s, of, h))
    case 1n++j of:
      last.other(y, shown, notes, ss, j, s, Grown(s, e, nx), of, spans.grown(y, s, e, nx, q), h)

def fine.same(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +of: Ap.Of(ss, l, s), +q: {e == N.Space.last(s) : Nat}, +fit: S.Space.fit(y, s), h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, Grown(s, e, nx))}):
  match h:
    case Tuple{f, Tuple{la, are}}:
      +s2 = Grown(s, e, nx)
      (P.put.fit(ss, l, y, s2, fit.up(y, s, e, nx, ends.up(l, s, e, Inl{q}), fit), f), (last.same(y, shown, notes, ss, l, s, e, nx, of, q, la),
        (%Equal.sym(H.Spots(), S.Spaces.spans(P.Lanes.put(ss, l, s2), y), S.Spaces.spans(ss, y), spans.put(ss, l, s, s2, y, of, spans.grown(y, s, e, nx, q))) : S.Yes(S.Spots.are_apart(Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, _))})); are)))

# The memory of the first lane grew
# ---------------------------------

def below.of(ps: H.Spots(), +a: Nat, h: S.Spots.below(ps, a)) -> Fr.Below(ps, a):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +n}, rest} Tuple{x, t}:
      ((%K.add.comm(b, n) : Gc.Le(_, a); x), below.of(rest, a, t))

def last.of(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +rest: Lanes(), +s: S.Space, +a: Nat, h: Behind(y, shown, notes, rest, a)) -> Fr.Last(y, shown, notes, Con{S.Lane{0n, s}, rest}, 0n, a):
  match h:
    case Tuple{x, Tuple{z, c}}:
      (below.of(shown, a, x), (below.of(notes, a, z), below.of(S.Spaces.spans(rest, y), a, c)))

def free.first(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +w: Gc.Spot, +x: Gc.Spot, +z: Gc.Spot, h: Gc.And(Fr.F(w, y, shown, notes, ss, 0n), Gc.And(Fr.F(x, y, shown, notes, ss, 0n), Unit)), g: Fr.F(z, y, shown, notes, ss, 0n)) -> P.Free([w, x, z], y, shown, notes, ss, 0n):
  match h:
    case Tuple{a, Tuple{b, _}}:
      Fr.free.con(w, [x, z], y, shown, notes, ss, 0n, a, Fr.free.con(x, [z], y, shown, notes, ss, 0n, b, g))

def two.of(-A: Data, -B: Data, -C: Data, h: Gc.And(A, Gc.And(B, C))) -> Gc.And(A, Gc.And(B, Unit)):
  match h:
    case Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

def fine.at(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +lay: S.Lay, +e: Nat, +nx: Nt.Wd, +le: Gc.Le(end, e), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)),
  +lb: Gc.Le(Rt.Layout.start(y), base), +bs: Gc.Le(base, start), +sn: Gc.Le(start, Sh.Near(y, lim)), +no: Gc.Le(Sh.Near(y, lim), old), +be: Behind(y, shown, notes, rest, old), +fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, lay}),
  +h: S.Cells.fine(y, S.Cells{m, shown, notes, Con{S.Lane{0n, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, lay}}, rest}})) ->
    S.Cells.fine(y, S.Cells{m2, shown, notes, Con{S.Lane{0n, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, e, nx}, lay}}, rest}}):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, lay} : S.Space}
  +s2 = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, e, nx}, lay} : S.Space}
  +ss = {Con{S.Lane{0n, s}, rest} : Lanes()}
  +j = Nat.sub(e, old)
  +w = Sh.Watch(base)
  +x = Sh.Sub(start, Sh.Near(y, lim))
  +wb = K.le.trans(S.Watch.words(), Rt.Layout.start(y), base, ws, lb)
  +w4 = {K.le.trans(4n, S.Watch.words(), old, {==}, K.le.trans(S.Watch.words(), base, old, wb, K.le.trans(base, start, old, bs, K.le.trans(start, Sh.Near(y, lim), old, sn, no)))) : Gc.Le(4n, old)}
  +own = Fr.free.three(w, x, Gc.Spot{old, Nat.sub(end, old)}, y, shown, notes, ss, 0n, P.free.own(y, m, shown, notes, ss, 0n, s, {==}, h))
  P.change(y, m2, shown, notes, ss, 0n, s2, Nil{}, Nil{}, Three(y, start, lim, base, old, j), Sh.fits(y, m, shown, notes, ss, h), P.world(y, m, shown, notes, ss, 0n, h),
    free.first(y, shown, notes, ss, w, x, Gc.Spot{old, j}, two.of(Fr.F(w, y, shown, notes, ss, 0n), Fr.F(x, y, shown, notes, ss, 0n), Fr.F(Gc.Spot{old, Nat.sub(end, old)}, y, shown, notes, ss, 0n), own), Fr.last.free(y, shown, notes, ss, 0n, old, j, last.of(y, shown, notes, rest, s, old, be), w4)),
    Unit{}, Unit{}, cover.self(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Sh.Near(y, lim), start), old, j), three.are(y, start, lim, base, old, j, wb, bs, sn, no), fit.up(y, s, e, nx, le, fit), ({==}, be))

def low.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, r: Gc.Regs, lay: S.Lay, h: S.Space.fit(y, S.Space{start, lim, base, old, r, lay})) -> Gc.Le(Rt.Layout.start(y), base):
  match r lay h:
    case Gc.Regs{_, _, _, _, _, _, _, _} S.Lay{_, _} Tuple{a, _}:
      a

def fine.head(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +rest: Lanes(), s: S.Space, +e: Nat, +nx: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +le: Gc.Le(N.Space.last(s), e), +fit: S.Space.fit(y, s), od: Es.Order(y, s), +be: Behind(y, shown, notes, rest, Ap.Space.old(s)), +h: S.Cells.fine(y, S.Cells{m, shown, notes, Con{S.Lane{0n, s}, rest}})) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, Con{S.Lane{0n, Grown(s, e, nx)}, rest}}):
  match s le fit od be h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +r, +from, +to, +top, +full, +end, +next}, +lay} +le +fit Tuple{+bs, +no} +be +h:
      +rs = {Gc.Regs{hp, r, from, to, top, full, end, next} : Gc.Regs}
      fine.at(y, m, m2, shown, notes, rest, start, lim, base, old, hp, r, from, to, top, full, end, next, lay, e, nx, le, ws, low.of(y, start, lim, base, old, rs, lay, fit), bs, begins(y, start, lim, base, old, rs, lay, fit), no, be, fit, h)

def fine.led(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +le: Gc.Le(N.Space.last(s), e), +fit: S.Space.fit(y, s), od: Es.Order(y, s), h: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), d: Led(y, shown, notes, ss, s)) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, 0n, Grown(s, e, nx))}):
  match d:
    case Tuple{+r, Tuple{+q, +be}}:
      %Equal.sym(Lanes(), ss, Con{S.Lane{0n, s}, r}, q) : S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(_, 0n, Grown(s, e, nx))})
      fine.head(y, m, m2, shown, notes, r, s, e, nx, ws, le, fit, od, be, (%q : S.Cells.fine(y, S.Cells{m, shown, notes, _}); h))

def cells.last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Cells.last(y, shown, notes, ss):
  (_, (a, _)) = h
  a

# LEMMA: the cells with the space of now
def fine.grown(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), en: Ends(l, s, e), +fit: S.Space.fit(y, s), od: Es.Order(y, s), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, Grown(s, e, nx))}):
  match l of en:
    case +l +of Inl{+q}:
      fine.same(y, m, m2, shown, notes, ss, l, s, e, nx, of, q, fit, h)
    case 0n +of Inr{Tuple{_, +le}}:
      fine.led(y, m, m2, shown, notes, ss, s, e, nx, ws, le, fit, od, h, led(y, shown, notes, ss, s, of, cells.last(y, m, shown, notes, ss, h)))
    case 1n++j +of Inr{Tuple{z, _}}:
      K.zero.succ(S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, 1n+j, Grown(s, e, nx))}), j, Equal.sym(Nat, 1n+j, 0n, z))

# What the lane says in its two words
# -----------------------------------

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# the first word of the places of the lane: the count of its watched frames
def First(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      Nat.sub(base, S.Watch.words())

def Based(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      Gc.Le(S.Watch.words(), base)

def based(+y: Rt.Layout, s: S.Space, ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), h: S.Space.fit(y, s)) -> Based(y, s):
  match s ws h:
    case S.Space{+start, +lim, +base, +old, +r, +lay} ws h:
      K.le.trans(S.Watch.words(), Rt.Layout.start(y), base, ws, low.of(y, start, lim, base, old, r, lay, h))

def base.is(+base: Nat, h: Gc.Le(S.Watch.words(), base)) -> {base == Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())) : Nat}:
  Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, K.le.sub(S.Watch.words(), base, h))

def one.at(+b: Nat) -> {Nat.sub(Nat.add(Nat.sub(Nat.add(S.Watch.words(), b), 959n), 0n), 1n) == b : Nat}:
  %Equal.sym(Nat, Nat.sub(960n+b, 959n), 1n+b, K.sub.add(959n, 1n+b)) : {Nat.sub(Nat.add(_, 0n), 1n) == b : Nat}
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {Nat.sub(1n+_, 1n) == b : Nat}
  K.sub.zero(b)

def two.at(+b: Nat) -> {Nat.add(Nat.sub(Nat.add(S.Watch.words(), b), 959n), 958n) == Nat.add(959n, b) : Nat}:
  %Equal.sym(Nat, Nat.sub(960n+b, 959n), 1n+b, K.sub.add(959n, 1n+b)) : {Nat.add(_, 958n) == Nat.add(959n, b) : Nat}
  K.add.comm(1n+b, 958n)

def first.is(+y: Rt.Layout, s: S.Space, h: Based(y, s)) -> {Nat.sub(S.Space.watch(s, 0n), 1n) == First(s) : Nat}:
  match s h:
    case S.Space{_, _, +base, _, _, _} +h:
      %Equal.sym(Nat, base, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base.is(base, h)) : {Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n) == Nat.sub(base, S.Watch.words()) : Nat}
      one.at(Nat.sub(base, S.Watch.words()))

def second.is(+y: Rt.Layout, s: S.Space, h: Based(y, s)) -> {S.Space.watch(s, 958n) == Nat.add(959n, First(s)) : Nat}:
  match s h:
    case S.Space{_, _, +base, _, _, _} +h:
      %Equal.sym(Nat, base, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base.is(base, h)) : {Nat.add(Nat.sub(_, 959n), 958n) == Nat.add(959n, Nat.sub(base, S.Watch.words())) : Nat}
      two.at(Nat.sub(base, S.Watch.words()))

# both are 0
def Zeros(+b: Nat) -> List<&2, S.Put>:
  [S.Put{b, Nt.Wd.num{0n}}, S.Put{Nat.add(959n, b), Nt.Wd.num{0n}}]

# in the places of the lane
def zeros.in(+y: Rt.Layout, s: S.Space) -> S.Puts.in(Zeros(First(s)), S.Space.spans(y, s)):
  match s:
    case S.Space{_, _, +base, _, _, _}:
      +b = Nat.sub(base, S.Watch.words())
      (Inl{(K.le.refl(b), K.le.right(959n, b))}, (Inl{(K.le.right(959n, b), K.le.refl(Nat.add(960n, b)))}, Unit{}))

def ne.of(a: Nat, b: Nat, h: Gc.Alt(Gc.Le(1n+a, b), Gc.Le(1n+b, a))) -> No(Nat.is_eq(b, a)):
  match a b h:
    case 0n 0n Inl{e}:
      K.ff(No(Nat.is_eq(0n, 0n)), e)
    case 0n 0n Inr{e}:
      K.ff(No(Nat.is_eq(0n, 0n)), e)
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+p 1n+q Inl{e}:
      ne.of(p, q, Inl{e})
    case 1n+p 1n+q Inr{e}:
      ne.of(p, q, Inr{e})

# the records have no such word
def recs.miss(rs: Re.Recs(), +a: Nat, h: Hp.Spots.apart(Re.Rec.spots(rs), a, 1n)) -> Wa.Miss(To.Puts(rs), a):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{x, t}:
      (ne.of(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), x), recs.miss(rest, a, t))

def zeros.get(+m: H.Mem(), +b: Nat) -> Gc.And({Nt.Mem.get(S.Puts.on(Zeros(b), m), b) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(S.Puts.on(Zeros(b), m), Nat.add(959n, b)) == Nt.Wd.num{0n} : Nt.Wd}):
  +c = {Nat.add(959n, b) : Nat}
  +w = {Nt.Wd.num{0n} : Nt.Wd}
  +k = {Nt.Wds.set(m, b, w) : H.Mem()}
  (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(k, c, w), b), Nt.Mem.get(k, b), w, M.get.other(k, c, b, w, ne.of(b, c, Inl{K.le.right(958n, 1n+b)})), M.get.same(m, b, w)), M.get.same(k, c, w))

# The state behind it
# -------------------

# the cells: the two words, then the records, and the space of now
def Before(cs: S.Cells, +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd) -> S.Cells:
  match cs:
    case S.Cells{+m, +shown, +notes, +ss}:
      S.Cells{S.Puts.on(Zeros(First(s)), m), shown, notes, P.Lanes.put(ss, l, Grown(s, e, nx))}

def Now(+rs: Re.Recs(), +cs: S.Cells, +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd) -> S.Cells:
  To.With(rs, Before(cs, l, s, e, nx))

def grown.watch(s: S.Space, +e: Nat, +nx: Nt.Wd, +i: Nat) -> {S.Space.watch(Grown(s, e, nx), i) == S.Space.watch(s, i) : Nat}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

# a part of a place that is apart
def apart.sub(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, +l: Gc.Le(a, b), +r: Gc.Le(Nat.add(k, b), Nat.add(n, a)), h: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(ps, b, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +j}, +rest} Tuple{Inl{c}, t}:
      (Inl{K.le.trans(Nat.add(k, b), Nat.add(n, a), x, r, c)}, apart.sub(rest, a, n, b, k, l, r, t))
    case Con{Gc.Spot{+x, +j}, +rest} Tuple{Inr{c}, t}:
      (Inr{K.le.trans(Nat.add(j, x), a, b, c, l)}, apart.sub(rest, a, n, b, k, l, r, t))

def head.apart(s: S.Space, +y: Rt.Layout, +notes: H.Spots(), h: Ap.Apart(S.Space.spans(y, s), notes)) -> Hp.Spots.apart(notes, First(s), S.Watch.words()):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, _}:
      a

def free.notes(+qs: H.Spots(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, h: P.Free(qs, y, shown, notes, ss, l)) -> Ap.Apart(qs, notes):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def notes.watch(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Hp.Spots.apart(notes, First(s), S.Watch.words()):
  head.apart(s, y, notes, free.notes(S.Space.spans(y, s), y, shown, notes, ss, l, P.free.own(y, m, shown, notes, ss, l, s, of, h)))

# LEMMA: the two words are numbers behind the turn
def count.now(+rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: H.Mem(), +b: Nat, +c: Nat, r: Re.Recs.now(rs, cs, u, w), +a: Hp.Spots.apart(N.Cells.notes(cs), b, S.Watch.words()), +l: Gc.Le(b, c), +le: Gc.Le(1n+c, Nat.add(S.Watch.words(), b)), g: {Nt.Mem.get(m, c) == Nt.Wd.num{0n} : Nt.Wd}) -> {Nt.Mem.get(S.Puts.on(To.Puts(rs), m), c) == Nt.Wd.num{0n} : Nt.Wd}:
  +r1 = {r : Re.Recs.now(rs, cs, u, w)}
  Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(To.Puts(rs), m), c), Nt.Mem.get(m, c), Nt.Wd.num{0n},
    Wa.get.other(To.Puts(rs), m, c, recs.miss(rs, c, Pl.recs.apart(rs, cs, u, w, c, 1n, r1, Cl.recs.far(rs, cs, u, w, c, 1n, r1, apart.sub(N.Cells.notes(cs), b, S.Watch.words(), c, 1n, l, le, a))))), g)

def room.now(+y: Rt.Layout, +rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: H.Mem(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +bd: Based(y, s), +r: Re.Recs.now(rs, cs, u, w), +a: Hp.Spots.apart(N.Cells.notes(cs), First(s), S.Watch.words())) -> N.Room.now(S.Puts.on(To.Puts(rs), S.Puts.on(Zeros(First(s)), m)), Grown(s, e, nx), 0n):
  +b = First(s)
  +k = {S.Puts.on(Zeros(b), m) : H.Mem()}
  +z = {zeros.get(m, b) : Gc.And({Nt.Mem.get(k, b) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(k, Nat.add(959n, b)) == Nt.Wd.num{0n} : Nt.Wd})}
  +z1 = L.fst({Nt.Mem.get(k, b) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(k, Nat.add(959n, b)) == Nt.Wd.num{0n} : Nt.Wd}, z)
  +z2 = L.snd({Nt.Mem.get(k, b) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(k, Nat.add(959n, b)) == Nt.Wd.num{0n} : Nt.Wd}, z)
  +n = {S.Puts.on(To.Puts(rs), k) : H.Mem()}
  ((%Equal.sym(Nat, S.Space.watch(Grown(s, e, nx), 0n), S.Space.watch(s, 0n), grown.watch(s, e, nx, 0n)) : {Nt.Mem.get(n, Nat.sub(_, 1n)) == Nt.Wd.num{0n} : Nt.Wd};
    %Equal.sym(Nat, Nat.sub(S.Space.watch(s, 0n), 1n), b, first.is(y, s, bd)) : {Nt.Mem.get(n, _) == Nt.Wd.num{0n} : Nt.Wd};
    count.now(rs, cs, u, w, k, b, b, r, a, K.le.refl(b), K.le.right(959n, b), z1)),
    (0n, ((%Equal.sym(Nat, S.Space.watch(Grown(s, e, nx), 958n), S.Space.watch(s, 958n), grown.watch(s, e, nx, 958n)) : {Nt.Mem.get(n, _) == Nt.Wd.num{0n} : Nt.Wd};
      %Equal.sym(Nat, S.Space.watch(s, 958n), Nat.add(959n, b), second.is(y, s, bd)) : {Nt.Mem.get(n, _) == Nt.Wd.num{0n} : Nt.Wd};
      count.now(rs, cs, u, w, k, b, Nat.add(959n, b), r, a, K.le.right(959n, b), K.le.refl(Nat.add(960n, b)), z2)), ({==}, {==}))))

def counts.grown(+n: Lr.Nums, +v: Mm.Buffers, s: S.Space, +e: Nat, +nx: Nt.Wd, h: Counts(n, v, s)) -> Counts(n, v, Grown(s, e, nx)):
  match s h:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _} h:
      h

# LEMMA: so the lane has the space of a lane without a task
def rests(+n: Lr.Nums, +y: Rt.Layout, +rs: Re.Recs(), cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(N.Cells.lanes(cs), l, s), +fit: S.Space.fit(y, s), +h: S.Cells.fine(y, cs), +r: Re.Recs.now(rs, cs, u, w), id: N.Space.idle(n, v, Grown(s, e, nx)), co: Counts(n, v, s)) ->
  N.Room.rests(n, Now(rs, cs, l, s, e, nx), v, Grown(s, e, nx)):
  match cs of h r:
    case S.Cells{+m, +shown, +notes, +ss} +of +h +r:
      (id, ((0n, room.now(y, rs, S.Cells{m, shown, notes, ss}, u, w, m, s, e, nx, based(y, s, ws, fit), r, notes.watch(y, m, shown, notes, ss, l, s, of, h))), counts.grown(n, v, s, e, nx, co)))

# LEMMA: the space of it
def there(+rs: Re.Recs(), cs: S.Cells, +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd) -> Ap.Of(N.Cells.lanes(Now(rs, cs, l, s, e, nx)), l, Grown(s, e, nx)):
  match cs:
    case S.Cells{_, _, _, +ss}:
      Ef.of(ss, l, Grown(s, e, nx))

# LEMMA: a step of the cells
def step.of(+y: Rt.Layout, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +en: Ends(l, s, e), +fit: S.Space.fit(y, s), +od: Es.Order(y, s), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  o: N.Spaces.order(ss, y), f: N.Spaces.few(ss), le: Gc.Le(1n+l, N.Lanes.most())) -> Re.Cells.step(y, l, rs, Nil{}, S.Cells{m, shown, notes, ss}, Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx)):
  +s2 = Grown(s, e, nx)
  +zs = {Zeros(First(s)) : List<&2, S.Put>}
  +m1 = {S.Puts.on(zs, m) : H.Mem()}
  +os = {Re.Own.spans(ss, l, y) : H.Spots()}
  +all = {List.append(&2, Gc.Spot, os, Re.Rec.spots(rs)) : H.Spots()}
  +oe = {Es.own(ss, y, l, s, of) : {os == Ap.app(S.Space.spans(y, s), Nil{}) : H.Spots()}}
  +za = {(%Equal.sym(H.Spots(), os, Ap.app(S.Space.spans(y, s), Nil{}), oe) : S.Puts.in(zs, Ap.app(Nil{}, Ap.app(_, Re.Rec.spots(rs)))); Es.puts.wide(zs, Nil{}, Ap.app(S.Space.spans(y, s), Nil{}), Re.Rec.spots(rs), Es.puts.wide(zs, Nil{}, S.Space.spans(y, s), Nil{}, zeros.in(y, s)))) : S.Puts.in(zs, all)}
  ((h, fine.grown(y, m, S.Puts.on(To.Puts(rs), m1), shown, notes, ss, l, s, e, nx, ws, of, en, fit, od, h)), (((Nil{}, ({==}, Unit{})), Equal.sym(Lanes(), P.Lanes.less(P.Lanes.put(ss, l, s2), l), P.Lanes.less(ss, l), Es.put.less(ss, l, s2))),
    ((((Nil{}, (notes, ({==}, (Unit{}, To.had.self(notes))))), (%Equal.sym(H.Spots(), List.append(&2, Gc.Spot, notes, Nil{}), notes, To.nil.app(notes)) : Re.All.had(notes, _); To.had.self(notes))), (Unit{}, Unit{})), ((Es.put.order(ss, y, l, s2, order.up(y, s, e, nx, od), o), Es.put.few(ss, l, s2, le, f)),
      (List.append(&2, S.Put, zs, To.Puts(rs)), (Equal.sym(H.Mem(), S.Puts.on(List.append(&2, S.Put, zs, To.Puts(rs)), m), S.Puts.on(To.Puts(rs), m1), Ap.puts.app(zs, To.Puts(rs), m)), Ap.puts.in.app(zs, To.Puts(rs), all, za, To.puts.left(os, To.Puts(rs), Re.Rec.spots(rs), To.puts.self(rs)))))))))
