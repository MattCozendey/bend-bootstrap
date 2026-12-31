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

# v is the view of the lane l, whose space the state says as s
def Moved(+g: N.Prog, +l: Nat, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, e => Hp.Ex(Nt.Wd, nx => Gc.And(Gc.And(Ends(l, s, e), Gc.And(Mg.Paged(N.Prog.layout(g), Go.Space.regs(Grown(s, e, nx))), Holds(v, e))), Gc.And(N.Space.idle(N.Prog.nums(g), v, Grown(s, e, nx)), Counts(N.Prog.nums(g), v, s)))))

# LAW, open: an invariant of the walk of a call (N.Since). The lane works for an offer: no other lane gives work back
def Room.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+i: Maybe<&2, N.Far> -> @+l: Nat -> @+o: S.Own -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+cs: S.Cells -> @+s: S.Space -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> ->
    S.Cells.fine(N.Prog.layout(g), cs) -> N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)) -> N.Cells.real(N.Prog.layout(g), bs, cs) -> N.Memory.now(g, q, cs, bs, mo, ck) -> S.View.of(bs, l, N.Prog.two(g), v) -> Ap.Of(N.Cells.lanes(cs), l, s) -> N.Lane.goes.far(i, g, l, Some{o}, c, es, cs, s, v) -> Moved(g, l, s, v)

# The cells
# ---------

def fit.up(+y: Rt.Layout, s: S.Space, +e: Nat, +nx: Nt.Wd, le: Gc.Le(N.Space.last(s), e), h: S.Space.fit(y, s)) -> S.Space.fit(y, Grown(s, e, nx)):
  match s le h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} le Tuple{b, Inl{(a, (c, (d, (f, g))))}}:
      (b, Inl{(a, (c, (d, (f, K.le.trans(top, end, e, g, le)))))})
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} le Tuple{b, Inr{(a, (c, (d, (f, (g, (i, j))))))}}:
      (b, Inr{(a, (c, (d, (f, (g, (i, K.le.trans(Nat.add(Rt.Layout.spare(y), l), end, e, j, le)))))))})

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
