# A lane that worked before in this epoch gets its memory for the next work
# =========================================================================
#
# `later` of ./lanes_again.bend says what the registers are after Fresh and Clean. Here: the state says of this lane that it has the same places as before, with no cell in them, and all else is as it was (Has of ./lanes_enter.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_apart.bend as Ap
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw
import ./lanes_jumps.bend as J
import ./lanes_enter.bend as E
import ./lanes_enter_pass.bend as Ep
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag

def Lanes() -> Data:
  List<&2, S.Lane>

def Spots() -> Data:
  List<&2, Gc.Spot>

# Another memory for one lane
# ---------------------------

def Swap(ss: Lanes(), +l: Nat, +t: S.Space) -> Lanes():
  match ss:
    case Nil{}:
      Nil{}
    case Con{S.Lane{+k, +s}, +rest}:
      Bool.pick(Lanes(), Nat.is_eq(k, l), Con{S.Lane{k, t}, rest}, Con{S.Lane{k, s}, Swap(rest, l, t)})

def With(c: S.Cells, +l: Nat, +t: S.Space) -> S.Cells:
  match c:
    case S.Cells{m, shown, notes, ss}:
      S.Cells{m, shown, notes, Swap(ss, l, t)}

def Finds(+ss: Lanes(), +l: Nat, +s: S.Space) -> Data:
  {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}

def one(+s: S.Space, +t: S.Space, h: {Some{s} == Some{t} : Maybe<&2, S.Space>}) -> {s == t : S.Space}:
  K.some.inj(S.Space, s, t, h)

def of.if(q: Bool, +k: Nat, +l: Nat, +s: S.Space, +t: S.Space, +u: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == q : Bool}, h: {Bool.pick(Maybe<&2, S.Space>, q, Some{s}, S.Spaces.of(rest, l)) == Some{u} : Maybe<&2, S.Space>}, go: @_: Finds(rest, l, u) -> Finds(Swap(rest, l, t), l, t)) ->
  Finds(Bool.pick(Lanes(), q, Con{S.Lane{k, t}, rest}, Con{S.Lane{k, s}, Swap(rest, l, t)}), l, t):
  match q:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), True{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{t}, S.Spaces.of(rest, l)) == Some{t} : Maybe<&2, S.Space>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(Swap(rest, l, t), l)) == Some{t} : Maybe<&2, S.Space>}
      go(h)

# the lane has the new one
def of(ss: Lanes(), +l: Nat, +s: S.Space, +t: S.Space, h: Finds(ss, l, s)) -> Finds(Swap(ss, l, t), l, t):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Finds(Nil{}, l, t), s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      of.if(Nat.is_eq(k, l), k, l, u, t, s, rest, {==}, h, g => of(rest, l, s, t, g))

def fit.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +t: S.Space, +rest: Lanes(), f: S.Space.fit(y, t), h: Gc.And(S.Space.fit(y, u), S.Spaces.fit(rest, y)), go: S.Spaces.fit(Swap(rest, l, t), y)) -> S.Spaces.fit(Bool.pick(Lanes(), q, Con{S.Lane{k, t}, rest}, Con{S.Lane{k, u}, Swap(rest, l, t)}), y):
  match q:
    case True{}:
      (_, r) = h
      (f, r)
    case False{}:
      (a, _) = h
      (a, go)

def fit(ss: Lanes(), +y: Rt.Layout, +l: Nat, +t: S.Space, +f: S.Space.fit(y, t), +h: S.Spaces.fit(ss, y)) -> S.Spaces.fit(Swap(ss, l, t), y):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +u}, +rest}:
      fit.if(Nat.is_eq(k, l), y, k, l, u, t, rest, f, h, fit(rest, y, l, t, f, K.p2.snd(S.Space.fit(y, u), S.Spaces.fit(rest, y), h)))

def Two(+y: Rt.Layout, +u: S.Space, +rest: Lanes()) -> Spots():
  List.append(&2, Gc.Spot, S.Space.spans(y, u), S.Spaces.spans(rest, y))

def spans.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +t: S.Space, +rest: Lanes(), +e: {S.Space.spans(y, t) == S.Space.spans(y, s) : Spots()}, h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>},
  go: @_: Finds(rest, l, s) -> {S.Spaces.spans(Swap(rest, l, t), y) == S.Spaces.spans(rest, y) : Spots()}) -> {S.Spaces.spans(Bool.pick(Lanes(), q, Con{S.Lane{k, t}, rest}, Con{S.Lane{k, u}, Swap(rest, l, t)}), y) == Two(y, u, rest) : Spots()}:
  match q:
    case True{}:
      %Equal.sym(S.Space, u, s, one(u, s, h)) : {Two(y, t, rest) == Two(y, _, rest) : Spots()}
      Equal.cong(Spots(), Spots(), z => List.append(&2, Gc.Spot, z, S.Spaces.spans(rest, y)), S.Space.spans(y, t), S.Space.spans(y, s), e)
    case False{}:
      Equal.cong(Spots(), Spots(), z => List.append(&2, Gc.Spot, S.Space.spans(y, u), z), S.Spaces.spans(Swap(rest, l, t), y), S.Spaces.spans(rest, y), go(h))

# the places of all lanes are the same when those of this one are
def spans(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +t: S.Space, +e: {S.Space.spans(y, t) == S.Space.spans(y, s) : Spots()}, h: Finds(ss, l, s)) -> {S.Spaces.spans(Swap(ss, l, t), y) == S.Spaces.spans(ss, y) : Spots()}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +u}, +rest}:
      spans.if(Nat.is_eq(k, l), y, k, l, u, s, t, rest, e, h, g => spans(rest, y, l, s, t, e, g))

def Old(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, old, _, _}:
      old

def Last(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +k: Nat, +old: Nat, +xs: Spots()) -> Data:
  Gc.And({k == 0n : Nat}, Gc.And(S.Spots.below(shown, old), Gc.And(S.Spots.below(notes, old), S.Spots.below(xs, old))))

def last.in(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +k: Nat, s: S.Space, +rest: Lanes(), h: S.Cells.last(y, shown, notes, Con{S.Lane{k, s}, rest})) -> Last(y, shown, notes, k, Old(s), S.Spaces.spans(rest, y)):
  match s:
    case S.Space{_, _, _, _, _, _}:
      h

def last.out(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), +k: Nat, s: S.Space, +rest: Lanes(), h: Last(y, shown, notes, k, Old(s), S.Spaces.spans(rest, y))) -> S.Cells.last(y, shown, notes, Con{S.Lane{k, s}, rest}):
  match s:
    case S.Space{_, _, _, _, _, _}:
      h

def last.if(q: Bool, +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +t: S.Space, +rest: Lanes(), +e: {S.Space.spans(y, t) == S.Space.spans(y, s) : Spots()}, +o: {Old(t) == Old(s) : Nat}, h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>},
  d: Last(y, shown, notes, k, Old(u), S.Spaces.spans(rest, y))) -> S.Cells.last(y, shown, notes, Bool.pick(Lanes(), q, Con{S.Lane{k, t}, rest}, Con{S.Lane{k, u}, Swap(rest, l, t)})):
  match q:
    case True{}:
      last.out(y, shown, notes, k, t, rest, (%Equal.sym(Nat, Old(t), Old(s), o) : Last(y, shown, notes, k, _, S.Spaces.spans(rest, y)); (%one(u, s, h) : Last(y, shown, notes, k, Old(_), S.Spaces.spans(rest, y)); d)))
    case False{}:
      last.out(y, shown, notes, k, u, Swap(rest, l, t), (%Equal.sym(Spots(), S.Spaces.spans(Swap(rest, l, t), y), S.Spaces.spans(rest, y), spans(rest, y, l, s, t, e, h)) : Last(y, shown, notes, k, Old(u), _); d))

def last(ss: Lanes(), +y: Rt.Layout, +shown: Spots(), +notes: Spots(), +l: Nat, +s: S.Space, +t: S.Space, +e: {S.Space.spans(y, t) == S.Space.spans(y, s) : Spots()}, +o: {Old(t) == Old(s) : Nat}, h: Finds(ss, l, s), d: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, shown, notes, Swap(ss, l, t)):
  match ss:
    case Nil{}:
      d
    case Con{S.Lane{+k, +u}, +rest}:
      last.if(Nat.is_eq(k, l), y, shown, notes, k, l, u, s, t, rest, e, o, h, last.in(y, shown, notes, k, u, rest, d))

# LEMMA: the cells are fine when the lane has another memory at the same places
def fine(+y: Rt.Layout, c: S.Cells, +l: Nat, +s: S.Space, +t: S.Space, +f: S.Space.fit(y, t), +e: {S.Space.spans(y, t) == S.Space.spans(y, s) : Spots()}, +o: {Old(t) == Old(s) : Nat}, +h: Finds(J.Cells.lanes(c), l, s), d: S.Cells.fine(y, c)) -> S.Cells.fine(y, With(c, l, t)):
  match c d:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{a, Tuple{b, p}}:
      (fit(ss, y, l, t, f, a), (last(ss, y, shown, notes, l, s, t, e, o, h, b),
        (%Equal.sym(Spots(), S.Spaces.spans(Swap(ss, l, t), y), S.Spaces.spans(ss, y), spans(ss, y, l, s, t, e, h)) : S.Yes(S.Spots.are_apart(Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, _))})); p)))

# the lane of it is fit: the one before said this of its places
def Same(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, r, _}:
      Gc.And(Gc.Le(Rt.Layout.start(y), base), Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.Le(old, Gc.Regs.end(r))))

def Tight(+hp: Nat, +start: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, +sp: Nat, +from: Nt.Wd, +to: Nt.Wd, +new: Spots(), +olds: Spots(), +l: Nat) -> Data:
  Gc.And({l == lim : Nat}, Gc.And(Gc.Spots.fit(new, start, hp), Gc.And(Gc.Le(hp, Nat.add(sp, lim)), Gc.And(Gc.Regs.aged(from, to, olds, old, top), Gc.Le(top, end)))))

def Grown(+hp: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +sp: Nat, +from: Nt.Wd, +to: Nt.Wd, +new: Spots(), +olds: Spots(), +l: Nat) -> Data:
  Gc.And({Nat.is_eq(l, lim) == False{} : Bool}, Gc.And(Gc.Le(start, Nat.add(sp, lim)), Gc.And(Gc.Le(old, l), Gc.And({new == Nil{} : Spots()}, Gc.And(Gc.Regs.aged(from, to, olds, old, hp), Gc.And(Gc.Le(hp, Nat.add(sp, l)), Gc.Le(Nat.add(sp, l), end)))))))

def Two.fit(+start: Nat, +lim: Nat, +old: Nat, +end: Nat, +sp: Nat) -> Data:
  Gc.And(Gc.Le(start, Nat.add(sp, lim)), Gc.Le(old, end))

def aged(+from: Nt.Wd, +to: Nt.Wd, +olds: Spots(), +old: Nat, +top: Nat, h: Gc.Regs.aged(from, to, olds, old, top)) -> Gc.Le(old, top):
  (_, (_, k)) = h
  Ap.aged.le(olds, old, top, Gc.Wd.place(from), k)

def tight(+hp: Nat, +start: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, +sp: Nat, +from: Nt.Wd, +to: Nt.Wd, +new: Spots(), +olds: Spots(), +l: Nat, h: Tight(hp, start, lim, old, top, end, sp, from, to, new, olds, l)) -> Two.fit(start, lim, old, end, sp):
  (_, (f, (g, (k, j)))) = h
  (K.le.trans(start, hp, Nat.add(sp, lim), Ap.fit.le(new, start, hp, f), g), K.le.trans(old, top, end, aged(from, to, olds, old, top, k), j))

def grown(+hp: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +sp: Nat, +from: Nt.Wd, +to: Nt.Wd, +new: Spots(), +olds: Spots(), +l: Nat, h: Grown(hp, start, lim, old, end, sp, from, to, new, olds, l)) -> Two.fit(start, lim, old, end, sp):
  (_, (f, (g, (_, (_, (_, j)))))) = h
  (f, K.le.trans(old, l, end, g, K.le.trans(l, Nat.add(sp, l), end, K.le.right(sp, l), j)))

def both(+hp: Nat, +start: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, +sp: Nat, +from: Nt.Wd, +to: Nt.Wd, +new: Spots(), +olds: Spots(), +l: Nat, h: Gc.Alt(Tight(hp, start, lim, old, top, end, sp, from, to, new, olds, l), Grown(hp, start, lim, old, end, sp, from, to, new, olds, l))) -> Two.fit(start, lim, old, end, sp):
  match h:
    case Inl{x}:
      tight(hp, start, lim, old, top, end, sp, from, to, new, olds, l, x)
    case Inr{x}:
      grown(hp, start, lim, old, end, sp, from, to, new, olds, l, x)

def places(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) -> Same(y, s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, S.Lay{+new, +olds}} Tuple{a, r}:
      (a, both(hp, start, lim, old, top, end, Rt.Layout.spare(y), from, to, new, olds, l, r))

# The words of the memory
# -----------------------

# no write is to the buffer b
def Off(cs: St.Stores(), +b: U32) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{St.Store{c, _, _}, rest}:
      Bool.not(U32.is_eq(c, b)) && Off(rest, b)

def off.not(cs: St.Stores(), +b: U32, +i: U32, +h: {Off(cs, b) == True{} : Bool}) -> {St.Not(cs, b, i) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, _}, +rest}:
      %Equal.sym(Bool, U32.is_eq(c, b), False{}, St.not.false(U32.is_eq(c, b), K.and.l(Bool.not(U32.is_eq(c, b)), Off(rest, b), h))) : {Bool.and(Bool.not(Bool.and(_, U32.is_eq(j, i))), St.Not(rest, b, i)) == True{} : Bool}
      off.not(rest, b, i, K.and.r(Bool.not(U32.is_eq(c, b)), Off(rest, b), h))

def read(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +t: St.There(cs, v), +o: {Off(cs, b) == True{} : Bool}, h: {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, v), b, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), b, i), Me.Read(v, b, i), Some{x}, St.kept(cs, v, b, i, t, off.not(cs, b, i, o)), h)

# LEMMA: writes to another buffer leave the words
def words(ws: List<&2, Nt.Wd>, +n: Lr.Nums, +cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: Nat, +t: St.There(cs, v), +o: {Off(cs, b) == True{} : Bool}, h: Ls.Words(ws, n, v, b, i)) -> Ls.Words(ws, n, St.After(cs, v), b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, Tuple{x, z}}}}, more}:
      ((lo, (hi, (r, (read(cs, v, b, Ls.At(i), lo, t, o, x), read(cs, v, b, U32.add(Ls.At(i), 1), hi, t, o, z))))), words(rest, n, cs, v, b, 1n+i, t, o, more))

def size(+cs: St.Stores(), +ds: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), +u: St.There(ds, St.After(cs, v))) -> {W.Size(St.After(ds, St.After(cs, v)), 1) == W.Size(v, 1) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(ds, St.After(cs, v)), 1), W.Size(St.After(cs, v), 1), W.Size(v, 1), St.after.size(ds, St.After(cs, v), 1, u), St.after.size(cs, v, 1, t))

# The lane
# --------

# the memory of the lane after Clean
def Blank(s: S.Space, +k: Nat) -> S.Space:
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      Shw.Space.empty(k, start, lim, base, old, end, next)

def Begun(s: S.Space, +lo: U32, +pc: U32, +rel: U32, +v: Mm.Buffers) -> Mm.Buffers:
  match s:
    case S.Space{+start, +lim, _, +old, _, _}:
      Ag.Begun(lo, pc, rel, start, lim, old, v)

def Wrote(s: S.Space, +rel: U32) -> St.Stores():
  match s:
    case S.Space{+start, +lim, _, +old, _, _}:
      Be.Cleaned(start, lim, old, rel)

def at.if(q: Bool, +y: Rt.Layout, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, f: Gc.And(S.Space.fit(y, u), S.Spaces.fit(rest, y)), go: @_: Finds(rest, l, s) -> @_: S.Spaces.fit(rest, y) -> S.Space.fit(y, s)) -> S.Space.fit(y, s):
  match q:
    case True{}:
      (a, _) = f
      %one(u, s, h) : S.Space.fit(y, _)
      a
    case False{}:
      (_, r) = f
      go(h)(r)

# the memory of one of the lanes is fit
def fit.of(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, h: Finds(ss, l, s), f: S.Spaces.fit(ss, y)) -> S.Space.fit(y, s):
  match ss:
    case Nil{}:
      K.none.some(S.Space, S.Space.fit(y, s), s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      at.if(Nat.is_eq(k, l), y, l, u, s, rest, h, f, g => x => fit.of(rest, y, l, s, g, x))

def fit.at(c: S.Cells, +y: Rt.Layout, +l: Nat, +s: S.Space, h: Finds(J.Cells.lanes(c), l, s), f: S.Cells.fine(y, c)) -> S.Space.fit(y, s):
  match c f:
    case S.Cells{_, _, _, +ss} Tuple{a, _}:
      fit.of(ss, y, l, s, h, a)

def mem.with(c: S.Cells, +l: Nat, +t: S.Space) -> {S.Cells.mem(With(c, l, t)) == S.Cells.mem(c) : List<&2, Nt.Wd>}:
  match c:
    case S.Cells{_, _, _, _}:
      {==}

def lanes.with(c: S.Cells, +l: Nat, +s: S.Space, +t: S.Space, h: Finds(J.Cells.lanes(c), l, s)) -> Finds(J.Cells.lanes(With(c, l, t)), l, t):
  match c:
    case S.Cells{_, _, _, +ss}:
      of(ss, l, s, t, h)

def blank.same(+y: Rt.Layout, s: S.Space, +k: Nat, p: Same(y, s)) -> S.Space.fit(y, Blank(s, k)):
  match s p:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _} Tuple{a, Tuple{f, g}}:
      Shw.empty.fit(y, k, start, lim, base, old, end, next, a, f, g)

def blank.fit(+y: Rt.Layout, +s: S.Space, +k: Nat, h: S.Space.fit(y, s)) -> S.Space.fit(y, Blank(s, k)):
  blank.same(y, s, k, places(y, s, h))

def blank.spans(+y: Rt.Layout, s: S.Space, +k: Nat) -> {S.Space.spans(y, Blank(s, k)) == S.Space.spans(y, s) : Spots()}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def blank.old(s: S.Space, +k: Nat) -> {Old(Blank(s, k)) == Old(s) : Nat}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def blank.lay(s: S.Space, +k: Nat) -> {S.Space.lay(Blank(s, k)) == S.Lay{Nil{}, Nil{}} : S.Lay}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def blank.watch(s: S.Space, +k: Nat) -> {S.Space.watch(Blank(s, k), 958n) == S.Space.watch(s, 958n) : Nat}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def begun.is(s: S.Space, +lo: U32, +pc: U32, +rel: U32, +v: Mm.Buffers) -> {Begun(s, lo, pc, rel, v) == St.After(Wrote(s, rel), St.After(Ag.Ended(lo, pc), v)) : Mm.Buffers}:
  match s:
    case S.Space{_, _, _, _, _, _}:
      {==}

def wrote.off(s: S.Space, +rel: U32) -> {Off(Wrote(s, rel), 1) == True{} : Bool}:
  match s:
    case S.Space{_, _, _, _, _, _}:
      {==}

# LEMMA: a lane whose room is idle has its memory after Fresh and Clean. a: what `later` gives
def again(+n: Lr.Nums, +ms: Lw.Marks(), +l: Nat, +c: S.Cells, +s: S.Space, +k: Nat, +lo: U32, +pc: U32, +rel: U32, +v: Mm.Buffers, +t: St.There(Ag.Ended(lo, pc), v), +u: St.There(Wrote(s, rel), St.After(Ag.Ended(lo, pc), v)), st: J.Stands(l, c, s, v), w: Lw.Words(S.Cells.mem(c), n, ms, v, 1, 0n),
    a: S.Space.at(n, Begun(s, lo, pc, rel, v), Blank(s, k))) -> E.Has(n, ms, l, With(c, l, Blank(s, k)), Blank(s, k), Begun(s, lo, pc, rel, v)):
  (+f, (+e, r)) = st
  +y = Tune.layout()
  +t1 = Blank(s, k)
  +v1 = St.After(Ag.Ended(lo, pc), v)
  +v2 = St.After(Wrote(s, rel), v1)
  +b = {begun.is(s, lo, pc, rel, v) : {Begun(s, lo, pc, rel, v) == v2 : Mm.Buffers}}
  +z = {(%Equal.sym(Mm.Buffers, Begun(s, lo, pc, rel, v), v2, b) : {W.Size(_, 1) == W.Size(v, 1) : Maybe<&2, U32>}; size(Ag.Ended(lo, pc), Wrote(s, rel), v, t, u)) : {W.Size(Begun(s, lo, pc, rel, v), 1) == W.Size(v, 1) : Maybe<&2, U32>}}
  ((fine(y, c, l, s, t1, blank.fit(y, s, k, fit.at(c, y, l, s, e, f)), blank.spans(y, s, k), blank.old(s, k), e, f), (lanes.with(c, l, s, t1, e),
      (%Equal.sym(Nat, S.Space.watch(t1, 958n), S.Space.watch(s, 958n), blank.watch(s, k)) : J.Reaches(Begun(s, lo, pc, rel, v), _); Ep.reaches(v, Begun(s, lo, pc, rel, v), S.Space.watch(s, 958n), z, r)))),
    (blank.lay(s, k), (a, (%Equal.sym(List<&2, Nt.Wd>, S.Cells.mem(With(c, l, t1)), S.Cells.mem(c), mem.with(c, l, t1)) : Lw.Words(_, n, ms, Begun(s, lo, pc, rel, v), 1, 0n);
      (%Equal.sym(Mm.Buffers, Begun(s, lo, pc, rel, v), v2, b) : Lw.Words(S.Cells.mem(c), n, ms, _, 1, 0n);
        words(S.Cells.mem(c), Lw.Marked(n, ms), Wrote(s, rel), v1, 1, 0n, u, wrote.off(s, rel), words(S.Cells.mem(c), Lw.Marked(n, ms), Ag.Ended(lo, pc), v, 1, 0n, t, {==}, w)))))))
