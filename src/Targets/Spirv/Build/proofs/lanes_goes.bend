# The ordinary turn of a lane, for the memory of the state
# ========================================================
#
# What lanes_ground_memory.bend asks of a turn (Goes and Grows), for the turns in which no cell is shown and no note is made. The lane l writes in its own places, in the notes, and from its old space on.
#
#   within   a turn inside of a function: the lanes have the places of their last call
#   called   the lane comes to its next call, and has other registers and cells there, but its nursery and its old space start where they did, and its watched frames are where they were
#
# Both take fewer notes too: so they are for a value that takes an entry away (skips, joins, pops). In both the words of the checkpoint stay (Marks of lanes_ground_turn.bend).
# A lane that collects between two calls has other registers. Then it says that its memory has whole pages, and the first lane that it has the limit of the turn (Regs.go).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_memory.bend as Em
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_ground_memory.bend as Mg

# The places stay
# ---------------

# s2 starts and ends its places where s does, but for the end of the memory
def Same(s: S.Space, s2: S.Space) -> Data:
  match s s2:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _}:
      Gc.And({start2 == start : Nat}, Gc.And({lim2 == lim : Nat}, Gc.And({base2 == base : Nat}, {old2 == old : Nat})))

def Stays(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>) -> Data:
  match ss ts:
    case Nil{} Nil{}:
      Unit
    case Con{S.Lane{_, s}, rest} Con{S.Lane{_, s2}, more}:
      Gc.And(Same(s, s2), Stays(rest, more))
    case _ _:
      Empty

def same.refl(s: S.Space) -> Same(s, s):
  match s:
    case S.Space{_, _, _, _, _, _}:
      ({==}, ({==}, ({==}, {==})))

def stays.refl(ss: List<&2, S.Lane>) -> Stays(ss, ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{_, s}, rest}:
      (same.refl(s), stays.refl(rest))

def based.more(+x: S.Lane, +ss: List<&2, S.Lane>, +a: Nat, h: Tu.Based(ss, a)) -> Tu.Based(Con{x, ss}, a):
  match x:
    case S.Lane{_, S.Space{_, _, _, _, _, _}}:
      Inr{h}

def behind.more(+x: S.Lane, +ss: List<&2, S.Lane>, +a: Nat, h: Tu.Behind(ss, a)) -> Tu.Behind(Con{x, ss}, a):
  match x:
    case S.Lane{_, S.Space{_, _, _, _, _, _}}:
      Inr{h}

def based.if(+x: S.Lane, +ss: List<&2, S.Lane>, -A: Data, +a: Nat, h: Gc.Alt(A, Tu.Based(ss, a))) -> Gc.Alt(A, Tu.Based(Con{x, ss}, a)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{based.more(x, ss, a, e)}

def behind.if(+x: S.Lane, +ss: List<&2, S.Lane>, -A: Data, +a: Nat, h: Gc.Alt(A, Tu.Behind(ss, a))) -> Gc.Alt(A, Tu.Behind(Con{x, ss}, a)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{behind.more(x, ss, a, e)}

def lanes.more(ts: List<&2, S.Lane>, +x: S.Lane, +ss: List<&2, S.Lane>, +lo: Nat, h: Tu.Lanes.go(ts, ss, lo)) -> Tu.Lanes.go(ts, Con{x, ss}, lo):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, _, +base, +old, _, _}}, rest} Tuple{Tuple{b, Tuple{a, o}}, t}:
      ((based.if(x, ss, Gc.Le(lo, Nat.sub(base, S.Watch.words())), base, b), (behind.if(x, ss, Gc.Le(lo, start), start, a), behind.if(x, ss, Gc.Le(lo, old), old, o))), lanes.more(rest, x, ss, lo, t))

def lanes.head(+l: Nat, +l2: Nat, s: S.Space, s2: S.Space, +rest: List<&2, S.Lane>, +more: List<&2, S.Lane>, +lo: Nat, h: Same(s, s2), t: Tu.Lanes.go(more, Con{S.Lane{l, s}, rest}, lo)) -> Tu.Lanes.go(Con{S.Lane{l2, s2}, more}, Con{S.Lane{l, s}, rest}, lo):
  match s s2 h t:
    case S.Space{+start, _, _, +old, _, _} S.Space{+start2, _, _, +old2, _, _} Tuple{a, Tuple{_, Tuple{b, o}}} t0:
      ((Inr{Inl{b}}, (Inr{Inl{Inl{(%Equal.sym(Nat, start2, start, a) : Gc.Le(start, _); K.le.refl(start))}}}, Inr{Inl{Inr{(%Equal.sym(Nat, old2, old, o) : Gc.Le(old, _); K.le.refl(old))}}})), t0)

def stays.lanes(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +lo: Nat, h: Stays(ss, ts)) -> Tu.Lanes.go(ts, ss, lo):
  match ss ts h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{S.Lane{+l, +s}, +rest} Con{S.Lane{+l2, +s2}, +more} Tuple{a, t}:
      lanes.head(l, l2, s, s2, rest, more, lo, a, lanes.more(more, S.Lane{l, s}, rest, lo, stays.lanes(rest, more, lo, t)))
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

def stays.tails(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +lo: Nat, h: Stays(ss, ts)) -> Tu.Tails.go(ts, ss, lo):
  match ss ts h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, rest} Con{S.Lane{_, _}, +more} Tuple{_, t}:
      stays.lanes(rest, more, lo, t)
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

def stays.rises(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, h: Stays(ss, ts)) -> Tu.Rises(ss, ts):
  match ss ts h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, +lim, _, _, _, _}}, _} Con{S.Lane{_, S.Space{_, +lim2, _, _, _, _}}, _} Tuple{Tuple{_, Tuple{a, _}}, _}:
      %Equal.sym(Nat, lim2, lim, a) : Gc.Le(lim, _)
      K.le.refl(lim)
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

# there is a lane, so there is a first one
def stays.still(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: Stays(ss, ts)) -> Tu.Still(ss, ts):
  match ss ts e h:
    case Nil{} ts0 e0 _:
      K.none.some(S.Space, Tu.Still(Nil{}, ts0), s, e0)
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} _ Tuple{Tuple{a, Tuple{b, Tuple{_, o}}}, _}:
      (a, (b, o))
    case Con{_, _} Nil{} _ x:
      match x:

def notes.had(ps: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lo: Nat, h: Tu.Had(ps, notes)) -> Tu.Notes.go(ps, notes, ss, lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{e, t}:
      (Inl{e}, notes.had(rest, notes, ss, lo, t))

def had.more(ps: H.Spots(), +x: Gc.Spot, +notes: H.Spots(), h: Tu.Had(ps, notes)) -> Tu.Had(ps, Con{x, notes}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Gc.Spot{+a, +n} Tuple{e, t}:
      (Inr{e}, had.more(rest, Gc.Spot{a, n}, notes, t))

# LEMMA: all notes are still there
def had.refl(notes: H.Spots()) -> Tu.Had(notes, notes):
  match notes:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, had.more(rest, Gc.Spot{a, n}, rest, had.refl(rest)))

# LEMMA: a turn in which the places stay
def goes(+y: Rt.Layout, +l: Nat, +lo: Nat, +mo: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +s: S.Space, +k: Nat, +e: Ap.Of(ss, l, s), w: S.Wrote(m, m2, Tu.Own(y, l, s, notes, k)), +hn: Tu.Had(notes2, notes), +st: Stays(ss, ss2)) ->
  Tu.Goes(y, l, lo, mo, m, shown, notes, ss, m2, shown, notes2, ss2):
  ((s, (k, (e, w))), ((Nil{}, ({==}, Unit{})), (notes.had(notes2, notes, ss, lo, hn), ((stays.lanes(ss, ss2, lo, st), stays.tails(ss, ss2, lo, st)), (stays.rises(ss, ss2, st), Inr{(stays.still(ss, ss2, l, s, e, st), ({==}, hn))})))))

# The registers of one lane
# -------------------------

def Space.regs(s: S.Space) -> Gc.Regs:
  match s:
    case S.Space{_, _, _, _, r, _}:
      r

# the lane l has the registers r2 after r: only the next new cell goes to another word, or a collection was between, that left whole pages, and the limit of the turn for the first lane
def Regs.go(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Gc.Regs, +r2: Gc.Regs) -> Data:
  Gc.Alt(Mg.Bumped(r, r2), Gc.And(Mg.Paged(y, r2), Gc.Alt({Nat.is_eq(0n, l) == False{} : Bool}, Em.First(q, ck, r2))))

def regs.pages(+l: Nat, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, s: S.Space, +r2: Gc.Regs, +rest: List<&2, S.Lane>, +k: Nat, h: Regs.go(y, q, ck, l, Space.regs(s), r2)) -> Gc.Alt(Mg.Ended(Con{S.Lane{k, s}, rest}, r2), Mg.Paged(y, r2)):
  match s h:
    case S.Space{_, _, _, _, +r, _} Inl{b}:
      Inl{Inl{Mg.bumped.end(r, r2, b)}}
    case S.Space{_, _, _, _, _, _} Inr{Tuple{p, _}}:
      Inr{p}

def regs.first(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +zero: {l == 0n : Nat}, +r: Gc.Regs, +r2: Gc.Regs, h: Regs.go(y, q, ck, l, r, r2)) -> Gc.Alt(Mg.Bumped(r, r2), Em.First(q, ck, r2)):
  match h:
    case Inl{b}:
      Inl{b}
    case Inr{(_, Inl{no})}:
      K.ff(Gc.Alt(Mg.Bumped(r, r2), Em.First(q, ck, r2)), Equal.sym(Bool, True{}, False{}, (%zero : {Nat.is_eq(0n, _) == False{} : Bool}; no)))
    case Inr{(_, Inr{f})}:
      Inr{f}

def bumped.refl(r: Gc.Regs) -> Mg.Bumped(r, r):
  match r:
    case Gc.Regs{+hp, _, _, _, _, _, _, _}:
      (hp, {==})

# all but one lane keep theirs
def pages.refl(ss: List<&2, S.Lane>, +y: Rt.Layout) -> Mg.Pages.go(ss, ss, y):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+l, S.Space{+a, +b, +c, +d, +r, +w}}, +rest}:
      (Inl{Inl{Mg.bounds.refl(r)}}, Mg.pages.more(rest, S.Lane{l, S.Space{a, b, c, d, r, w}}, rest, y, pages.refl(rest, y)))

def pages.head(+k: Nat, +k2: Nat, +s0: S.Space, s2: S.Space, +rest: List<&2, S.Lane>, +more: List<&2, S.Lane>, +y: Rt.Layout, a: Gc.Alt(Mg.Ended(Con{S.Lane{k, s0}, rest}, Space.regs(s2)), Mg.Paged(y, Space.regs(s2))), t: Mg.Pages.go(more, rest, y)) ->
  Mg.Pages.go(Con{S.Lane{k2, s2}, more}, Con{S.Lane{k, s0}, rest}, y):
  match s2 a:
    case S.Space{_, _, _, _, _, _} a0:
      (a0, Mg.pages.more(more, S.Lane{k, s0}, rest, y, t))

def pages.own(+k: Nat, s0: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout) -> Gc.Alt(Mg.Ended(Con{S.Lane{k, s0}, rest}, Space.regs(s0)), Mg.Paged(y, Space.regs(s0))):
  match s0:
    case S.Space{_, _, _, _, +r, _}:
      Inl{Inl{Mg.bounds.refl(r)}}

# one lane of the list
# --------------------

def Named(+rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, b: Bool) -> Data:
  {Bool.pick(Maybe<&2, S.Space>, b, Some{s0}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}

def stays.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: List<&2, S.Lane>, e: Named(rest, l, s0, s, b), h: Same(s, s2), ih: Ap.Of(rest, l, s) -> Same(s, s2) -> Stays(rest, P.Lanes.put(rest, l, s2))) ->
  Stays(Con{S.Lane{k, s0}, rest}, Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)})):
  match b:
    case True{}:
      ((%Equal.sym(S.Space, s0, s, K.some.inj(S.Space, s0, s, e)) : Same(_, s2); h), stays.refl(rest))
    case False{}:
      (same.refl(s0), ih(e, h))

def stays.put(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +s2: S.Space, e: Ap.Of(ss, l, s), h: Same(s, s2)) -> Stays(ss, P.Lanes.put(ss, l, s2)):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Stays(Nil{}, [S.Lane{l, s2}]), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      stays.pick(Nat.is_eq(k, l), k, l, s0, s, s2, rest, e, h, e0 => h0 => stays.put(rest, l, s, s2, e0, h0))

def pages.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, e: Named(rest, l, s0, s, b), h: Regs.go(y, q, ck, l, Space.regs(s), Space.regs(s2)), ih: Ap.Of(rest, l, s) -> Regs.go(y, q, ck, l, Space.regs(s), Space.regs(s2)) -> Mg.Pages.go(P.Lanes.put(rest, l, s2), rest, y)) ->
  Mg.Pages.go(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}), Con{S.Lane{k, s0}, rest}, y):
  match b:
    case True{}:
      pages.head(k, l, s0, s2, rest, rest, y, regs.pages(l, y, q, ck, s0, Space.regs(s2), rest, k, (%Equal.sym(S.Space, s0, s, K.some.inj(S.Space, s0, s, e)) : Regs.go(y, q, ck, l, Space.regs(_), Space.regs(s2)); h)), pages.refl(rest, y))
    case False{}:
      pages.head(k, k, s0, s0, rest, P.Lanes.put(rest, l, s2), y, pages.own(k, s0, rest, y), ih(e, h))

def pages.put(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +s2: S.Space, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, e: Ap.Of(ss, l, s), h: Regs.go(y, q, ck, l, Space.regs(s), Space.regs(s2))) -> Mg.Pages.go(P.Lanes.put(ss, l, s2), ss, y):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Mg.Pages.go([S.Lane{l, s2}], Nil{}, y), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      pages.pick(Nat.is_eq(k, l), k, l, s0, s, s2, rest, y, q, ck, e, h, e0 => h0 => pages.put(rest, l, s, s2, y, q, ck, e0, h0))

# the first lane is at the head of the list
def First(ss: List<&2, S.Lane>) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{+k, _}, _}:
      {k == 0n : Nat}

def first.of(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, h: S.Cells.last(y, shown, notes, ss)) -> First(ss):
  match ss h:
    case Nil{} e:
      e
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{e, _}:
      e

def limits.one(+k: Nat, +l: Nat, s0: S.Space, s2: S.Space, +rest: List<&2, S.Lane>, +more: List<&2, S.Lane>, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +zero: {l == 0n : Nat}, h: Same(s0, s2), g: Regs.go(y, q, ck, l, Space.regs(s0), Space.regs(s2))) -> Mg.Limits.go(Con{S.Lane{k, s0}, rest}, Con{S.Lane{l, s2}, more}, q, ck):
  match s0 s2 h g:
    case S.Space{_, _, _, _, +r, _} S.Space{_, _, _, _, +r2, _} Tuple{_, Tuple{_, Tuple{b, _}}} g0:
      (b, regs.first(y, q, ck, l, zero, r, r2, g0))

def limits.own(+k: Nat, s0: S.Space, +rest: List<&2, S.Lane>, +more: List<&2, S.Lane>, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>) -> Mg.Limits.go(Con{S.Lane{k, s0}, rest}, Con{S.Lane{k, s0}, more}, q, ck):
  match s0:
    case S.Space{_, _, _, _, +r, _}:
      ({==}, Inl{bumped.refl(r)})

def limits.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +eb: {Nat.is_eq(k, l) == b : Bool}, +zero: {k == 0n : Nat}, e: Named(rest, l, s0, s, b), h: Same(s, s2), g: Regs.go(y, q, ck, l, Space.regs(s), Space.regs(s2))) ->
  Mg.Limits.go(Con{S.Lane{k, s0}, rest}, Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}), q, ck):
  match b:
    case True{}:
      +o = Equal.sym(S.Space, s0, s, K.some.inj(S.Space, s0, s, e))
      limits.one(k, l, s0, s2, rest, rest, y, q, ck, (%K.eq.nat(k, l, eb) : {_ == 0n : Nat}; zero), (%o : Same(_, s2); h), (%o : Regs.go(y, q, ck, l, Space.regs(_), Space.regs(s2)); g))
    case False{}:
      limits.own(k, s0, rest, P.Lanes.put(rest, l, s2), q, ck)

def limits.put(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +s2: S.Space, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, f: First(ss), e: Ap.Of(ss, l, s), h: Same(s, s2), g: Regs.go(y, q, ck, l, Space.regs(s), Space.regs(s2))) -> Mg.Limits.go(ss, P.Lanes.put(ss, l, s2), q, ck):
  match ss f:
    case Nil{} x:
      match x:
    case Con{S.Lane{+k, +s0}, +rest} z:
      limits.pick(Nat.is_eq(k, l), k, l, s0, s, s2, rest, y, q, ck, {==}, z, e, h, g)

def limits.refl(ss: List<&2, S.Lane>, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>) -> Mg.Limits.go(ss, ss, q, ck):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s0}, +rest}:
      limits.own(k, s0, rest, rest, q, ck)

def cells.last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Cells.last(y, shown, notes, ss):
  (_, (a, _)) = h
  a

# The lemmas
# ----------

# LEMMA: a turn inside of a function. The lane l writes, and maybe an entry goes away
def within(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +notes2: H.Spots(), +s: S.Space, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)), +cells: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +e: Ap.Of(ss, l, s), +wr: S.Wrote(m, m2, Tu.Own(N.Prog.layout(g), l, s, notes, k)), +hn: Tu.Had(notes2, notes), sp: Tu.Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)), qu: Tu.Quiet(N.Prog.layout(g), notes, ss, v, w), h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) -> N.Memory.now(g, q, S.Cells{m2, shown, notes2, ss}, w, mo, ck):
  Mg.memory()(g)(q)(l)(m)(shown)(notes)(ss)(m2)(shown)(notes2)(ss)(v)(w)(mo)(ck)(fine)(cells)(+lo => goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, notes2, ss, s, k, e, wr, hn, stays.refl(ss)))(
    (pages.refl(ss, N.Prog.layout(g)), limits.refl(ss, q, ck)))(sp)(li)(qu)(h)

# LEMMA: the turn that comes to the next call of the lane l, whose memory is s2 then
def called(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +notes2: H.Spots(), +s: S.Space, +s2: S.Space, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)), +cells: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}),
  +e: Ap.Of(ss, l, s), +sa: Same(s, s2), +rg: Regs.go(N.Prog.layout(g), q, ck, l, Space.regs(s), Space.regs(s2)), +wr: S.Wrote(m, m2, Tu.Own(N.Prog.layout(g), l, s, notes, k)), +hn: Tu.Had(notes2, notes), sp: Tu.Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)), qu: Tu.Quiet(N.Prog.layout(g), notes, ss, v, w), h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) ->
    N.Memory.now(g, q, S.Cells{m2, shown, notes2, P.Lanes.put(ss, l, s2)}, w, mo, ck):
  Mg.memory()(g)(q)(l)(m)(shown)(notes)(ss)(m2)(shown)(notes2)(P.Lanes.put(ss, l, s2))(v)(w)(mo)(ck)(fine)(cells)(+lo => goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, notes2, P.Lanes.put(ss, l, s2), s, k, e, wr, hn, stays.put(ss, l, s, s2, e, sa)))(
    (pages.put(ss, l, s, s2, N.Prog.layout(g), q, ck, e, rg), limits.put(ss, l, s, s2, N.Prog.layout(g), q, ck, first.of(N.Prog.layout(g), shown, notes, ss, cells.last(N.Prog.layout(g), m, shown, notes, ss, cells)), e, sa, rg)))(sp)(li)(qu)(h)
