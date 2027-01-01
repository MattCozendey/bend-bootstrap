# The touches of a turn in the call are the lane's own
# ====================================================
#
# As ./lanes_jump_rest.bend, but for each turn that is none for the arrays (./lanes_inside_touch.bend), and for the first lane for each turn. A helper never stores the word 0 (Firsts): the track says it. LEMMA rest: what Rest of ./lanes_own_rule.bend asks. LEMMA owned: so the touches are the lane's own,
# when the track says which words of the memory the turn may touch, and that it leaves the words that the lane noted (Frees.law of ./lanes_jump_rest.bend).
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr2
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Tm
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_own_rule.bend as Os
import ./lanes_own_notes.bend as On
import ./lanes_own_view.bend as O
import ./lanes_behind_sees.bend as Be
import ./lanes_behind_lane.bend as Bn
import ./lanes_block.bend as Bl
import ./lanes_here_thin.bend as Ht
import ./lanes_host_starts.bend as Hs
import ./lanes_kept_rule.bend as Kr
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_walk_reads.bend as Wr
import ./lanes_walk_turn.bend as Wt
import ./lanes_jump_rest.bend as Jr
import ./lanes_inside_touch.bend as To

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

# whether the lane is a helper
def Helps(l: Nat) -> Bool:
  match l:
    case 0n:
      False{}
    case 1n+_:
      True{}

# One touch
# ---------

def or.case(-X: Type, p: Bool, +q: Bool, h: Yes(p || q), a: Yes(p) -> X, b: Yes(q) -> X) -> X:
  match p:
    case True{}:
      a({==})
    case False{}:
      b(h)

# a store of a helper is not in the first word of the memory
def First.one(t: T.Touch) -> Data:
  match t:
    case T.Touch{True{}, +b, +i}:
      Gc.Alt({U32.is_eq(b, 1) == False{} : Bool}, Gc.Le(1n, Mo.Word.of(i)))
    case T.Touch{False{}, _, _}:
      Unit

def First.all(ts: T.Touches()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(First.one(t), First.all(rest))

def Firsts(l: Nat, +ts: T.Touches()) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      First.all(ts)

def there(+i: U32, +w: Mm.Buffers, +b: U32, +e: {b == 1 : U32}, +t: Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), b), i))) -> Gc.And({b == 1 : U32}, Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(n))))):
  (e, Jr.size.in(W.Size(w, 1), i, (%(Tm.size.at(w, 1)) : Yes(Th.Before(_, i)); (%e : Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), _), i)); t))))

def eq(+b: U32, +k: U32, e: Yes(U32.is_eq(b, k))) -> {b == k : U32}:
  U32p.u32.eq(b, k, e)

def one.first(wr: Bool, +i: U32, +w: Mm.Buffers, +b: U32, h: Yes(To.Place.calm(False{}, wr, b)), +t: Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), b), i))) -> Os.Rest.one(0n, T.Touch{wr, b, i}, w):
  match wr h:
    case True{} h0:
      or.case(Os.Rest.one(0n, T.Touch{True{}, b, i}, w), U32.is_eq(b, 0), U32.is_eq(b, 1) || U32.is_eq(b, 2), h0, e => Inl{eq(b, 0, e)}, q =>
        or.case(Os.Rest.one(0n, T.Touch{True{}, b, i}, w), U32.is_eq(b, 1), U32.is_eq(b, 2), q, e => Inr{Inr{Inr{there(i, w, b, eq(b, 1, e), t)}}}, e => Inr{Inr{Inl{eq(b, 2, e)}}}))
    case False{} h0:
      or.case(Os.Rest.one(0n, T.Touch{False{}, b, i}, w), U32.is_eq(b, 0), U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)), h0, e => Inl{eq(b, 0, e)}, q =>
        or.case(Os.Rest.one(0n, T.Touch{False{}, b, i}, w), U32.is_eq(b, 1), U32.is_eq(b, 2) || U32.is_eq(b, 3), q, e => Inr{Inr{Inr{there(i, w, b, eq(b, 1, e), t)}}}, r =>
          or.case(Os.Rest.one(0n, T.Touch{False{}, b, i}, w), U32.is_eq(b, 2), U32.is_eq(b, 3), r, e => Inr{Inr{Inl{eq(b, 2, e)}}}, e => Inr{Inl{eq(b, 3, e)}})))

def stores(+b: U32, +i: U32, e: Yes(U32.is_eq(b, 1)), f: Gc.Alt({U32.is_eq(b, 1) == False{} : Bool}, Gc.Le(1n, Mo.Word.of(i)))) -> Os.Stores(True{}, i):
  match f:
    case Inl{n}:
      K.ft(Os.Stores(True{}, i), Equal.trans(Bool, True{}, U32.is_eq(b, 1), False{}, Equal.sym(Bool, U32.is_eq(b, 1), True{}, e), n))
    case Inr{g}:
      g

def one.more(wr: Bool, +j: Nat, +i: U32, +w: Mm.Buffers, +b: U32, h: Yes(To.Place.calm(True{}, wr, b)), +f: First.one(T.Touch{wr, b, i})) -> Os.Rest.one(1n+j, T.Touch{wr, b, i}, w):
  match wr h f:
    case True{} h0 +f:
      or.case(Os.Rest.one(1n+j, T.Touch{True{}, b, i}, w), U32.is_eq(b, 0), U32.is_eq(b, 1), h0, e => Inl{eq(b, 0, e)}, +e => Inr{Inr{(eq(b, 1, e), stores(b, i, e, f))}})
    case False{} h0 _:
      or.case(Os.Rest.one(1n+j, T.Touch{False{}, b, i}, w), U32.is_eq(b, 0), U32.is_eq(b, 1) || U32.is_eq(b, 3), h0, e => Inl{eq(b, 0, e)}, q =>
        or.case(Os.Rest.one(1n+j, T.Touch{False{}, b, i}, w), U32.is_eq(b, 1), U32.is_eq(b, 3), q, e => Inr{Inr{(eq(b, 1, e), Unit{})}}, e => Inr{Inl{eq(b, 3, e)}}))

def rest.first(ts: T.Touches(), +w: Mm.Buffers, +h: Yes(To.All.calm(False{}, ts)), t: Th.All.there(ts, Tm.Sizes(w))) -> Os.Rest(ts, 0n, w):
  match ts t:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+wr, +b, +i}, +r} Tuple{+t1, +t2}:
      (one.first(wr, i, w, b, Jr.and.fst(To.Place.calm(False{}, wr, b), To.All.calm(False{}, r), h), t1), rest.first(r, w, Jr.and.snd(To.Place.calm(False{}, wr, b), To.All.calm(False{}, r), h), t2))

def rest.more(ts: T.Touches(), +j: Nat, +w: Mm.Buffers, +h: Yes(To.All.calm(True{}, ts)), f: First.all(ts)) -> Os.Rest(ts, 1n+j, w):
  match ts f:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+wr, +b, +i}, +r} Tuple{+f1, +f2}:
      (one.more(wr, j, i, w, b, Jr.and.fst(To.Place.calm(True{}, wr, b), To.All.calm(True{}, r), h), f1), rest.more(r, j, w, Jr.and.snd(To.Place.calm(True{}, wr, b), To.All.calm(True{}, r), h), f2))

# LEMMA
def rest(l: Nat, +ts: T.Touches(), +w: Mm.Buffers, +h: Yes(To.All.calm(Helps(l), ts)), t: Th.All.there(ts, Tm.Sizes(w)), f: Firsts(l, ts)) -> Os.Rest(ts, l, w):
  match l h t f:
    case 0n +h t _:
      rest.first(ts, w, h, t)
    case 1n+(+j) +h _ f:
      rest.more(ts, j, w, h, f)

# The turn
# --------

# of the turns from the machine zh and the buffers w: what is asked of the touches besides the rule
def Rest.law(+l: Nat, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers) -> Type:
  @+vs: Vs() -> Tr.From(two, vs, zh) -> Be.Ran(vs, w) -> Os.Rest(Be.Touched(vs, w), l, w)

def turn(+l: Nat, +w: Mm.Buffers, +vs: Vs(), +h: Yes(To.All.calm(Helps(l), Be.Touched(vs, w))), f: Firsts(l, Be.Touched(vs, w)), r: Be.Ran(vs, w)) -> Os.Rest(Be.Touched(vs, w), l, w):
  (+st, +run) = r
  rest(l, Be.Touched(vs, w), w, h, Th.code(Ma.Turn(), 0, 0, 0, vs, w, Tm.Sizes(w), st, run, {==}), f)

# one place, one turn
def own(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +m: Os.Words(), +ks: Os.Spots(), +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, +p: Bl.Where, +vs: Vs(), +big: Gc.Le(Hs.Word.count(), n9), +e: {Jr.Fix.y(x) == N.Prog.layout(g) : Rt.Layout},
  +pc: Os.Piece(l, Ss.Fix.max(x), s), +a0: Nat, +f: Gc.Le(4n, a0), +ea: {Nat.add(a0, S.Watch.words()) == Jr.Base(s) : Nat}, +wh: Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p), +fm: Tr.From(N.Prog.two(g), vs, zh), +rn: Be.Ran(vs, w), +may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), Be.Touched(vs, w))), +rd: {Wr.Reads.own(Be.Touched(vs, w), N.Prog.two(g), last) == True{} : Bool},
  rs: Os.Rest(Be.Touched(vs, w), l, w), fr: O.Frees(On.Notes(ys, n, s), Be.Touched(vs, w))) ->
  Wt.Touches.own(Be.Touched(vs, w), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w):
  +y = {N.Prog.layout(g) : Rt.Layout}
  (Wr.own(Be.Touched(vs, w), l, y, ks, s, N.Prog.two(g), last, w, rd, Jr.cells(x, n9, l, y, p, m, ks, s, N.Prog.two(g), w, Be.Touched(vs, w), big, e, wh, pc, Jr.four(a0, Os.Where.list(p), Jr.Base(s), f, ea, Jr.base.of(l, y, Ht.Thin(l, m, ks, s), s, p, wh)), may, rs)), fr)

# LEMMA
def owned(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +big: Gc.Le(Hs.Word.count(), n9), rs: Rest.law(l, N.Prog.two(g), zh, w),
  h: Mt.Here(g, x, l, c, z, v, Ht.Thin(l, m, ks, Nx.Pose.space(c))), fr: Jr.Frees.law(n9, last, g, x, l, c, Ht.Thin(l, m, ks, Nx.Pose.space(c)), zh, w, ys, n, Nx.Pose.space(c))) -> Bn.Owned(n9, last, g, x, l, c, Ht.Thin(l, m, ks, Nx.Pose.space(c)), zh, w, N.Prog.layout(g), ks, ys, n, Nx.Pose.space(c)):
  match c h:
    case Mt.Pose{+d, +k, +m2, +s, +zs} Tuple{_, Tuple{_, Tuple{_, Tuple{+p0, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+w0, Tuple{+ti, Tuple{_, Tuple{_, Tuple{+ha, _}}}}}}}}}}}}}}}}:
      +cs = {Ht.Thin(l, m, ks, s) : S.Cells}
      +y = {N.Prog.layout(g) : Rt.Layout}
      +pl = {Jr.tight(x, l, y, cs, s, p0, S.Cells.mem(cs), e, zs, w0, ti) : Jr.Placed(l, x, s, p0)}
      +f0 = {L.snd(Os.Piece(l, Ss.Fix.max(x), s), Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Jr.Base(s) : Nat}), pl) : Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Jr.Base(s) : Nat})}
      +p => +wh => +vs => +fm => +rn => +may => +rd =>
        own(n9, last, g, x, l, m, ks, zh, w, ys, n, s, p, vs, big, Jr.layout(g, x, v, ha),
          L.fst(Os.Piece(l, Ss.Fix.max(x), s), Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Jr.Base(s) : Nat}), pl), Os.Where.list(p0), L.fst(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Jr.Base(s) : Nat}, f0), L.snd(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Jr.Base(s) : Nat}, f0), wh, fm, rn, may, rd,
          rs(vs)(fm)(rn), fr(p)(wh)(vs)(fm)(rn)(may)(rd))
