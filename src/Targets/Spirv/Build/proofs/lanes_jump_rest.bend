# The touches of a jump are the lane's own
# ========================================
#
# LEMMA rest: what Rest of ./lanes_own_rule.bend asks of the touches of a turn holds for a turn by a sure jump that goes through. It stores in control alone (./lanes_jump_calm.bend), and each word that it loads is there (../../Machine/proofs/touched_there.bend).
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr2
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Tm
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_over_run.bend as Ov
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_sprung.bend as Sp
import ./lanes_jump_calm.bend as Jc
import ./lanes_own_rule.bend as Os
import ./lanes_behind_sees.bend as Be
import ./lanes_behind_lane.bend as Bn
import ./lanes_block.bend as Bl
import ./lanes_bridge.bend as Br
import ./lanes_control_zero.bend as Cz
import ./lanes_here_thin.bend as Ht
import ./lanes_host_starts.bend as Hs
import ./lanes_kept_rule.bend as Kr
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_program.bend as Pr
import ./lanes_road.bend as Rl
import ./lanes_turns.bend as Tu
import ./lanes_walk_reads.bend as Wr
import ./lanes_own_notes.bend as On
import ./lanes_walk_turn.bend as Wt

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def and.fst(a: Bool, +b: Bool, h: Yes(a && b)) -> Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{}), h)

def and.snd(a: Bool, +b: Bool, h: Yes(a && b)) -> Yes(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Yes(b), h)

# One touch
# ---------

def size.in(n: Maybe<&2, U32>, +i: U32, h: Yes(Th.Before(n, i))) -> Hp.Ex(U32, k => Gc.And({n == Some{k} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(k)))):
  match n:
    case None{}:
      K.ff(Hp.Ex(U32, k => Gc.And({None{} == Some{k} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(k)))), h)
    case Some{+k}:
      (k, ({==}, Cz.below(i, k, h)))

def Found(+w: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(1n+U32.to_nat(i), U32.to_nat(n))))

def At(+b: U32) -> Data:
  Gc.Alt({b == 0 : U32}, Gc.Alt({b == 3 : U32}, {b == 1 : U32}))

def low(+b: U32, +q: Bool, e: {U32.is_eq(b, 1) == q : Bool}, +h: {Me.Bit(q) == b : U32}) -> At(b):
  match q:
    case True{}:
      Inr{Inr{U32p.u32.eq(b, 1, e)}}
    case False{}:
      Inl{Equal.sym(U32, 0, b, h)}

# the buffer is 0, 1 or 3
def some(+b: U32, q: Bool, e: {U32.is_lt(b, 2) == q : Bool}, h: Yes(q || U32.is_eq(b, 3))) -> At(b):
  match q:
    case True{}:
      low(b, U32.is_eq(b, 1), {==}, Br.bit.of(b, e))
    case False{}:
      Inr{Inl{U32p.u32.eq(b, 3, h)}}

def load(l: Nat, +i: U32, +w: Mm.Buffers, +b: U32, h: At(b), +t: Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), b), i))) -> Os.Rest.one(l, T.Touch{False{}, b, i}, w):
  match l h:
    case 0n Inl{+e}:
      Inl{e}
    case 1n+_ Inl{+e}:
      Inl{e}
    case 0n Inr{Inl{+e}}:
      Inr{Inl{e}}
    case 1n+_ Inr{Inl{+e}}:
      Inr{Inl{e}}
    case 0n Inr{Inr{+e}}:
      Inr{Inr{Inr{(e, size.in(W.Size(w, 1), i, (%(Tm.size.at(w, 1)) : Yes(Th.Before(_, i)); (%e : Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), _), i)); t))))}}}
    case 1n+_ Inr{Inr{+e}}:
      Inr{Inr{(e, Unit{})}}

def wrote(l: Nat, +i: U32, +w: Mm.Buffers, +b: U32, +e: {b == 0 : U32}) -> Os.Rest.one(l, T.Touch{True{}, b, i}, w):
  match l:
    case 0n:
      Inl{e}
    case 1n+_:
      Inl{e}

def one(wr: Bool, +l: Nat, +i: U32, +w: Mm.Buffers, +b: U32, +h: Yes(Jc.Place.calm(wr, b)), +t: Yes(Th.Before(Tr2.Tree.get(U32, Tm.Sizes(w), b), i))) -> Os.Rest.one(l, T.Touch{wr, b, i}, w):
  match wr:
    case True{}:
      wrote(l, i, w, b, U32p.u32.eq(b, 0, h))
    case False{}:
      load(l, i, w, b, some(b, U32.is_lt(b, 2), {==}, h), t)

def rest(ts: T.Touches(), +l: Nat, +w: Mm.Buffers, +h: Yes(Jc.All.calm(ts)), t: Th.All.there(ts, Tm.Sizes(w))) -> Os.Rest(ts, l, w):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+wr, +b, +i}, +r}:
      (+t1, +t2) = t
      (one(wr, l, i, w, b, and.fst(Jc.Place.calm(wr, b), Jc.All.calm(r), h), t1), rest(r, l, w, and.snd(Jc.Place.calm(wr, b), Jc.All.calm(r), h), t2))

# The turn
# --------

def Vs() -> Data:
  List<&2, U32>

def jump(+l: Nat, +two: Nat, zh: S.Cpu, +w: Mm.Buffers, +vs: Vs(), sp: Sp.Sprung(zh, w), fm: Tr.From(two, vs, zh), r: Be.Ran(vs, w)) -> Os.Rest(Be.Touched(vs, w), l, w):
  match zh sp fm r:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+e, +s}} Tuple{+f, Tuple{Tuple{+hp, _}, _}} Tuple{+st, +run}:
      rest(Be.Touched(vs, w), l, w, Jc.turn(vs, w, pc, k, Ov.fits.full(vs, f), hp, e, s), Th.code(Ma.Turn(), 0, 0, 0, vs, w, Tm.Sizes(w), st, run, {==}))

# The place of the lane
# ---------------------

# its piece ends with its space, and the list of its frames is behind the registers
def far.end(l: Nat, far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Os.Spots(), +max: Nat, +s: S.Space, h: Bl.Far.fine(far, g, ks), +em: {Hp.Eng.max(g) == max : Nat}, +ee: {Os.Space.end(s) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  f: Gc.Alt(Gc.And({l == 0n : Nat}, {far == None{} : Maybe<&2, Nat>}), Gc.And(Gc.Le(1n, l), Hp.Ex(Nat, n => {far == Some{n} : Maybe<&2, Nat>})))) -> Os.Piece(l, max, s):
  match l far h f:
    case 0n _ _ _:
      Unit{}
    case 1n+(+j) None{} _ Inl{Tuple{+e, _}}:
      K.zero.succ(Gc.Le(Nat.mul(max, Nt.Page.words()), Os.Space.end(s)), j, Equal.sym(Nat, 1n+j, 0n, e))
    case 1n+_ None{} _ Inr{Tuple{_, Tuple{+n, +e}}}:
      K.none.some(Nat, Gc.Le(Nat.mul(max, Nt.Page.words()), Os.Space.end(s)), n, e)
    case 1n+_ Some{_} Tuple{+ep, _} _:
      %Equal.sym(Nat, Os.Space.end(s), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), ee) : Gc.Le(Nat.mul(max, Nt.Page.words()), _)
      %em : Gc.Le(Nat.mul(_, Nt.Page.words()), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
      %ep : Gc.Le(Nat.mul(_, Nt.Page.words()), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
      K.le.refl(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))

def Fix.y(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{+y, _, _, _, _}:
      y

def Base(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      base

def Placed(+l: Nat, +x: Ss.Fix, +s: S.Space, p: Bl.Where) -> Data:
  Gc.And(Os.Piece(l, Ss.Fix.max(x), s), Gc.And(Gc.Le(4n, Os.Where.list(p)), {Nat.add(Os.Where.list(p), S.Watch.words()) == Base(s) : Nat}))

def tight(x: Ss.Fix, +l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, +m: Os.Words(), g: Hp.Eng, +zs: Gc.Tree, wh: Bl.Where.is(l, y, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> Placed(l, x, s, p):
  match x s p g wh h:
    case Ss.Fix{+y2, +lq, +max, _, _} S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} Bl.Where{+q, +us, +ks, +w, +k, +far} Hp.Eng{+pg, +mx, +oks} Tuple{_, Tuple{_, Tuple{+eb, Tuple{_, +f}}}} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+four, _}, _}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+ee, _}}}}, Tuple{+ff, Tuple{+em, _}}}}:
      (far.end(l, far, Hp.Eng{pg, mx, oks}, ks, max, S.Space{start, lim, base, old, r, S.Lay{new, olds}}, ff, em, ee, f), (four, eb))

def base.of(+l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, wh: Bl.Where.is(l, y, cs, s, p)) -> {Nat.add(Os.Where.list(p), S.Watch.words()) == Base(s) : Nat}:
  match s p wh:
    case S.Space{_, _, _, _, _, _} Bl.Where{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}}:
      eb

# the words that hold for one place hold for each place that fits to the call
def four(+a: Nat, +b: Nat, +base: Nat, +h: Gc.Le(4n, a), +ea: {Nat.add(a, S.Watch.words()) == base : Nat}, +eb: {Nat.add(b, S.Watch.words()) == base : Nat}) -> Gc.Le(4n, b):
  %Os.base.sub(b, base, eb) : Gc.Le(4n, _)
  %Equal.sym(Nat, Nat.sub(base, S.Watch.words()), a, Os.base.sub(a, base, ea)) : Gc.Le(4n, _)
  h

def layout(g: N.Prog, x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v)) -> {Fix.y(x) == N.Prog.layout(g) : Rt.Layout}:
  match g x h:
    case N.Prog{_, _, _, _, _, _} Ss.Fix{_, _, _, _, _} Tuple{Tuple{+e, _}, _}:
      e

# Together
# --------

# OPEN, from a clause of Turns.law: the turn leaves the words that the lane has noted since its call
def Frees.law(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space) -> Type:
  @+p: Bl.Where -> Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p) -> @+vs: Vs() -> Tr.From(N.Prog.two(g), vs, zh) -> Be.Ran(vs, w) -> Mo.Yes(Mo.Touches.may(Kr.Rule(n9, x, p), Be.Touched(vs, w))) -> {Wr.Reads.own(Be.Touched(vs, w), N.Prog.two(g), last) == True{} : Bool} ->
    O.Frees(On.Notes(ys, n, s), Be.Touched(vs, w))

def cells(x: Ss.Fix, +n9: Nat, +l: Nat, +y: Rt.Layout, +p: Bl.Where, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +two: Nat, +w: Mm.Buffers, +ts: T.Touches(), +big: Gc.Le(Hs.Word.count(), n9), +e: {Fix.y(x) == y : Rt.Layout}, +wh: Bl.Where.is(l, y, Ht.Thin(l, m, ks, s), s, p), +pc: Os.Piece(l, Ss.Fix.max(x), s), +f: Gc.Le(4n, Os.Where.list(p)),
  +may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), +h: Os.Rest(ts, l, w)) -> Wr.Cells.own(ts, l, y, ks, s, two, w):
  match x:
    case Ss.Fix{+y2, +lq, +max, +st, +ps}:
      %e : Wr.Cells.own(ts, l, _, ks, s, two, w)
      Os.own(n9, l, y2, lq, max, st, ps, p, m, ks, s, two, w, ts, big, (%Equal.sym(Rt.Layout, y2, y, e) : Bl.Where.is(l, _, Ht.Thin(l, m, ks, s), s, p); wh), pc, f, may, h)

# one place, one turn
def own(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Ss.Call, +k: Nt.Wd, +m2: Os.Words(), +zs: Gc.Tree, +m: Os.Words(), +ks: Os.Spots(), +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, +p: Bl.Where, +vs: Vs(), +big: Gc.Le(Hs.Word.count(), n9), +e: {Fix.y(x) == N.Prog.layout(g) : Rt.Layout}, +sp: Sp.Sprung(zh, w),
  +pc: Os.Piece(l, Ss.Fix.max(x), s), +a0: Nat, +f: Gc.Le(4n, a0), +ea: {Nat.add(a0, S.Watch.words()) == Base(s) : Nat}, +wh: Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p), +fm: Tr.From(N.Prog.two(g), vs, zh), +rn: Be.Ran(vs, w), +may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), Be.Touched(vs, w))), +rd: {Wr.Reads.own(Be.Touched(vs, w), N.Prog.two(g), last) == True{} : Bool},
  fr: Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p) -> @+us: Vs() -> Tr.From(N.Prog.two(g), us, zh) -> Be.Ran(us, w) -> Mo.Yes(Mo.Touches.may(Kr.Rule(n9, x, p), Be.Touched(us, w))) -> {Wr.Reads.own(Be.Touched(us, w), N.Prog.two(g), last) == True{} : Bool} -> O.Frees(On.Notes(ys, n, s), Be.Touched(us, w))) ->
  Wt.Touches.own(Be.Touched(vs, w), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w):
  +y = {N.Prog.layout(g) : Rt.Layout}
  (Wr.own(Be.Touched(vs, w), l, y, ks, s, N.Prog.two(g), last, w, rd, cells(x, n9, l, y, p, m, ks, s, N.Prog.two(g), w, Be.Touched(vs, w), big, e, wh, pc, four(a0, Os.Where.list(p), Base(s), f, ea, base.of(l, y, Ht.Thin(l, m, ks, s), s, p, wh)), may, jump(l, N.Prog.two(g), zh, w, vs, sp, fm, rn))), fr(wh)(vs)(fm)(rn)(may)(rd))

# LEMMA
def owned(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +zh: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +big: Gc.Le(Hs.Word.count(), n9), +sp: Sp.Sprung(zh, w),
  h: Mt.Here(g, x, l, c, z, v, Ht.Thin(l, m, ks, Nx.Pose.space(c))), fr: Frees.law(n9, last, g, x, l, c, Ht.Thin(l, m, ks, Nx.Pose.space(c)), zh, w, ys, n, Nx.Pose.space(c))) -> Bn.Owned(n9, last, g, x, l, c, Ht.Thin(l, m, ks, Nx.Pose.space(c)), zh, w, N.Prog.layout(g), ks, ys, n, Nx.Pose.space(c)):
  match c h:
    case Mt.Pose{+d, +k, +m2, +s, +zs} Tuple{_, Tuple{_, Tuple{_, Tuple{+p0, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+w0, Tuple{+ti, Tuple{_, Tuple{_, Tuple{+ha, _}}}}}}}}}}}}}}}}:
      +cs = {Ht.Thin(l, m, ks, s) : S.Cells}
      +y = {N.Prog.layout(g) : Rt.Layout}
      +pl = {tight(x, l, y, cs, s, p0, S.Cells.mem(cs), e, zs, w0, ti) : Placed(l, x, s, p0)}
      +f0 = {L.snd(Os.Piece(l, Ss.Fix.max(x), s), Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Base(s) : Nat}), pl) : Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Base(s) : Nat})}
      +p => wh => +vs => +fm => +rn => +may => +rd =>
        own(n9, last, g, x, l, d, k, m2, zs, m, ks, zh, w, ys, n, s, p, vs, big, layout(g, x, v, ha), sp,
          L.fst(Os.Piece(l, Ss.Fix.max(x), s), Gc.And(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Base(s) : Nat}), pl), Os.Where.list(p0), L.fst(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Base(s) : Nat}, f0), L.snd(Gc.Le(4n, Os.Where.list(p0)), {Nat.add(Os.Where.list(p0), S.Watch.words()) == Base(s) : Nat}, f0), wh, fm, rn, may, rd, fr(p))
