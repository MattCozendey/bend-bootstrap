# The memory that a lane has when it enters, and the run of the code
# ===================================================================
#
# What Enter.law of ./lanes_enter.bend asks of Begin, for both cases. `made`: the lane has its piece already (./lanes_again.bend, ./lanes_enter_again.bend). `new`: its first work in the epoch (./lanes_begin.bend,
# ./lanes_enter_first.bend). In both the two words that count are numbers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_enter.bend as E
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec

def Xs() -> Data:
  List<&2, U32>

# The piece among the notes
# -------------------------

def Split(+ns: H.Spots(), +q: Gc.Spot) -> Data:
  Sigma<&2, &2, H.Spots(), xs => Sigma<&2, &2, H.Spots(), ys => {ns == Ap.app(xs, Con{q, ys}) : H.Spots()}>>

def split.next(+x: Gc.Spot, +rest: H.Spots(), +q: Gc.Spot, h: Split(rest, q)) -> Split(Con{x, rest}, q):
  (+xs, (+ys, e)) = h
  (Con{x, xs}, (ys, Equal.cong(H.Spots(), H.Spots(), z => Con{x, z}, rest, Ap.app(xs, Con{q, ys}), e)))

# LEMMA: a place that is one of the notes is between the others
def split(ns: H.Spots(), +q: Gc.Spot, h: N.Notes.have(ns, q)) -> Split(ns, q):
  match ns h:
    case Nil{} e:
      Empty.absurd(Split(Nil{}, q), e)
    case Con{+x, +rest} Inl{+e}:
      (Nil{}, (rest, Equal.cong(Gc.Spot, H.Spots(), z => Con{z, rest}, x, q, e)))
    case Con{+x, +rest} Inr{t}:
      split.next(x, rest, q, split(rest, q, t))

# Begin
# -----

def Ran(+vs: Xs(), +v: Mm.Buffers, +o: U32, +u: Mm.Buffers) -> Data:
  K.P2(J.Runs(E.Begin(), vs, v, Eb.Out(o, vs), u), J.Sets(vs, Eb.Out(o, vs), [G.T()]))

def numbers(c: S.Cells, +l: Nat, s: S.Space, +k: Nat, h: Ec.Numbers(S.Cells.mem(c), s)) -> Ec.Numbers(S.Cells.mem(Ea.With(c, l, Ea.Blank(s, k))), Ea.Blank(s, k)):
  match c s:
    case S.Cells{_, _, _, _} S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      h

# LEMMA. h: `later`, with the words that the state has
def made(+n: Lr.Nums, +ms: Lw.Marks(), +l: Nat, +c: S.Cells, +s: S.Space, +k: Nat, +vs: Xs(), +v: Mm.Buffers, +m: U32, +lo: U32, +pc: U32, +rel: U32, +o: U32, +hm: S.Vars.has(vs, G.Me(), m), +nz: {U32.is_ne(m, 0) == True{} : Bool}, +kn: Le.Has.all(Fc.Known(lo, pc, rel), vs),
  +t: St.There(Ag.Ended(lo, pc), v), +u: St.There(Ea.Wrote(s, rel), St.After(Ag.Ended(lo, pc), v)), +st: J.Stands(l, c, s, v), +w: Lw.Words(S.Cells.mem(c), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(c), s),
  h: K.P2({Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, Le.Puts(Fc.Known(lo, pc, rel), vs), v) == Some{Me.St{Le.Puts(Cc.Frozen.vars(o, Cc.Known(rel)), Le.Puts(Fc.Known(lo, pc, rel), vs)), Ea.Begun(s, lo, pc, rel, v)}} : Maybe<&2, Me.St>}, S.Space.at(n, Ea.Begun(s, lo, pc, rel, v), Ea.Blank(s, k)))) ->
  K.P2(Ran(vs, v, o, Ea.Begun(s, lo, pc, rel, v)), K.P2(E.Has(n, ms, l, Ea.With(c, l, Ea.Blank(s, k)), Ea.Blank(s, k), Ea.Begun(s, lo, pc, rel, v)), Ec.Numbers(S.Cells.mem(Ea.With(c, l, Ea.Blank(s, k))), Ea.Blank(s, k)))):
  (+run, a) = h
  (Eb.begin(vs, v, Ea.Begun(s, lo, pc, rel, v), m, lo, pc, rel, o, hm, nz, kn, run), (Ea.again(n, ms, l, c, s, k, lo, pc, rel, v, t, u, st, w, a), numbers(c, l, s, k, nu)))

# LEMMA. a: `first`
def new(+n: Lr.Nums, +ms: Lw.Marks(), +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +k: Nat, +h: Nat, +b: Nat, +j: Nat, +d: Nat, +next: Nt.Wd, +vs: Xs(), +v: Mm.Buffers, +m: U32, +pc: U32, +rel: U32, +e: U32, +q: Nat, +o: U32,
  +hm: S.Vars.has(vs, G.Me(), m), +nz: {U32.is_ne(m, 0) == True{} : Bool}, +kn: Le.Has.all(Fc.Known(Cd.Low8(b), pc, rel), vs), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(b), q),
  +t: St.There(Fc.Freshed(Cd.Low8(b), pc, rel, e), v), +u: St.There(Be.Cleaned(Nat.add(Rt.Layout.start(Tune.layout()), b), Nat.add(d, b), Nat.add(Nat.add(h, Rt.Layout.start(Tune.layout())), b), rel), Be.Placed(b, pc, rel, e, v)),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{mm, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss}), +sh: Gc.Le(Rt.Layout.spare(Tune.layout()), h), +hj: Gc.Le(Nat.add(h, Rt.Layout.start(Tune.layout())), j), +w: Lw.Words(mm, n, ms, v, 1, 0n),
  a: K.P2({Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 0, 0, 0, Le.Puts(Fc.Known(Cd.Low8(b), pc, rel), vs), v) == Some{Me.St{Le.Puts(Cc.Frozen.vars(o, Cc.Known(rel)), Le.Puts(Fc.Known(Cd.Low8(b), pc, rel), vs)), Be.Begun(Tune.layout(), h, d, b, pc, rel, e, v)}} : Maybe<&2, Me.St>},
    S.Space.at(n, Be.Begun(Tune.layout(), h, d, b, pc, rel, e, v), Ef.Mine(k, h, b, j, next)))) ->
  K.P2(Ran(vs, v, o, Be.Begun(Tune.layout(), h, d, b, pc, rel, e, v)), Ef.Out(n, ms, mm, shown, xs, ys, ss, l, b, Ef.Mine(k, h, b, j, next), Be.Begun(Tune.layout(), h, d, b, pc, rel, e, v))):
  (+run, s) = a
  (Eb.begin(vs, v, Be.Begun(Tune.layout(), h, d, b, pc, rel, e, v), m, Cd.Low8(b), pc, rel, o, hm, nz, kn, run), Ef.first(n, ms, mm, shown, xs, ys, ss, l, k, h, b, j, d, next, pc, rel, e, v, q, fq, pg, le, t, u, fine, sh, hj, w, s))
