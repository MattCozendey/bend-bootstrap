# A call of a lane goes on by Flow: the statements
# ================================================
#
# N.Lane.goes says of a lane that it was at the call c, j turns ago. What a lane comes to next stands on two laws. Block.law is proven in lane_law.bend; Turns.law is UNFINISHED: the statement only.
#   Block.law   the function of the call runs in Native, in the memory of a lane, up to the next call d, as Flow does. The law `block` of ../../../../Compiler/Select/proofs/sim_spec.bend says this
#               for a memory with the places of Rt.Layout and no shown cell. A lane has places of its own, cells that are shown, frames that it watches, and the collector of
#               ../../../../Compiler/Runtime/lanes.bend
#   Turns.law   this run of Native is some turns of the machine on the slice. ../../Link/proofs says it for one lane, with Lr.Is for each word of the memory: a header has no flags of forks there

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../../../Compiler/Native/proofs/logged.bend as Ng
import ./lane_ruled.bend as Ru
import ./lane_named.bend as Nm
import ./lanes_apart.bend as Ap
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_last.bend as La
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Select/impl.bend as Sl
import ./lane_twice.bend as Tw

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# A lane in Native
# ----------------

# What stays while a function runs: q: its places; us: its registers behind the first eight; ks: the cells that are shown and all other places where it never writes, but for the bottom frame; w: where its watched frames
# are, x: how many words of roots a collection may not have; far: how many pages the whole memory has, for a lane that has only a piece of it
type Where is Data:
  Where{q: R.Places, us: Words(), ks: Spots(), w: Nat, x: Nat, far: Maybe<&2, Nat>}

# What the machine sees of the memory. A shown cell may lie past the end of the piece, so a load asks the whole memory. A lane with a piece gets no more pages: the most that it may have
# stays that of the piece, which the piece has. The engine g of the piece is what the collector counts with
def Far.eng(far: Maybe<&2, Nat>, +g: Hp.Eng) -> Hp.Eng:
  match far:
    case None{}:
      g
    case Some{+n}:
      Hp.Eng{n, Hp.Eng.max(g), Hp.Eng.oks(g)}

# the words before it are those of the runtime: a turn may write there, so no shown cell is there. The bottom frame is there too, and it stays as in Native
def Low() -> Nat:
  32n

# the shown cells and the piece are in the whole memory
def Far.fine(far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Spots()) -> Data:
  match far:
    case None{}:
      Ap.Within(ks, Low(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
    case Some{+n}:
      Gc.And({Hp.Eng.pages(g) == Hp.Eng.max(g) : Nat}, Gc.And(Gc.Le(Hp.Eng.pages(g), n), Ap.Within(ks, Low(), Nat.mul(n, Nt.Page.words()))))

# the functions of a program for lanes: those of Fix.fs with the runtime of a lane
def Lane.fs(x: Ss.Fix) -> List<&2, Nt.Fun>:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      F.Prog.whole(Rl.Runtime.funs(y), st, ps)

def Lane.state(p: Where, h: Ss.Here) -> Nt.State:
  match p h:
    case Where{_, us, _, _, _, far} Ss.Here{m, r, +g, _, _}:
      Lm.St(m, r, Far.eng(far, g), us)

# the trees ys are xs, but where the memory m has flat arrays for them
def Stands(+xs: Gc.Tree, +ys: Gc.Tree, +m: Words()) -> Data:
  Gc.Alt({xs == ys : Gc.Tree}, Hp.Ex(List<&2, A.Blk>, ds => Gc.And(Ah.Dir.of(m, ds), A.Rep(ds, xs, ys))))

# h is the memory of the lane, and its watched frames hold the trees zs. As Ss.Here.tight
def Lane.tight(x: Ss.Fix, p: Where, h: Ss.Here, +zs: Gc.Tree) -> Data:
  match x p h:
    case Ss.Fix{+y, +lq, +max, _, _} Where{+q, +us, +ks, +w, +k, +far} Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)), Gc.And(Hp.Ex(Gc.Tree, ys => Gc.And(Stands(zs, ys, m), Lc.Space(y, q, lq, ks, w, k, m, r, g, new, old, Nil{}, Gc.Tree.nil{}, ys))),
        Gc.And(Far.fine(far, g, ks), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Ah.Flats(m, max), Gc.Regs.room(r, 0n))))))

# the words ws hold the trees xs. As S.Holds.all: a word of a flat array stands for its tree
def Sees.each(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words()) -> Data:
  match xs ws:
    case Gc.Tree.nil{} Nil{}:
      Unit
    case Gc.Tree.con{+x, rest} Con{+w, more}:
      Gc.And(Ah.Stand.of(Sh.Sees.at(x, m, new, old, ks, Gc.At.word{w}), y => Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), m, x), Sees.each(rest, m, new, old, ks, more))
    case _ _:
      Empty

def Lane.all(p: Where, h: Ss.Here, +xs: Gc.Tree, +ws: Words()) -> Data:
  match p h:
    case Where{_, _, +ks, _, _, _} Ss.Here{+m, _, _, +new, +old}:
      Sees.each(xs, m, new, old, ks, ws)

# the words where the lane never writes are the same in both
def Lane.stays(p: Where, h: Ss.Here, k: Ss.Here) -> Data:
  match p h k:
    case Where{_, _, +ks, _, _, _} Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      Sh.Stays(ks, m, n)

# The run of o with the words ws and n steps comes to o2 with the words us and the memory k, and j steps are left. That both have the same result would not be enough: another call may have it too
def Goes.on(+x: Ss.Fix, +p: Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Words(), +j: Nat, +o2: Ss.Go, +us: Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Fn, g => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({Nt.Fun.code(Nt.Fun.find(Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>},
    Gc.And({Ss.Go.fn(o2) == Some{g} : Maybe<&2, Nt.Fn>}, Ps.Passes(n, c, ws, Lane.state(p, h), Lane.fs(x), Ps.Stop{j, g, us, Lane.state(p, k)})))))))

# as Ss.Is.call: the run of o0 with the words ws0 and n0 steps, from the memory h, comes to the point where the lane makes the call c in the memory k, with the words ws. A collection may have dropped the last ones of its watched frames: i are left
def Calls.at(+x: Ss.Fix, +p: Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +k: Ss.Here, +i: Nat, +n0: Nat, +o0: Ss.Go, +ws0: Words()) -> Data:
  Gc.And(Goes.on(x, p, h, n0, o0, ws0, n, o, ws, k),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Lane.tight(x, p, k, Lc.take(i, zs)), Gc.And(Lane.all(p, k, Ss.Call.trees(c), ws),
      Gc.And(Lane.stays(p, h, k), {Ss.Call.is_good(c) == True{} : Bool})))))

# how many of its watched frames a lane keeps on the way from the call c: all, or after a collection the first ones, as many as there is place for beside the words of c
def Kept(p: Where, +c: Ss.Call, +zs: Gc.Tree, +i: Nat) -> Data:
  match p:
    case Where{_, _, _, _, +k, _}:
      Gc.Alt({i == Gc.Tree.count(zs) : Nat}, {i == Lq.Keep(k, Gc.Tree.count(Ss.Call.trees(c)), Gc.Tree.count(zs)) : Nat})

# The same cells
# --------------
#
# The machine compares pointers to frames, so the trees are not enough: the next call has the cells of the frames that waited. ss: how a collection moved the pointers, and nothing when there was none

# the word w of a frame, and those of the n frames below it
def Downs(n: Nat, +m: Words(), +w: Nt.Wd) -> Words():
  match n:
    case 0n:
      [w]
    case 1n+p:
      Con{w, Downs(p, m, N.Frame.next(m, w))}

def Moved(+ss: Gw.Steps(), ws: Words()) -> Words():
  match ws:
    case Nil{}:
      Nil{}
    case Con{+w, rest}:
      Con{Gw.Steps.word(ss, w), Moved(ss, rest)}

# the frames that wait while the function of the call c runs, and the word of the first one: a frame that gets its value is taken
def Call.below(c: Ss.Call) -> S.Frames():
  match c:
    case Ss.Call.done{_}:
      Nil{}
    case Ss.Call.block{_, _, _, fs}:
      fs
    case Ss.Call.eval{_, fs}:
      fs
    case Ss.Call.apply{_, _, _, fs}:
      fs
    case Ss.Call.call{_, _, _, _, fs}:
      fs

def Call.under(c: Ss.Call, +m: Words(), +w: Nt.Wd) -> Nt.Wd:
  match c:
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      N.Frame.next(m, w)
    case _:
      w

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# from the call c in the memory m to the call d in the memory n: the i watched words point to the same cells as before, and so do the frames of d where those that waited are
def Same.cells(+ws0: Nat, +i: Nat, +c: Ss.Call, +ws: Words(), +m: Words(), +d: Ss.Call, +us: Words(), +n: Words()) -> Data:
  Hp.Ex(Gw.Steps(), ss => Gc.And(Gc.Le(Len(Call.below(c)), Len(S.Call.frames(d))), Gc.And({Hp.Mem.words(i, n, 1n+ws0) == Moved(ss, Hp.Mem.words(i, m, 1n+ws0)) : Words()},
    {Downs(Len(Call.below(c)), n, N.Frame.down(Nat.sub(Len(S.Call.frames(d)), Len(Call.below(c))), n, N.Call.word(d, us))) == Moved(ss, Downs(Len(Call.below(c)), m, Call.under(c, m, N.Call.word(c, ws)))) : Words()})))

def Cells.same(p: Where, h: Ss.Here, +i: Nat, +c: Ss.Call, +ws: Words(), +d: Ss.Call, +us: Words(), k: Ss.Here) -> Data:
  match p h k:
    case Where{_, _, _, +w, _, _} Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      Same.cells(w, i, c, ws, m, d, us, n)

# the cells of two words are two
def Apart(w: Nt.Wd, x: Nt.Wd) -> Data:
  match w x:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _}:
      {Nat.is_eq(a, b) == False{} : Bool}
    case _ _:
      Unit

# no word of xs points to the cell of w
def Lacks(xs: Words(), +w: Nt.Wd) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Apart(w, x), Lacks(rest, w))

# from the call c to the call d, whose frames have the word w2, in the memory n: when d has more frames than waited, its last one is a new one, and it is none of the i watched ones
def Frames.new(+ws0: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +w2: Nt.Wd, +n: Words()) -> Data:
  Gc.Alt(Gc.Le(Len(S.Call.frames(d)), Len(Call.below(c))), Lacks(Hp.Mem.words(i, n, 1n+ws0), w2))

def Cells.new(p: Where, +i: Nat, +c: Ss.Call, +d: Ss.Call, +us: Words(), k: Ss.Here) -> Data:
  match p k:
    case Where{_, _, _, +w, _, _} Ss.Here{+n, _, _, _, _}:
      Frames.new(w, i, c, d, N.Call.word(d, us), n)

# The last function on the way
# ---------------------------
#
# A lane that has made a frame on its way is at no start of a function before its next call: only the last function on the way makes frames, and these are frames of the next call

# the function f with the words ws has the code c
def Code.is(+x: Ss.Fix, +f: Nt.Fn, +ws: Words(), +c: Nt.Ins) -> Data:
  {Nt.Fun.code(Nt.Fun.find(Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}

# from the function f to the function f1, by no step or by some functions that make no frame: Rt.collect alone, or this one and f again (Tw.Two)
def Without(+x: Ss.Fix, +p: Where, +n: Nat, +f: Nt.Fn, +ws: Words(), +h: Ss.Here, +j: Nat, +f1: Nt.Fn, +us: Words(), +k: Ss.Here) -> Data:
  Gc.Alt(Gc.And({n == j : Nat}, Gc.And({f == f1 : Nt.Fn}, Gc.And({ws == us : Words()}, {h == k : Ss.Here}))),
    Hp.Ex(Nt.Ins, c => Gc.And(Code.is(x, f, ws, c), Gc.And(Pc.Passes(La.Frames.only(Nil{}), n, c, ws, Lane.state(p, h), Lane.fs(x), Ps.Stop{j, f1, us, Lane.state(p, k)}), Tw.Two(Lane.fs(x), n, f, c, ws, Lane.state(p, h), j, f1, us, Lane.state(p, k))))))

def Here.mem(k: Ss.Here) -> Words():
  match k:
    case Ss.Here{m, _, _, _, _}:
      m

# the run of the code c with n steps makes the frames as, in this order, and goes on with the jump g
def Noted(+as: List<&2, Nat>, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +g: Nt.Res) -> Data:
  Hp.Ex(Nt.Res, r => Gc.And({Ng.run(n, c, ws, s, fs) == Ng.Logs(as, r) : Nt.Res}, {Ru.Hop(r, fs) == g : Nt.Res}))

# The run of o with the words ws, which comes to o2 with the words us in the memory k where the call d is, comes there from a function f1 at once. f1 makes frames of d alone, above those that waited at the call c where the run begins, and what is before it makes none
def Next.call(+x: Ss.Fix, +p: Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Words(), +c: Ss.Call, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us: Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Fn, f2 => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Words(), vs => Hp.Ex(Ss.Here, h1 => Hp.Ex(Nt.Ins, b => Hp.Ex(List<&2, Nat>, as =>
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}), Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1), Gc.And(Code.is(x, f1, vs, b),
      Gc.And({Hc.run(La.Frames.only(as), j1, b, vs, Lane.state(p, h1), Lane.fs(x)) == Ho.tail(j, f2, us, Lane.state(p, k)) : Nt.Res}, Gc.And(Noted(as, j1, b, vs, Lane.state(p, h1), Lane.fs(x), Ho.tail(j, f2, us, Lane.state(p, k))), La.News(as, d, Here.mem(k), N.Call.word(d, us), Len(Call.below(c))))))))))))))))

# the last function of a run that ends with r, as Ho.run says it
def Last.is(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Ho.done(w, s)
    case r0:
      r0

# The code c ends the run with r: at once, or it goes on with Rt.output, which does (a block that finds that a word does not hold its number: it may have made a frame before). Rt.output is no start of N.Enters
def Quits.with(+x: Ss.Fix, +p: Where, +j: Nat, +c: Nt.Ins, +vs: Words(), +h: Ss.Here, +r: Nt.Res) -> Data:
  Gc.Alt({Ho.run(j, c, vs, Lane.state(p, h), Lane.fs(x)) == Last.is(r) : Nt.Res}, Hp.Ex(Nat, i => Hp.Ex(Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Ins, d =>
    Gc.And({Ho.run(j, c, vs, Lane.state(p, h), Lane.fs(x)) == Ho.tail(i, Nt.Fn.rt{Sl.Rt.output()}, us, Lane.state(p, k)) : Nt.Res}, Gc.And(Code.is(x, Nt.Fn.rt{Sl.Rt.output()}, us, d), {Ho.run(i, d, us, Lane.state(p, k), Lane.fs(x)) == Last.is(r) : Nt.Res})))))))

# the run ends with r before a next call: no function before the one that ends it makes a frame
def Next.end(+x: Ss.Fix, +p: Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Words(), vs => Hp.Ex(Ss.Here, h1 => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1),
    Gc.And(Code.is(x, f1, vs, c), Quits.with(x, p, j1, c, vs, h1, r))))))))))

# or there is no function o for so many words. No lane is at such a call: a run comes only to a function that is there (Goes.on)
def Ends.last(+x: Ss.Fix, +p: Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Words(), +r: Nt.Res) -> Data:
  Gc.Alt(Next.end(x, p, h, n, o, ws, r), Hp.Ex(Nt.Fn, f => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Nt.Fun.code(Nt.Fun.find(Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>})))

def Is.next(+x: Ss.Fix, +p: Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(Kept(p, c, zs, i), Gc.And(Gc.And(Cells.same(p, h, i, c, ws, d, us, k), Cells.new(p, i, c, d, us, k)), Next.call(x, p, h, n, o, ws, c, d, j, o2, us, k))), Calls.at(x, p, h, zs, d, j, o2, us, k, i, n, o, ws))))))

# as Rd.Round.next: Flow gets to a state s, whose next step is the call d
def Ends.call(+x: Ss.Fix, +p: Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Th.Ends.in(s, d), Gc.And(Rd.Fuel(n, 3n, j), Is.next(x, p, h, zs, c, d, j, n, o, ws)))))))))

# as Rd.Round.pass: Flow is where it was, and c goes over into d. Rt.eval, Rt.apply and Rt.call do this, and not often without a step of Flow: the rank of d is less
def Ends.pass(+x: Ss.Fix, +p: Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Rd.Fuel(n, 3n, j), Is.next(x, p, h, zs, c, d, j, n, o, ws)))))))

# What does not change in a program for lanes: nothing is known of its memory, the places are apart from the first words, and it has fewer functions for its start than the runtime leaves names for
def Fix.lanes(x: Ss.Fix) -> Data:
  match x:
    case Ss.Fix{+y, +q, _, +st, _}:
      Gc.And({q == Gc.Lim.none{} : Gc.Lim}, Gc.And(Rv.Wide(y), Gc.And(Gc.Le(8n, Rt.Layout.old(y)), Gc.Le(Nat.add(Fs.Prog.start(), List.length(&2, Fl.Block, st)), Rl.Back.fn(0n)))))

def Far.small(far: Maybe<&2, Nat>) -> Data:
  match far:
    case None{}:
      Unit
    case Some{+n}:
      Gc.Le(n, U32.to_nat(Gc.Pages.most()))

# each tree is that of a frame
def Watches(zs: Gc.Tree) -> Data:
  match zs:
    case Gc.Tree.nil{}:
      Unit
    case Gc.Tree.con{Gc.Tree.cell{t, _, _}, rest}:
      Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, Watches(rest))
    case _:
      Empty

# and in a lane: the most words of roots that a collection may not have (Where.is), as many frames as the watch area has words for, which are frames, and no flat array in their trees
def Where.fine(p: Where, +zs: Gc.Tree) -> Data:
  match p:
    case Where{_, _, _, _, +k, +far}:
      Gc.And(Gc.Le(k, 24n), Gc.And(Far.small(far), Gc.And(Gc.Le(Gc.Tree.count(zs), 958n), Gc.And(Watches(zs), Ak.Pure(zs)))))

# LAW, proven in lane_law.bend: as the law `round` of ../../../../Compiler/Select/proofs/sim_round.bend, for a lane: each call but the last one of a turn runs until the next one, or stops, as Flow does. b: the steps that are enough.
# Nothing is asked of the answers of the engine in h: the next call is for these answers. Next.call and Ends.last: which functions on the way make frames
def Block.law() -> Type:
  @+x: Ss.Fix -> @+p: Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+c: Ss.Call -> @+ws: Words() -> @+o: Ss.Go -> @+n: Nat -> @+b: Nat -> Nm.Fix.fine(x) -> Fix.lanes(x) -> Where.fine(p, zs) -> Ss.T(Rd.Call.goes(c)) -> {Ss.Call.is_good(c) == True{} : Bool} ->
    Lane.tight(x, p, h, zs) -> Lane.all(p, h, Ss.Call.trees(c), ws) -> {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} -> {b == Nat.add(3n, Gc.Steps(Ss.Fix.max(x))) : Nat} ->
      Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Gc.And(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Go.run(n, o, ws, Lane.state(p, h), Lane.fs(x))), Ends.last(x, p, h, n, o, ws, Ss.Go.run(n, o, ws, Lane.state(p, h), Lane.fs(x)))),
        Gc.Alt(Ss.Ends.more(b, n, Ss.Go.run(n, o, ws, Lane.state(p, h), Lane.fs(x))), Gc.Alt(Gc.And(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Go.run(n, o, ws, Lane.state(p, h), Lane.fs(x))), Ends.last(x, p, h, n, o, ws, Ss.Go.run(n, o, ws, Lane.state(p, h), Lane.fs(x)))),
          Gc.Alt(Ends.call(x, p, h, zs, c, n, o, ws), Ends.pass(x, p, h, zs, c, n, o, ws))))))

# The same in the module
# ----------------------

# the places of a space, as Native has them, and its cells
def Space.places(s: S.Space) -> R.Places:
  match s:
    case S.Space{start, lim, _, old, _, _}:
      R.Places{start, lim, old}

def Space.here(s: S.Space, +m: Words(), +g: Hp.Eng) -> Ss.Here:
  match s:
    case S.Space{_, _, _, _, r, S.Lay{new, old}}:
      Ss.Here{m, r, g, new, old}

# without the places that have no word: the old space of the first lane may be empty at the end of the memory
def Some.words(ps: Spots()) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{_, 0n}, rest}:
      Some.words(rest)
    case Con{Gc.Spot{a, 1n+n}, rest}:
      Con{Gc.Spot{a, 1n+n}, Some.words(rest)}

def Here.eng(h: Ss.Here) -> Hp.Eng:
  match h:
    case Ss.Here{_, _, g, _, _}:
      g

# the lane l has the places of s
def Where.is(+l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Where) -> Data:
  match s p:
    case S.Space{+start, +lim, +base, +old, _, _} Where{+q, _, +ks, +w, +x, +far}:
      Gc.And({q == R.Places{start, lim, old} : R.Places}, Gc.And({ks == Some.words(N.Lane.apart(l, y, cs)) : Spots()}, Gc.And({Nat.add(w, S.Watch.words()) == base : Nat}, Gc.And(Gc.Le(x, 24n),
        Gc.Alt(Gc.And({l == 0n : Nat}, Gc.And({far == None{} : Maybe<&2, Nat>}, {base == Rt.Layout.start(y) : Nat})), Gc.And(Gc.Le(1n, l), Gc.And(Hp.Ex(Nat, n => {far == Some{n} : Maybe<&2, Nat>}), Gc.Le(Nat.add(960n, Rt.Layout.start(y)), base))))))))

# the function has made no array. In the module a lane other than the first one gives up in place of that: this is no part of the law
def Same.arrays(+l: Nat, h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      Gc.Alt({l == 0n : Nat}, {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd})

# What the lane pushed on its way waits at the call d. hs: the pointers to the forks that it pushed, from the first one on, in halves; w: the word of the frames of d, in the memory m. Each is
# the word in the chain of these frames, and each is above the one before: k is how many frames that one has with those below it
def Forks.at(hs: N.Halfs(), +n: Lr.Nums, +d: Ss.Call, +m: Words(), +w: Nt.Wd, +k: Nat) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{N.Half{+lo, +hi}, rest}:
      Hp.Ex(Fl.Frame, f => Hp.Ex(S.Frames(), fs => Gc.And(N.On(S.Call.frames(d), Con{f, fs}), Gc.And(Gc.Le(k, List.length(&2, Fl.Frame, fs)),
        Gc.And(Lr.Is(n, N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, S.Call.frames(d)), 1n+List.length(&2, Fl.Frame, fs)), m, w), lo, hi), Forks.at(rest, n, d, m, w, 1n+List.length(&2, Fl.Frame, fs)))))))

# LAW, open: when the function of the call c in Native comes to the call d, so do some turns of the machine on the slice v. One of them may be a question to the host, for more memory, and those
# with a mark do the work of a scan in bulk
def Turns.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Words() -> @+o: Ss.Go -> @+n: Nat -> @+d: Ss.Call -> @+j: Nat ->
    @+w: Nt.Wd -> @+o2: Ss.Go -> @+vs: Words() -> @+k: Ss.Here -> @+i: Nat -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()} -> N.Prog.calls(g, l, c, w, z, v, cs, s) -> Where.is(l, N.Prog.layout(g), cs, s, p) ->
      Lane.tight(x, p, Space.here(s, S.Cells.mem(cs), e), zs) -> Lane.all(p, Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws) -> {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} -> Gc.Lt(j, n) ->
        Calls.at(x, p, Space.here(s, S.Cells.mem(cs), e), zs, d, j, o2, vs, k, i, n, o, ws) -> Same.arrays(l, Space.here(s, S.Cells.mem(cs), e), k) ->
          Hp.Ex(Nat, i2 => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Words(), m => Hp.Ex(S.Space, s2 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.Le(1n, i2), Gc.And(N.Walk(i2, N.Prog.two(g), z, v, z2, u, hs),
            Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), {k == Space.here(s2, m, Here.eng(k)) : Ss.Here}), Gc.And(Forks.at(hs, N.Prog.nums(g), d, m, w2, 0n), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)))))))))))))
