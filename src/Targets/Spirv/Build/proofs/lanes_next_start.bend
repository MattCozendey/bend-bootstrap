# lanes_next_start.bend: the lane starts its next call, as the state says it
#
# LEMMA start: from Next of lanes_next_joined.bend (the lane stands at e in the slice v that it saves) to Start.now of lanes_lane_call.bend. xs: what the task noted before the jump, ys: the forks that the lane noted on the way.
# The words of the task that the jump itself writes are the premise Counts, and the word 21 is the premise Joins

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Sq
import ./lanes_next_frames.bend as Nf
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_next_watched.bend as Nw
import ./lanes_next_watch.bend as Wa
import ./lanes_next_joined.bend as Jo
import ./lanes_next_opens.bend as Nx
import ./lanes_next_on.bend as On
import ./lanes_words.bend as Lw

def Es() -> Data:
  List<&2, S.Entry>

def Notes() -> Data:
  List<&2, S.Noted>

def app(xs: Notes(), +zs: Notes()) -> Notes():
  List.append(&2, S.Noted, xs, zs)

def put(xs: Nw.Lists(), +ys: Nw.Lists()) -> Nw.Lists():
  List.append(&2, S.Frames(), xs, ys)

# The list
# --------

def noted.app(xs: Notes(), +zs: Notes()) -> {S.Watched.noted(app(xs, zs)) == put(S.Watched.noted(xs), S.Watched.noted(zs)) : Nw.Lists()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{+f, +fs}, +rest}:
      Equal.cong(Nw.Lists(), Nw.Lists(), t => Con{Con{f, fs}, t}, S.Watched.noted(app(rest, zs)), put(S.Watched.noted(rest), S.Watched.noted(zs)), noted.app(rest, zs))

def entries.app(es: Es(), +xs: Nw.Lists(), +ys: Nw.Lists()) -> {S.Watched.entries(es, put(xs, ys)) == put(S.Watched.entries(es, xs), ys) : Nw.Lists()}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +more}:
      Equal.cong(Nw.Lists(), Nw.Lists(), t => Con{S.Entry.watch(e), t}, S.Watched.entries(more, put(xs, ys)), put(S.Watched.entries(more, xs), ys), entries.app(more, xs, ys))

def own.app(own: Maybe<&2, S.Own>, b: Bool, +xs: Nw.Lists(), +ys: Nw.Lists()) -> {S.Watched.own(own, b, put(xs, ys)) == put(S.Watched.own(own, b, xs), ys) : Nw.Lists()}:
  match own b:
    case None{} _:
      {==}
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} True{}:
      {==}
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} False{}:
      {==}

def frames.app(+own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: Notes(), +zs: Notes()) -> {Nx.Frames(own, e, es, app(xs, zs)) == put(Nx.Frames(own, e, es, xs), S.Watched.noted(zs)) : Nw.Lists()}:
  %Equal.sym(Nw.Lists(), S.Watched.noted(app(xs, zs)), put(S.Watched.noted(xs), S.Watched.noted(zs)), noted.app(xs, zs)) : {S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, _)) == put(Nx.Frames(own, e, es, xs), S.Watched.noted(zs)) : Nw.Lists()}
  %Equal.sym(Nw.Lists(), S.Watched.entries(es, put(S.Watched.noted(xs), S.Watched.noted(zs))), put(S.Watched.entries(es, S.Watched.noted(xs)), S.Watched.noted(zs)), entries.app(es, S.Watched.noted(xs), S.Watched.noted(zs))) : {S.Watched.own(own, S.Call.is_own(own, e), _) == put(Nx.Frames(own, e, es, xs), S.Watched.noted(zs)) : Nw.Lists()}
  own.app(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(xs)), S.Watched.noted(zs))

# The count
# ---------

def noted.many(xs: Notes()) -> {Nw.Many(S.Watched.noted(xs)) == No.Count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{+f, +fs}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Nw.Many(S.Watched.noted(rest)), No.Count(rest), noted.many(rest))

def entries.many(es: Es(), +xs: Notes()) -> {Nw.Many(S.Watched.entries(es, S.Watched.noted(xs))) == Nat.add(List.length(&2, S.Entry, es), No.Count(xs)) : Nat}:
  match es:
    case Nil{}:
      noted.many(xs)
    case Con{+e, +more}:
      Equal.cong(Nat, Nat, n => 1n+n, Nw.Many(S.Watched.entries(more, S.Watched.noted(xs))), Nat.add(List.length(&2, S.Entry, more), No.Count(xs)), entries.many(more, xs))

def many.of(own: Maybe<&2, S.Own>, b: Bool, +es: Es(), +xs: Notes()) -> {Nw.Many(S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(xs)))) == N.Task.count(own, es, xs) : Nat}:
  match own b:
    case None{} _:
      entries.many(es, xs)
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} True{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nw.Many(S.Watched.entries(es, S.Watched.noted(xs))), Nat.add(List.length(&2, S.Entry, es), No.Count(xs)), entries.many(es, xs))
    case Some{S.Own{+i, S.Offer{+f, +r}, +fs}} False{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nw.Many(S.Watched.entries(es, S.Watched.noted(xs))), Nat.add(List.length(&2, S.Entry, es), No.Count(xs)), entries.many(es, xs))

def count.app(+own: Maybe<&2, S.Own>, +es: Es(), +xs: Notes(), +zs: Notes()) -> {Nat.add(N.Task.count(own, es, xs), No.Count(zs)) == N.Task.count(own, es, app(xs, zs)) : Nat}:
  +a = {Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)) : Nat}
  %Equal.sym(Nat, No.Count(app(xs, zs)), Nat.add(No.Count(xs), No.Count(zs)), K.len.app(S.Noted, xs, zs)) : {Nat.add(Nat.add(a, No.Count(xs)), No.Count(zs)) == Nat.add(a, _) : Nat}
  K.add.assoc(a, No.Count(xs), No.Count(zs))

# The premises
# ------------

# the words of the entries and of the own offer in the slice, and how many frames the task watches
def Counts(+own: Maybe<&2, S.Own>, +es: Es(), +xs: Notes(), +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(N.Entries.count(v, two, S.Own.count(own), es), Gc.And(S.Link.is(v, two, 20, Gr.U(Nat.add(N.Task.count(own, es, xs), No.Halfs.len(ys)))), Gc.And(S.Own.at(own, v, two), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))))))

# what the call e gives its value to, whatever the forks of the way are
def Joins(+own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: Notes(), +ys: N.Halfs(), +kd: Nat, +v: Mm.Buffers, +two: Nat) -> Type:
  @+zs: Notes() -> {No.Halfs.len(ys) == No.Count(zs) : Nat} -> N.Noted.fine(zs, e, kd) -> Gc.And(N.Join.now(v, two, e, S.Call.is_own(own, e), Nx.Frames(own, e, es, app(xs, zs))), N.Join.given(v, two, es))

def words(+own: Maybe<&2, S.Own>, +e: Ss.Call, +w: Nt.Wd, +es: Es(), +xs: Notes(), +zs: Notes(), +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +k: H.Mem(), +shown: H.Spots(), +s: S.Space, +len: {No.Halfs.len(ys) == No.Count(zs) : Nat}, c: Counts(own, es, xs, ys, v, two),
  j: Gc.And(N.Join.now(v, two, e, S.Call.is_own(own, e), Nx.Frames(own, e, es, app(xs, zs))), N.Join.given(v, two, es)), r: N.Room.now(k, s, Nat.add(Nw.Many(Nx.Frames(own, e, es, xs)), No.Count(zs))),
  +h: N.Watched.at(put(Nx.Frames(own, e, es, xs), S.Watched.noted(zs)), k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e)))) -> Nx.Words(own, e, w, es, app(xs, zs), v, two, k, shown, s):
  match c:
    case Tuple{a, Tuple{b, d}}:
      +g = {(%Equal.sym(Nw.Lists(), Nx.Frames(own, e, es, app(xs, zs)), put(Nx.Frames(own, e, es, xs), S.Watched.noted(zs)), frames.app(own, e, es, xs, zs)) : N.Watched.at(_, k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e))); h) : N.Watched.at(Nx.Frames(own, e, es, app(xs, zs)), k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e)))}
      ((a, ((%count.app(own, es, xs, zs) : S.Link.is(v, two, 20, Gr.U(_)); (%len : S.Link.is(v, two, 20, Gr.U(Nat.add(N.Task.count(own, es, xs), _))); b)), d)),
        ((j, (%count.app(own, es, xs, zs) : N.Room.now(k, s, _); (%many.of(own, S.Call.is_own(own, e), es, xs) : N.Room.now(k, s, Nat.add(_, No.Count(zs))); r))),
          (Wa.holds.of(Nx.Frames(own, e, es, app(xs, zs)), k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e)), g), Wa.points.of(Nx.Frames(own, e, es, app(xs, zs)), k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e)), g))))

# The start
# ---------

def Of(g: N.Prog, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +s: S.Space, cs: S.Cells, +m1: H.Mem(), +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +kd: Nat) -> Data:
  match g cs:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cells{_, +shown, +notes, +ss}:
      Jo.Next(n, ms, top, two, l, e, w, x, s, shown, notes, ss, m1, v, xs, ys, kd)

# what the task noted before the jump is there at e too, below the forks of the way
def Olds(+e: Ss.Call, +xs: Notes(), +k0: Nat) -> Type:
  @+zs: Notes() -> N.Noted.fine(zs, e, On.Deep(xs, k0)) -> N.Noted.fine(app(xs, zs), e, k0)

# cp: the last word of the room of the watched frames, of the space that the lane has then
def start.with(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ds: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: Notes(), +ys: N.Halfs(), +s: S.Space, +m1: H.Mem(), +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers,
  re: S.Records.at(es, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s)}), sl: Nx.Slice(N.Prog{bs, n, y, top, two, ms}, ep, said, ds, l, own, es, v), st: S.Cpu.stands(x, v), ct: Counts(own, es, xs, ys, v, two), jn: Joins(own, e, es, xs, ys, On.Deep(xs, N.Entries.deep(es, S.Own.depth(own))), v, two), ol: Olds(e, xs, N.Entries.deep(es, S.Own.depth(own))), cp: Se.Cap.now(l, s, v, two),
  h: Jo.Next(n, ms, top, two, l, e, w, x, s, shown, notes, ss, m1, v, Nx.Frames(own, e, es, xs), ys, On.Deep(xs, N.Entries.deep(es, S.Own.depth(own))))) ->
  Lc.Start.now(N.Prog{bs, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s)}, ds, l, own, e, es):
  match h:
    case Tuple{+r, Tuple{+zs, Tuple{+k, Tuple{Tuple{Tuple{sn, se}, Tuple{ca, sy}}, Tuple{Tuple{+nf, +len}, Tuple{rm, wa}}}}}}:
      Nx.start(N.Prog{bs, n, y, top, two, ms}, ep, said, S.Cells{m0, shown, notes, ss}, ds, l, own, e, es, app(xs, zs), s, m1, k, w, x, r, v, re, sy, sl, ca, (sn, (st, se)), cp, ol(zs)(nf),
        words(own, e, w, es, xs, zs, ys, v, two, k, shown, s, len, ct, jn(zs)(len)(nf), rm, wa))

# LEMMA
def start(g: N.Prog, +ep: U32, +said: List<&2, Nat>, cs: S.Cells, +ds: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: Notes(), +ys: N.Halfs(), +s: S.Space, +m1: H.Mem(), +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers,
  re: S.Records.at(es, Nx.Now(l, cs, m1, s)), sl: Nx.Slice(g, ep, said, ds, l, own, es, v), st: S.Cpu.stands(x, v), ct: Counts(own, es, xs, ys, v, N.Prog.two(g)), jn: Joins(own, e, es, xs, ys, On.Deep(xs, N.Entries.deep(es, S.Own.depth(own))), v, N.Prog.two(g)), ol: Olds(e, xs, N.Entries.deep(es, S.Own.depth(own))), cp: Se.Cap.now(l, s, v, N.Prog.two(g)),
  h: Of(g, l, e, w, x, s, cs, m1, v, Nx.Frames(own, e, es, xs), ys, On.Deep(xs, N.Entries.deep(es, S.Own.depth(own))))) -> Lc.Start.now(g, ep, said, Nx.Now(l, cs, m1, s), ds, l, own, e, es):
  match g cs:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cells{+m0, +shown, +notes, +ss}:
      start.with(bs, n, y, top, two, ms, ep, said, m0, shown, notes, ss, ds, l, own, e, es, xs, ys, s, m1, w, x, v, re, sl, st, ct, jn, ol, cp, h)
