# What Named of ./lanes_behind_put.bend needs, from the words of the task
# =======================================================================
#
# The Join word of the lane is 0, so the lane does not watch its own call, and the last frame that it watches waits below the call c. By the order of the entries (Nest) so do all of them. LEMMA named: with the facts of the next call e (the
# lane does not run its own call there, its words fit a frame), Named holds.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_low.bend as Lo
import ./lanes_behind_put.bend as Pu
import ./lanes_block.bend as Bl
import ./lanes_joins_alike.bend as Ja
import ./lanes_jump_fine.bend as F
import ./lanes_next_done.bend as Dn
import ./lanes_next_means.bend as Me2
import ./lanes_next_notes.bend as No
import ./lanes_next_opens.bend as Nx
import ./lanes_next_space.bend as Sp
import ./lanes_next_start.bend as Sn
import ./lanes_next_watch.bend as Nh
import ./lanes_next_watched.bend as Nw
import ./lanes_next_way.bend as Nwy
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_now.bend as N
import ./lanes_own_real.bend as Or
import ./lanes_past.bend as Pa
import ./lanes_save_counts.bend as Sc
import ./lanes_state.bend as S

def Es() -> Data:
  List<&2, S.Entry>

def Ns() -> Data:
  List<&2, S.Noted>

def Mu() -> Data:
  Maybe<&2, U32>

# the lane does not run its own call, and the last watched frame waits below the call
def Spared(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: Ns()) -> Data:
  Gc.And({S.Call.is_own(own, c) == False{} : Bool}, N.Call.spares(c, N.Frames.last(Nx.Frames(own, c, es, ns), None{})))

def spared(+v: Mm.Buffers, +two: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: Ns(), +z: S.Link.is(v, two, 21, 0), h: N.Join.now(v, two, c, S.Call.is_own(own, c), Nx.Frames(own, c, es, ns))) -> Spared(own, c, es, ns):
  match h:
    case Inl{Tuple{+a, _}}:
      K.ff(Spared(own, c, es, ns), Equal.cong(U32, Bool, y => U32.is_eq(y, 1), 0, 1, K.some.inj(U32, 0, 1, Equal.trans(Mu(), Some{0}, S.Link(v, two, 21), Some{1}, Equal.sym(Mu(), S.Link(v, two, 21), Some{0}, z), a))))
    case Inr{Tuple{_, +r}}:
      r

def below(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: Es(), +ns: Ns(), +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, +nst: F.Nest(es, S.Own.depth(own), S.Call.frames(c)), +f: N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), h: Spared(own, c, es, ns),
  +wt: N.Watched.at(Nx.Frames(own, c, es, ns), m, y, shown, a, k, Nwy.Len(S.Call.frames(c)))) -> Nh.Below(Nx.Frames(own, c, es, ns), Dn.Len(Bl.Call.below(c))):
  (+o, +sp) = h
  +ri = {(%Equal.sym(Bool, S.Call.is_own(own, c), False{}, o) : Nwy.Rise(S.Watched.own(own, _, S.Watched.entries(es, S.Watched.noted(ns))), 0n); Nwy.rise(own, es, ns, c, S.Call.frames(c), nst, f)) : Nwy.Rise(Nx.Frames(own, c, es, ns), 0n)}
  Nwy.below(Nx.Frames(own, c, es, ns), c, m, y, shown, a, k, ri, sp, wt)

def alike(+own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ns: Ns(), +a: {S.Call.is_own(own, c) == False{} : Bool}, +b: {S.Call.is_own(own, e) == False{} : Bool}) -> {Nx.Frames(own, c, es, ns) == Nx.Frames(own, e, es, ns) : Nw.Lists()}:
  Equal.cong(Bool, Nw.Lists(), x => S.Watched.own(own, x, S.Watched.entries(es, S.Watched.noted(ns))), S.Call.is_own(own, c), S.Call.is_own(own, e), Equal.trans(Bool, S.Call.is_own(own, c), False{}, S.Call.is_own(own, e), a, Equal.sym(Bool, S.Call.is_own(own, e), False{}, b)))

def many(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: Ns(), +ys: N.Halfs(), +h: Gc.Le(Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), 24n)) -> Gc.Le(Nat.add(Nw.Many(Nx.Frames(own, c, es, ns)), No.Halfs.len(ys)), 24n):
  %Equal.sym(Nat, Nw.Many(Nx.Frames(own, c, es, ns)), N.Task.count(own, es, ns), Sn.many.of(own, S.Call.is_own(own, c), es, ns)) : Gc.Le(Nat.add(_, No.Halfs.len(ys)), 24n)
  h

def most(+own: Maybe<&2, S.Own>, +es: Es(), +v: Mm.Buffers, +two: Nat, h: N.Entries.count(v, two, S.Own.count(own), es)) -> Gc.Le(Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), 8n):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}:
      a

# LEMMA
def named(+bl: S.Blocks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: Es(), +ns: Ns(), +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +cs: S.Cells, +e: Ss.Call, +l: Nat, +top: Nat, +s: S.Space, +s2: S.Space, +z: S.Link.is(v, two, 21, 0), +nst: F.Nest(es, S.Own.depth(own), S.Call.frames(c)),
  +f: N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), +c24: Gc.Le(Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), 24n), re: Or.Real(own, es), +fw: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +la: Sp.Later(l, s, s2), +li: Ja.Live(e), +io: {S.Call.is_own(own, e) == False{} : Bool}, +th: S.There(bl, e),
  +h: N.Task.words(own, c, k, es, ns, ys, v, two, cs, s)) -> Pu.Named(bl, own, c, es, ns, ys, e, l, top, s, s2):
  match cs re h:
    case S.Cells{+m, +shown, +nt, +ss} Tuple{_, +ids} Tuple{+ct, Tuple{+l20, Tuple{+oa, Tuple{+of, Tuple{Tuple{+jn, +jg}, Tuple{+rm, +wt}}}}}}:
      +sp = {spared(v, two, own, c, es, ns, z, jn) : Spared(own, c, es, ns)}
      +io0 = {K.p2.fst({S.Call.is_own(own, c) == False{} : Bool}, N.Call.spares(c, N.Frames.last(Nx.Frames(own, c, es, ns), None{})), sp) : {S.Call.is_own(own, c) == False{} : Bool}}
      ((((below(own, c, k, es, ns, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), nst, f, sp, wt), Lo.low(own, c, k, es, ns, ys, v, two, S.Cells{m, shown, nt, ss}, s, z, f, (ct, (l20, (oa, (of, ((jn, jg), (rm, wt)))))))),
        (alike(own, c, e, es, ns, io0, io), (many(own, c, es, ns, ys, c24), (fw, la)))), (most(own, es, v, two, ct), (c24, ids))), (li, (io, th)))
