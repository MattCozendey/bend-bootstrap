# The clause of a task that is not in the hand of the lane
# =======================================================
#
# For ./lanes_rest_tasks.bend. Setting: what Step and Cells.real give, for the cells m, shown, ns, ss before the turn and k, shown2, ns2, ss2 after it. Then one lemma for each case of N.Task.now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

# each of xs is one of ids
def In(xs: Re.Nats(), +ids: Re.Nats()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(S.Yes(S.Nats.has(ids, x)), In(rest, ids))

def Setting(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Gc.And(Gc.And(N.Spaces.few(ss2), {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}), Gc.And(Hp.Ex(U32, z => Hd.Memory(g, S.Cells{m, shown, ns, ss}, u, z)),
    Hp.Ex(Re.Spots(), js => Gc.And({shown2 == List.append(&2, Gc.Spot, js, shown) : Re.Spots()}, Re.Shown.new(js, Re.New.places(ss, l, N.Prog.layout(g), gone)))))))

# Another lane
# ------------

def few.pick(b: Bool, +q: Nat, +i: Nat, +s: S.Space, +t: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(q, i) == b : Bool}, h: {Bool.pick(Maybe<&2, S.Space>, b, Some{s}, S.Spaces.of(rest, i)) == Some{t} : Maybe<&2, S.Space>}, a: Gc.Le(1n+q, 64n), next: Ap.Of(rest, i, t) -> Gc.Le(1n+i, 64n)) -> Gc.Le(1n+i, 64n):
  match b:
    case True{}:
      %K.eq.nat(q, i, e) : Gc.Le(1n+_, 64n)
      a
    case False{}:
      next(h)

def few(ss: List<&2, S.Lane>, +i: Nat, +t: S.Space, h: N.Spaces.few(ss), +e: Ap.Of(ss, i, t)) -> Gc.Le(1n+i, 64n):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Gc.Le(1n+i, 64n), t, e)
    case Con{S.Lane{+q, +s}, +rest} Tuple{a, r}:
      few.pick(Nat.is_eq(q, i), q, i, s, t, rest, {==}, e, a, f => few(rest, i, t, r, f))

def space(+l: Nat, +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, h: Ap.Of(ss, i, t)) -> Ap.Of(ss2, i, t):
  K.trans3(Maybe<&2, S.Space>, S.Spaces.of(ss2, i), S.Spaces.of(P.Lanes.less(ss2, l), i), S.Spaces.of(P.Lanes.less(ss, l), i), Some{t}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(P.Lanes.less(ss2, l), i), S.Spaces.of(ss2, i), Pi.less(ss2, l, i, ne)),
    Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(P.Lanes.less(ss, l), i), S.Spaces.of(P.Lanes.less(ss2, l), i), Equal.cong(List<&2, S.Lane>, Maybe<&2, S.Space>, z => S.Spaces.of(z, i), P.Lanes.less(ss, l), P.Lanes.less(ss2, l), e)), Equal.trans(Maybe<&2, S.Space>, S.Spaces.of(P.Lanes.less(ss, l), i), S.Spaces.of(ss, i), Some{t}, Pi.less(ss, l, i, ne), h))

# the lane i has the memory t also after the turn, and its number is below 64
def place(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), +e: Ap.Of(ss, i, t), h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w)) -> Gc.And(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n)):
  match h:
    case Tuple{_, Tuple{Tuple{f, +q}, _}}:
      +e2 = space(l, ss, ss2, i, t, ne, q, e)
      (e2, few(ss2, i, t, f, e2))

def flip(l: Nat, i: Nat, h: No(Nat.is_eq(l, i))) -> No(Nat.is_eq(i, l)):
  match l i h:
    case 0n 0n h:
      h
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      flip(a, b, h)

# LEMMA. What it sees now
def view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +v: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +hi: Gc.Le(1n+i, 64n), h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), y: S.View.of(u, i, N.Prog.two(g), v)) -> Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, i, N.Prog.two(g), x))):
  match h:
    case Tuple{Tuple{Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}, _}, _}:
      Vi.view(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, i, v, fi, rm, hi, flip(l, i, ne), kp, y)

# LEMMA. It holds what it held
def held(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +ks: H.Spots(), +n: H.Mem(), +b: Mm.Buffers, a: Se.Lane.held(i, N.Prog.layout(g), ks, S.Cells{m, shown, ns, ss}, t, n, b, v, N.Prog.two(g))) ->
  Se.Lane.held(i, N.Prog.layout(g), ks, S.Cells{k, shown2, ns2, ss2}, t, n, b, x, N.Prog.two(g)):
  match h:
    case Tuple{Tuple{kn, Tuple{pa, Tuple{_, Tuple{mo, _}}}}, Tuple{_, Tuple{Tuple{+z, me}, _}}}:
      Hd.held(i, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, t, z, ne, ei, kn, pa, me, sv, new, mo, ks, n, b, a)

def shared(+bs: Mm.Buffers, +i: Nat, +two: Nat, +v: Mm.Buffers, h: S.View.of(bs, i, two, v)) -> Sc.Shared.same(v, bs):
  match h:
    case Tuple{_, Tuple{_, s}}:
      s

def world(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w)) -> No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w):
  match h:
    case Tuple{a, _}:
      a

# Records
# -------

def note(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), j: Gc.Spots.has(ns, a, 6n)) -> Gc.Spots.has(ns2, a, 6n):
  match h:
    case Tuple{Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{+z, b5}}}}}, _}:
      No2.note(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, 6n, z, (b1, (b2, (b3, (b4, (z, b5))))), j)

def record(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +a: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), g0: S.Record.at(S.Cells{m, shown, ns, ss}, a, f, fs)) -> S.Record.at(S.Cells{k, shown2, ns2, ss2}, a, f, fs):
  match g0:
    case Tuple{+j, t}:
      +wo = world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
      (note(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, a, h, j), No2.tree(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, Rl.Frames.tree(Con{f, fs}), a, wo, No2.frame(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, ids, a, wo, iz, hs, j), t))

def records(es: Es(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +h: Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), iz: In(S.Entries.ids(es), ids), g0: S.Records.at(es, S.Cells{m, shown, ns, ss})) -> S.Records.at(es, S.Cells{k, shown2, ns2, ss2}):
  match es iz g0:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} iz g0:
      records(rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, iz, g0)
    case Con{S.Entry{+id, +o, _, +fs}, rest} Tuple{a, r} Tuple{b, c}:
      (record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, a, b), records(rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, r, c))

# The way back
# ------------

# Re.Back.fine, on the lanes ss: l is the first lane, or it writes no memory, or there are many lanes
def Way(+l: Nat, +g: N.Prog, +rs: Re.Recs(), +gone: Re.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers) -> Data:
  Gc.Alt({l == 0n : Nat}, Gc.Alt(Gc.And({rs == Nil{} : Re.Recs()}, Gc.And({gone == Nil{} : Re.Spots()}, {Re.Own.spans(ss, l, N.Prog.layout(g)) == Nil{} : Re.Spots()})), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())))
