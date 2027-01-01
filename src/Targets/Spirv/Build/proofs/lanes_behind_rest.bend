# What a jump leaves to the other lanes
# =====================================
#
# u, w: the buffers that the lane saves before a jump and behind it (stays of ./lanes_behind_stays.bend), when the jump writes no cell. LEMMAS up, zero, highs, news: what `opens` of ./lanes_joins_opens.bend asks of them

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_slots.bend as Sx
import ./lanes_went_still.bend as Ws
import ./lanes_joins_keeps.bend as Jk
import ./lanes_went.bend as We
import ./lanes_lane.bend as L
import ./lanes_went_next.bend as Wn
import ./lanes_next_call.bend as Nx
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Link/proofs/state.bend as Ls
import ./lanes_rest_parks.bend as Pk
import ../../Machine/proofs/writes.bend as W
import ./lanes_make_numbers.bend as Mn
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_count.bend as Jc
import ./lanes_quits_host.bend as Qh
import ./lanes_room.bend as Ro
import ./lanes_joins_parked.bend as Jp
import ./lanes_joins_opens_on.bend as On
import ./lanes_joins_lens.bend as Jn
import ./lanes_halt_same.bend as Hs
import ./lanes_inside_rest.bend as Rs
import ./lanes_ground.bend as E
import ./lanes_turns.bend as Tu

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def raw(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 64n), +n0: No(Tt.Writes(Jk.Thin(0n, N.Prog.two(g)), 0, Gr.U(p))), +ro: Re.Room(N.Prog.two(g)), k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> {Me.Read(w, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Mu()}:
  match l k:
    case 0n Tuple{a, _}:
      V.same.read(u, w, 0, Gr.U(p), Pl.keeps(Jk.Thin(0n, N.Prog.two(g)), u, w, 0, Gr.U(p), n0, a, {==}))
    case 1n+(+m) Tuple{_, b}:
      Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Qu.word(g, 1n+m, Nil{}, Nil{}, Nil{}, cs, u, w, p, Unit{}, ro, {==}, K.le.trans(1n+p, 64n, Sl.Slice.size(N.Prog.two(g)), hp, {==}), b))

# LEMMA
def up(+l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> E.Ends.up(u, w):
  Hs.end.up(u, w, (raw(l, g, cs, u, w, 28n, {==}, {==}, ro, k), raw(l, g, cs, u, w, 29n, {==}, {==}, ro, k)))

# the memory and the arrays are the same
def one(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> Sc.Buffer.same(u, w, 1):
  Jc.whole(g, l, cs, u, w, 1, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), {==}, k)

def size(+u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(u, w, 1)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), i => W.Size.of(i), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), e))

# LEMMA
def zero(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), z: Ro.First.has(l, S.Control.is(u, 0, 0)), c: N.Counted(u), +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> Rs.Zero(l, u, w):
  match l z c k:
    case 0n z c +k:
      +e = {Equal.sym(Mu(), Me.Read(u, 0, 34), Me.Read(w, 0, 34), Jc.pages(0n, g, cs, u, w, ro, k)) : {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}}
      (z, (Qh.counted(u, w, e, size(u, w, one(g, 0n, cs, u, w, k)), c), e))
    case 1n+_ _ _ _:
      Unit{}

def watch(s: S.Space, s2: S.Space, +i: Nat, h: Tu.Space.like(s, s2)) -> {S.Space.watch(s, i) == S.Space.watch(s2, i) : Nat}:
  match s s2 h:
    case S.Space{_, _, +b, _, _, _} S.Space{_, _, +b2, _, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      %e : {Nat.add(Nat.sub(_, 959n), i) == Nat.add(Nat.sub(b2, 959n), i) : Nat}
      {==}

def highs.of(+s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +li: Tu.Space.like(s, s2), +e: Sc.Buffer.same(w, u, 1), h: Pk.Highs(s, u)) -> Pk.Highs(s2, w):
  Jp.highs.at(s2, u, w, e, (%watch(s, s2, 958n, li) : Gc.And({Me.Read(u, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s2, 0n), 1n)), 1)) == Some{0} : Mu()}, {Me.Read(u, 1, U32.add(Ls.At(_), 1)) == Some{0} : Mu()});
    (%watch(s, s2, 0n, li) : Gc.And({Me.Read(u, 1, U32.add(Ls.At(Nat.sub(_, 1n)), 1)) == Some{0} : Mu()}, {Me.Read(u, 1, U32.add(Ls.At(S.Space.watch(s, 958n)), 1)) == Some{0} : Mu()}); h)))

# LEMMA
def highs(l: Nat, +g: N.Prog, +cs: S.Cells, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +li: Tu.Space.like(s, s2), +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> Jp.Highs(l, s, s2, u, w):
  match l k:
    case 0n +k:
      h => highs.of(s, s2, u, w, li, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), one(g, 0n, cs, u, w, k)), h)
    case 1n+_ _:
      Unit{}

# a lane that has an entry is not in a program that has just begun
def some(+n: Nat, +h: Gc.Le(1n+n, 24n), +e: {Gr.U(1n+n) == 0 : U32}) -> Empty:
  K.zero.succ(Empty, n, Equal.sym(Nat, 1n+n, 0n, Equal.trans(Nat, 1n+n, U32.to_nat(Gr.U(1n+n)), 0n, Equal.sym(Nat, U32.to_nat(Gr.U(1n+n)), 1n+n, Mn.small.to(1n+n, K.le.trans(1n+n, 24n, U32.to_nat(65535), h, {==}))), Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(1n+n), 0, e))))

def news.at(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +mo: U32, +n: Nat, +h: Gc.Le(1n+n, 24n), +l20: S.Link.is(u, two, 20, Gr.U(1n+n)), nn: N.New.now(u, two, mo)) -> N.New.now(w, two, mo):
  match nn:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{_, Tuple{Tuple{+b, _}, _}}}:
      Empty.absurd(N.New.now(w, two, mo), some(n, h, K.some.inj(U32, Gr.U(1n+n), 0, Equal.trans(Mu(), Some{Gr.U(1n+n)}, Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), 20)), Some{0}, Equal.sym(Mu(), Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), 20)), Some{Gr.U(1n+n)}, l20), b))))

# LEMMA. n: how many entries the lane has, but one. That of the first lane is a word of the full buffers
def news(l: Nat, +g: N.Prog, +u: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +h: Gc.Le(1n+n, 24n), l20: Ro.First.has(l, S.Link.is(u, N.Prog.two(g), 20, Gr.U(1n+n)))) -> On.News(g, l, u, w):
  match l l20:
    case 0n +l20:
      +mo => lk => nn => news.at(u, w, N.Prog.two(g), mo, n, h, l20, nn)
    case 1n+_ _:
      +mo => lk => nn => Unit{}
