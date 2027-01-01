# What a jump that keeps the entries shows
# ========================================
#
# For Behind.law of ./lanes_lane_call.bend. Each such kind shows Written (its runs on the slice, with what they write), Named (the next call e), Alone and Joins (the words of the task), and Vars (the lane behind the operation).
# The rest is the same for all of them (./lanes_behind_called.bend). LEMMA news: News of ./lanes_joins_opens_on.bend from Alone

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_now.bend as Bb
import ./lanes_behind_rest.bend as Br
import ./lanes_behind_saved.bend as Sv
import ./lanes_behind_stays.bend as Bs2
import ./lanes_behind_still.bend as Sl
import ./lanes_boots_halt.bend as Hv
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_joins_alike.bend as Ja
import ./lanes_joins_count.bend as Jc
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_opens_on.bend as On
import ./lanes_jump_steps.bend as Js
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_rest.bend as Re
import ./lanes_room.bend as Ro
import ./lanes_state.bend as S

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Notes() -> Data:
  List<&2, S.Noted>

def Mu() -> Data:
  Maybe<&2, U32>

# The pass
# --------

# the pass on the slice: xs after the head; c, g, a: the code word, the mark and Again; ws, u after Before; ps behind the operation; qs, u2 at the end of the pass when nothing more comes. js, ks and js2, ks2: the words that the two parts write
type Put is Data:
  Put{o: Bh.Jump, xs: Vs(), c: U32, gm: U32, a: U32, ws: Vs(), u: Mm.Buffers, ps: Vs(), qs: Vs(), u2: Mm.Buffers, js: Vs(), ks: Vs(), js2: Vs(), ks2: Vs()}

def Put.vars(p: Put) -> Vs():
  match p:
    case Put{_, _, _, _, _, _, _, ps, _, _, _, _, _, _}:
      ps

def Put.slice(p: Put) -> Mm.Buffers:
  match p:
    case Put{_, _, _, _, _, _, u, _, _, _, _, _, _, _}:
      u

def Put.ends(p: Put) -> Vs():
  match p:
    case Put{_, _, _, _, _, _, _, _, qs, _, _, _, _, _}:
      qs

def Put.last(p: Put) -> Mm.Buffers:
  match p:
    case Put{_, _, _, _, _, _, _, _, _, u2, _, _, _, _}:
      u2

def Ran(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +v: Mm.Buffers, p: Put) -> Data:
  match p:
    case Put{+o, +xs, +c, +gm, +a, +ws, +u, +ps, +qs, +u2, +js, +ks, +js2, +ks2}:
      Gc.And(Gc.And(Js.Four(o, vs, v, xs, c, gm, a, ws, u, ps), Pt.Long(xs)), Bs2.Wrote(g, l, cs, Nil{}, v, ps, u, qs, u2, js, ks, js2, ks2))

# the end of the pass. n: the entries and the frames that the lane watches
def Ended(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +n: Nat, +z1: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sv.Behind(two, own, es, n, z1, v2, vs, v, qs, u2), Gc.And(Sl.Same(v, u2, 1), S.Control.is(u2, 0, 0))), Gc.And(Le.Room(qs), Gc.And(S.Vars.has(qs, G.Fail(), 0), S.Vars.has(qs, G.Rel(), Ko.Rel(two)))))

def Written(+g: N.Prog, +l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Es(), +n: Nat, +z1: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +p: Put) -> Data:
  Gc.And(Ran(g, l, cs, vs, v, p), Ended(N.Prog.two(g), own, es, n, z1, v2, vs, v, Put.ends(p), Put.last(p)))

# The next call
# -------------

def Named(+bl: S.Blocks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: Notes(), +ys: N.Halfs(), +e: Ss.Call, +l: Nat, +top: Nat, +s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Gc.And(Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), Bb.Few(own, es, ns, ys)), Gc.And(Ja.Live(e), Gc.And({S.Call.is_own(own, e) == False{} : Bool}, S.There(bl, e))))

# the first lane alone says of its entries that there are none. o, o2: what it saves before the pass and behind it
def Alone(+two: Nat, +o: Mm.Buffers, +o2: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Nat, n => Gc.And(Gc.Le(1n+n, 24n), S.Link.is(o, two, 20, Gu.U(1n+n)))), Gc.And(Gc.And(S.Link.is(o2, two, 20, 0), S.Link.is(o2, two, 21, 0)), Gc.And(S.Link.is(o2, two, 44, 0), S.Link.is(o2, two, 45, 0))))

# the lane behind the operation, at the call e
def Vars(+h: L.Here, +e: Ss.Call, +z: Me.St) -> Data:
  Gc.And(Gc.And(Gc.And(Lc.Lane.vars(h, z), L.Busy(h, z)), Gc.And(Lc.Looks.by(Lc.After.code(), L.Here.n(h), z), Gc.And(Lc.Slot(L.Here.two(h), z), Lc.Few(z)))), Gc.And(Lc.Place(St.Prog(I.Tn(h)), e, z), {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}))

# News
# ----

def zero.at(+two: Nat, +u: Mm.Buffers, +o: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +vw: S.View.of(u, 0n, two, o), h: S.Link.is(o, two, Gu.U(i), 0)) -> S.Link.is(u, two, Gu.U(i), 0):
  Hv.of.view(two, o, u, i, 0, hi, vw, h)

def new.of(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +o: Mm.Buffers, +o2: Mm.Buffers, +mo: U32, +vo: S.View.of(u, 0n, two, o), +vw: S.View.of(w, 0n, two, o2), +gd: {S.Link(w, two, G.At.ground()) == S.Link(u, two, G.At.ground()) : Mu()}, a: Alone(two, o, o2), nn: N.New.now(u, two, mo)) -> N.New.now(w, two, mo):
  match a nn:
    case _ Inl{k}:
      Inl{k}
    case Inl{Tuple{+n, Tuple{+h, +l20}}} Inr{+k}:
      Br.news.at(u, w, two, mo, n, h, Hv.of.view(two, o, u, 20n, Gu.U(1n+n), {==}, vo, l20), Inr{k})
    case Inr{Tuple{Tuple{+a, +b}, Tuple{+c, +d}}} Inr{Tuple{+g, _}}:
      Inr{(Equal.trans(Mu(), S.Link(w, two, G.At.ground()), S.Link(u, two, G.At.ground()), Some{0}, gd, g), ((zero.at(two, w, o2, 20n, {==}, vw, a), zero.at(two, w, o2, 21n, {==}, vw, b)), (zero.at(two, w, o2, 44n, {==}, vw, c), zero.at(two, w, o2, 45n, {==}, vw, d))))}

# LEMMA
def news(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Mm.Buffers, +o2: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +ky: Jl.Stays(g, l, Nil{}, cs, u, w), vo: S.View.of(u, l, N.Prog.two(g), o), vw: S.View.of(w, l, N.Prog.two(g), o2), a: Ro.First.has(l, Alone(N.Prog.two(g), o, o2))) -> On.News(g, l, u, w):
  match l ky vo vw a:
    case 0n +ky +vo +vw +a:
      +mo => lk => nn => new.of(N.Prog.two(g), u, w, o, o2, mo, vo, vw, Equal.sym(Mu(), S.Link(u, N.Prog.two(g), G.At.ground()), S.Link(w, N.Prog.two(g), G.At.ground()), Jc.link(0n, g, cs, u, w, G.At.ground(), {==}, ro, {==}, ky)), a, nn)
    case 1n+_ _ _ _ _:
      +mo => lk => nn => Unit{}
