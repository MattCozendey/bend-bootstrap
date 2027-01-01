# The work that is lost, over a turn in a call
# ============================================
#
# A lane that stays in its call writes no record of an offer. LEMMA lost: so the same offers are lost after its turn (W.Lost of ./lanes_went.bend), which Same of ./lanes_inside_count.bend asks.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_went.bend as W
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_half.bend as H
import ./lanes_rest_all.bend as Al
import ./lanes_room_rest.bend as Rm
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St

def Mu() -> Data:
  Maybe<&2, U32>

# no record is written
def Never(+x: U32) -> Data:
  {False{} == True{} : Bool}

def Same(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  {Me.Read(w, 1, U32.add(Ls.At(id), i)) == Me.Read(u, 1, U32.add(Ls.At(id), i)) : Mu()}

def word.of(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, h: H.Half(u, w, id, i, x => Never(x))) -> Same(u, w, id, i):
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{+x, Tuple{_, n}}}:
      K.ff(Same(u, w, id, i), n)

def is.lost(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, a: Same(u, w, id, 2), b: Same(u, w, id, 3)) -> {W.Is.lost(u, id) == W.Is.lost(w, id) : Bool}:
  %a : {Bool.or(Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n), Nat.is_eq(W.Note.at(u, id, 3), 3n)) == W.Is.lost(w, id) : Bool}
  %b : {Bool.or(Nat.is_eq(W.Note.at(w, id, 2), 3n), Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n)) == W.Is.lost(w, id) : Bool}
  {==}

def lost.of(ids: Re.Nats(), +g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), h: Rr.Noted(ids, cs)) -> {W.Lost.of(ids, u) == W.Lost.of(ids, w) : W.Nats()}:
  match ids h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{+hm, hr}:
      +a = {word.of(u, w, j, 2, H.half(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w, j, 2, x => Never(x), {==}, rl, hm, hm, Unit{}, st)) : Same(u, w, j, 2)}
      +b = {word.of(u, w, j, 3, H.half(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w, j, 3, x => Never(x), {==}, rl, hm, hm, Unit{}, st)) : Same(u, w, j, 3)}
      %is.lost(u, w, j, a, b) : {W.Lost.of(Con{j, rest}, u) == Bool.pick(W.Nats(), _, Con{j, W.Lost.of(rest, w)}, W.Lost.of(rest, w)) : W.Nats()}
      %lost.of(rest, g, l, cs, u, w, st, rl, hr) : {W.Lost.of(Con{j, rest}, u) == Bool.pick(W.Nats(), W.Is.lost(u, j), Con{j, _}, _) : W.Nats()}
      {==}

def wants(+a: S.All, +cs: S.Cells, h: Al.Ids.noted(a, cs)) -> Rr.Noted(S.Tasks.wants(N.All.tasks(a)), cs):
  (_, (k, _)) = h
  k

def lost.all(a: S.All, +g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +c: Dr.Cells(g, cs, u), +k: Le.Wrote(g, l, cs, u, w), h: Rr.Noted(S.Tasks.wants(N.All.tasks(a)), cs)) -> {W.Lost(a, u) == W.Lost(a, w) : W.Nats()}:
  match a c h:
    case S.All{+ts, _, _} Tuple{+f, Tuple{+re, +o}} h:
      lost.of(S.Tasks.wants(ts), g, l, cs, u, w, Dr.step(g, l, Nil{}, cs, u, w, (f, (re, o)), On.dr(g, l, cs, u, w, k)), re, h)

# What the state says
# -------------------

def Told(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Dr.Cells(g, cs, u), N.Noted(N.Numbers(a), N.Cells.notes(cs)))

def told.others(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, wd}, o, a, us, cs, bs, p, k, c)) -> Told(g, a, cs, bs):
  match h:
    case Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{od, _}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, no}, _}, _}}}}:
      ((f, (re, od)), no)

def told(t: N.Turn, +i: N.Far, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Gc.Alt(Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(L.Body.far(Some{i}, t, l, a, cs, u, m, p, k, c), Al.Reads(t, l, w0, a, cs, u, m, p, k, c)))))), Lc.Off.with(Some{i}, t, l, w0, a, u, cs))) -> Told(St.Prog(t), a, cs, u):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +wd} Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{b, _}, _}}}}}}:
      told.others(Some{i}, g, q, s, r, e, wd, 1n+l, a, N.All.tasks(a), cs, u, p, k, c, b)
    case N.Turn{+g, +q, +s, +r, +e, +wd} Inr{Tuple{+p, Tuple{+k, Tuple{+c, Tuple{b, _}}}}}:
      told.others(None{}, g, q, s, r, e, wd, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c, b)

# LEMMA. u: what the lanes saved before the turn of l, w: after it
def lost(+g: N.Prog, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Told(g, a, cs, u), +k: Le.Wrote(g, l, cs, u, w)) -> {W.Lost(a, u) == W.Lost(a, w) : W.Nats()}:
  (c, no) = h
  lost.all(a, g, l, cs, u, w, c, k, wants(a, cs, Rm.ids(a, cs, no)))
