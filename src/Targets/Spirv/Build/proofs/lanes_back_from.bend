# From the parked place in the state to a lane that waits
# =======================================================
#
# N.Root.parks says what lies in the parked place. LEMMA parts: its clauses, in the form that `returning` of ./lanes_back_place.bend and `seen` of ./lanes_back_state.bend take.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_places.bend as Pl
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_sees.bend as Se
import ./lanes_topped.bend as Td2
import ./lanes_back_memory.bend as Bm
import ./lanes_waiting.bend as Wt
import ./lanes_back_top.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/state.bend as Ls
import ./lanes_back_waits.bend as Bw
import ./lanes_looks.bend as Lk
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_back_arrives.bend as Av
import ./lanes_kept.bend as Ke
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../tuning.bend as Tune
import ../../Shader/proofs/code.bend as C
import ./lanes_park_slice.bend as Pls
import ./lanes_place_slice.bend as Hs
import ./lanes_back_state.bend as Bs
import ./lanes_back_whole.bend as Wh
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/learn_step.bend as Ls9
import ./lanes_learns.bend as Ln

# what the clauses give. a: the place, x: the machine that was parked, u: the buffers of the lane then, m, ks: its memory and the shown cells that it may see, rs: which offers have their value, w: the buffers behind its jump
def Parts(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +a: Nat, +x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +rs: U32, +w: Mm.Buffers, +wd: Nt.Wd, +deep: Nat) -> Data:
  +k = {1n+Bw.Len(es) : Nat}
  Gc.And(Gc.And(Gc.And(S.Link.is(v, two, G.At.park(), S.Bytes(a)), Gc.Spots.has(Nw.Cells.notes(cs), a, Nat.add(24n, two))), Gc.And(S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), Bp.Four(two, a, k, rs, v))),
    Gc.And(Gc.And(S.Words.both(16n, u, 1, Nat.double(S.Space.watch(s, 0n)), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n)), Gc.And({Me.Read(v, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) == Some{0} : Maybe<&2, U32>}, {Me.Read(v, 1, U32.add(Ls.At(S.Space.watch(s, 958n)), 1)) == Some{0} : Maybe<&2, U32>})),
      Gc.And(Gc.And(Gc.Le(k, 8n), Nw.Waits.at(u, two, None{}, es, id)), Gc.And(Se.Lane.memory(ks, cs, m), Gc.And(Lw.Words(m, n, ms, w, 1, 0n), Nw.Watched.at(Bw.Frames(es, gs), m, S.Space.lay(Nw.Space.clean(s, s, Nt.Wd.adr{0n})), ks, S.Space.watch(Nw.Space.clean(s, s, Nt.Wd.adr{0n}), 0n), wd, deep))))))

def Found(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(H.Mem(), m => Hp.Ex(H.Spots(), ks => Hp.Ex(U32, rs => Hp.Ex(Mm.Buffers, w => Hp.Ex(Nt.Wd, wd => Hp.Ex(Nat, deep => Parts(ps, n, y, top, two, ms, es, gs, id, cs, s, v, a, x, u, m, ks, rs, w, wd, deep))))))))))

# all words of the memory are in the buffers behind the jump
def words.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +w: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: Nw.Call.at(n, ms, top, 0n, c, k, z, w, S.Cells{m, ks, notes, ss}, s)) -> Lw.Words(m, n, ms, w, 1, 0n):
  match z h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}:
      x

def watch.of(+c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +gs: S.Frames(), +m: H.Mem(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: Nw.Waits.words(None{}, c, k, es, gs, S.Cells{m, ks, notes, ss}, s)) -> Nw.Watched.at(Bw.Frames(es, gs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))):
  (_, x) = h
  x

# the list of the watched frames lies where it lay: it hangs on the base of the memory only
def watch.end(+c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +gs: S.Frames(), +m: H.Mem(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, s: S.Space, p: S.Space, +next: Nt.Wd, h: Nw.Waits.words(None{}, c, k, es, gs, S.Cells{m, ks, notes, ss}, Nw.Space.clean(s, p, next))) ->
  Nw.Watched.at(Bw.Frames(es, gs), m, S.Space.lay(Nw.Space.clean(s, s, Nt.Wd.adr{0n})), ks, S.Space.watch(Nw.Space.clean(s, s, Nt.Wd.adr{0n}), 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))):
  match s p:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, _, _}, _} S.Space{+start2, +lim2, +base2, +old2, Gc.Regs{_, _, _, _, _, _, +end, _}, _}:
      watch.of(c, k, es, gs, m, ks, notes, ss, Nw.Space.clean(S.Space{start, lim, base, old, Gc.Regs{0n, 0n, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, 0n, 0n, 0n, Nt.Wd.adr{0n}}, S.Lay{Nil{}, Nil{}}}, S.Space{start2, lim2, base2, old2, Gc.Regs{0n, 0n, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, 0n, 0n, end, Nt.Wd.adr{0n}}, S.Lay{Nil{}, Nil{}}}, next), h)

# LEMMA parts
def parts(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +said: List<&2, Nat>, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +v: Mm.Buffers, h: Nw.Root.parks(Nw.Prog{ps, n, y, top, two, ms}, es, r, fs, id, said, S.Cells{m0, shown, notes, ss}, s, v)) ->
  Found(ps, n, y, top, two, ms, es, Nc.Beside.frames(r, fs), id, S.Cells{m0, shown, notes, ss}, s, v):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+u, Tuple{+m, Tuple{+ks, Tuple{+rs, Tuple{l1, Tuple{_, Tuple{Tuple{nh, _}, Tuple{pk, Tuple{Tuple{n1, Tuple{n2, Tuple{n3, Tuple{n4, Tuple{li, hi}}}}}, Tuple{Tuple{l8, Tuple{_, wa}}, Tuple{Tuple{lm, _}, Tuple{+end, Tuple{+next, Tuple{+c, Tuple{+z, Tuple{+w, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{ca, ww}}}}}}}}}}}}}}}}}}}}}}}}:
      (a, (x, (u, (m, (ks, (rs, (w, (k, (List.length(&2, Fl.Frame, S.Call.frames(c)), (((l1, nh), (pk, (n1, (n2, (n3, n4))))), ((li, hi), ((l8, wa), (lm, (words.of(n, ms, top, c, k, z, w, m, ks, notes, ss, Nw.Space.clean(s, end, next), ca), watch.end(c, k, es, Nc.Beside.frames(r, fs), m, ks, notes, ss, s, end, next, ww)))))))))))))))

# The way back from the state
# ---------------------------

# where the lists of the lane are, from what Clean asks for
def ground(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), h: Cc.Idle(n, v, start, lim, Nat.add(960n, b), old, end, next)) -> Ls9.Ground(Nat.add(960n, b), Sk.Slots(b), v):
  ((_, (_, ((x, _), _))), _) = h
  +a = Nat.add(960n, b)
  +la = {Li.le([b, Av.P(q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}, (le, Unit{}), {==}) : Gc.Le(a, Av.P(q))}
  +f29 = {N.fits.le(Nu.n29(), a, Av.P(q), la, D0.fits.times2(13n, Nu.n16(), q, fq)) : {N.fits(Nu.n29(), a) == True{} : Bool}}
  (((%Sk.eight(a) : Pc.Fits(_); D0.fits.times2(3n, Nu.n29(), a, f29)), Li.lineq([b], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.k{1918n}}, {==})),
    ((%Sk.low.byte(a) : {Me.Read(v, 0, 54) == Some{_} : Maybe<&2, U32>}; x), Ln.room.list(v, b, q, fq, pg, le)))

# where the place is
def has.apart(ps: H.Spots(), +ls: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n), g: A.Apart(ps, ls)) -> Hp.Spots.apart(ls, a, n):
  match ps h g:
    case Nil{} e _:
      Empty.absurd(Hp.Spots.apart(ls, a, n), e)
    case Con{Gc.Spot{+b, +k}, +rest} Inl{Tuple{+e, +f}} Tuple{x, _}:
      %e : Hp.Spots.apart(ls, _, n)
      %f : Hp.Spots.apart(ls, b, _)
      x
    case Con{Gc.Spot{+b, +k}, +rest} Inr{y} Tuple{_, more}:
      has.apart(rest, ls, a, n, y, more)

def turn.round(+two: Nat, +a: Nat, +b: Nat, h: Hp.Spots.apart([Gc.Spot{b, 960n}], a, Nat.add(24n, two))) -> Bp.Apart(two, a, b):
  match h:
    case Tuple{Inl{l}, _}:
      Inr{l}
    case Tuple{Inr{l}, _}:
      Inl{l}

def notes.apart(+y: Rt.Layout, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss})) -> A.Apart(notes, Wa.Area(s)):
  +all = S.Spaces.spans(ss, y)
  +r = A.are.app(shown, A.app(notes, all), A.places.are(y, m0, shown, notes, ss, fine))
  +q = A.are.app(notes, all, Wa.fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  Wa.first(y, notes, s, A.spans.of(ss, y, l, s, notes, e, Wa.snd(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q)))

def place.apart(+y: Rt.Layout, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +two: Nat, +a: Nat, +e: A.Of(ss, 0n, S.Space{start, lim, Nat.add(960n, b), old, r, ly}), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), h: Gc.Spots.has(notes, a, Nat.add(24n, two))) -> Bp.Apart(two, a, b):
  turn.round(two, a, b, has.apart(notes, [Gc.Spot{b, 960n}], a, Nat.add(24n, two), h, (%Nl.sub.none(b) : A.Apart(notes, [Gc.Spot{_, S.Watch.words()}]); notes.apart(y, m0, shown, notes, ss, 0n, S.Space{start, lim, Nat.add(960n, b), old, r, ly}, e, fine))))

def place.in(+y: Rt.Layout, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +e: Sc.Buffer.same(v, bs, 1), +two: Nat, +a: Nat, real: Nw.Cells.real(y, bs, S.Cells{m0, shown, notes, ss}), h: Gc.Spots.has(notes, a, Nat.add(24n, two))) -> Gc.Le(Nat.add(Nat.add(24n, two), a), Av.P(q)):
  Ke.inside(notes, a, Nat.add(24n, two), Av.P(q), Ke.notes.of(shown, notes, S.Spaces.spans(ss, y), bs, v, q, fq, pg, e, Bs.real.of(y, bs, m0, shown, notes, ss, real)), h)

# the link of the place, as the machine reads it
def link.place(+two: Nat, +a: Nat, +v: Mm.Buffers, h: S.Link.is(v, two, G.At.park(), S.Bytes(a))) -> {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}:
  %Cn.link(two, 119n) : {Me.Read(v, 0, _) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}
  h

# the passes of the way back, for the machine x of the place
def Gone(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, x: S.Cpu, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +rs: U32, +u: Mm.Buffers, +v: Mm.Buffers, +qg: Nat, +ks: H.Spots(), +m: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space) -> Type:
  match x:
    case S.Cpu{+pc, +fp, +alt, _, +acc}:
      Pls.Gets(1n+p, 0, start, size, vs, bs, q0, zs => d => Wh.Back(es, id, gs, n, ms, two, b, rs, fp, alt, acc, pc, u, v, qg, ks, m, notes, ss, s, zs, d))

def gone(x: S.Cpu, +p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +two: Nat, +a: Nat, +b: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +rs: U32, +u: Mm.Buffers, +v: Mm.Buffers, +k0: Nat, +s0: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +qg: Nat, +ks: H.Spots(), +m: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), h: Bp.Returns(p, two, a, b, 1n+Bw.Len(es), rs, x, u, vs, v), +hon: S.Vars.has(vs, G.On(), 1), +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +lj: Gc.Le(1n+Bw.Len(es), 8n), +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next), +se: Av.Seen(es, id, gs, two, b, qg, u, v, n, ms, ks, m)) ->
  Gone(p, start, size, vs, bs, q0, x, es, id, gs, n, ms, two, b, rs, u, v, qg, ks, m, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next)):
  match x h:
    case S.Cpu{+pc, +fp, +alt, _, +acc} +h:
      Wh.whole(p, start, size, bs, q0, two, a, b, es, id, gs, rs, fp, alt, acc, pc, u, vs, v, k0, s0, lim, old, end, next, n, ms, qg, ks, m, notes, ss, fz, hb, vw, h, hon, fq, pg, le, h64, lj, ek, ls, idl, se)

# THE NAMED PREMISES, for each place that the state allows: the turn of the jump wrote no cell, and the word 1 of the memory is there
def Missing(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Type:
  @+a: Nat -> @+x: S.Cpu -> @+u: Mm.Buffers -> @+m: H.Mem() -> @+ks: H.Spots() -> @+rs: U32 -> @+w: Mm.Buffers -> @+wd: Nt.Wd -> @+deep: Nat -> Parts(ps, n, y, top, two, ms, es, gs, id, cs, s, v, a, x, u, m, ks, rs, w, wd, deep) -> Gc.And(Sc.Buffer.same(w, u, 1), Se.Words.told(1n, n, ms, m, v, 1n))

# where the passes end, with what the place had
def Backed(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +v: Mm.Buffers, +qg: Nat, +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space) -> Type:
  Sigma<&2, &1, S.Cpu, x => Sigma<&2, &1, U32, rs => Sigma<&2, &1, Mm.Buffers, u => Sigma<&2, &1, H.Spots(), ks => Sigma<&2, &1, H.Mem(), m => Gone(p, start, size, vs, bs, q0, x, es, id, gs, n, ms, two, b, rs, u, v, qg, ks, m, notes, ss, s)>>>>>

def with.shown(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +m0: H.Mem(), +js: H.Spots(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s0: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +v: Mm.Buffers, +a: Nat, +x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +rs: U32, +w: Mm.Buffers, +wd: Nt.Wd, +deep: Nat, +k0: Nat, +end: Nat, +next: Nt.Wd, +qg: Nat,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +t: Bp.Turned(two, vs), +hon: S.Vars.has(vs, G.On(), 1), +sl: Po.Slice(two, v), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +en: Ro.Ends(p, two), +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +e1: Sc.Buffer.same(v, bs, 1),
  +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next),
  +of: A.Of(ss, 0n, S.Space{s0, lim, Nat.add(960n, b), old, r, ly}), +fine: S.Cells.fine(y, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}), +real: Nw.Cells.real(y, bs, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}), +ct: Se.Cells.told(n, ms, bs, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}),
  +sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m0, m), +l1: S.Link.is(v, two, G.At.park(), S.Bytes(a)), +nh: Gc.Spots.has(notes, a, Nat.add(24n, two)), +pk: S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), +fo: Bp.Four(two, a, 1n+Bw.Len(es), rs, v), +li: Bp.Listed(two, a, b, u, v), +hi: Bs.High.now(s0, lim, b, old, r, ly, v), +l8: Gc.Le(1n+Bw.Len(es), 8n), +wa: Nw.Waits.at(u, two, None{}, es, id),
  +hw: Lw.Words(m, n, ms, w, 1, 0n), +ew: Sc.Buffer.same(w, u, 1), +fl: Se.Words.told(1n, n, ms, m, v, 1n), +wt: Nw.Watched.at(Bw.Frames(es, gs), m, Bm.Empty.lay(), ks, 1n+b, wd, deep)) ->
  Gone(p, start, size, vs, bs, q0, x, es, id, gs, n, ms, two, b, rs, u, v, qg, ks, m, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next)):
  +shown = {List.append(&2, Gc.Spot, js, ks) : H.Spots()}
  +ll = {At.long(b, qg, le) : Td2.Long(b, qg)}
  +l4 = {K.le.trans(4n, 64n, Av.P(qg), {==}, K.le.trans(64n, b, Av.P(qg), h64, Wa.before(b, Av.P(qg), Td2.long.low(b, qg, ll)))) : Gc.Le(4n, Av.P(qg))}
  gone(x, p, start, size, vs, bs, q0, two, a, b, es, id, gs, rs, u, v, k0, s0, lim, old, end, next, n, ms, qg, ks, m, notes, ss, fz, hb, vw,
    Bp.returning.at(p, two, a, b, 1n+Bw.Len(es), rs, x, ps, n, y, top, u, vs, v, qg, fq, pg, le, ground(n, v, s0, lim, b, old, end, next, qg, fq, pg, le, idl), t, sl, pk, fo, li, link.place(two, a, v, l1), place.in(y, m0, shown, notes, ss, bs, v, qg, fq, pg, e1, two, a, real, nh), place.apart(y, m0, shown, notes, ss, s0, lim, b, old, r, ly, two, a, of, fine, nh), h4, l8, en),
    hon, fq, pg, le, h64, l8, ek, ls, idl, Bs.seen(y, n, ms, two, es, id, gs, m0, m, js, ks, notes, ss, s0, lim, b, old, r, ly, bs, v, u, w, qg, wd, deep, fq, pg, l4, e1, of, fine, real, ct, hi, sm, wa, hw, ew, fl, wt))

def Rg(+hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top2: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Gc.Regs:
  Gc.Regs{hp, l, from, to, top2, full, end, next}

# the cells of the state, with the shown ones in two parts
def Cells3(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +m0: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +shown: H.Spots()) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), Gc.And(Nw.Cells.real(y, bs, S.Cells{m0, shown, notes, ss}), Se.Cells.told(n, ms, bs, S.Cells{m0, shown, notes, ss})))

def c.fine(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +m0: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +shown: H.Spots(), h: Cells3(y, n, ms, bs, m0, notes, ss, shown)) -> S.Cells.fine(y, S.Cells{m0, shown, notes, ss}):
  (x, _) = h
  x

def c.real(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +m0: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +shown: H.Spots(), h: Cells3(y, n, ms, bs, m0, notes, ss, shown)) -> Nw.Cells.real(y, bs, S.Cells{m0, shown, notes, ss}):
  (_, (x, _)) = h
  x

def c.told(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +m0: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +shown: H.Spots(), h: Cells3(y, n, ms, bs, m0, notes, ss, shown)) -> Se.Cells.told(n, ms, bs, S.Cells{m0, shown, notes, ss}):
  (_, (_, x)) = h
  x

def list.at(+two: Nat, +a: Nat, +b: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.Words.both(16n, u, 1, Nat.double(Nat.add(1n+b, 0n)), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n))) -> Bp.Listed(two, a, b, u, v):
  %K.add.zero(1n+b) : S.Words.both(16n, u, 1, Nat.double(_), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n))
  h

def watch.at(+b: Nat, +xs: List<&2, S.Frames()>, +m: H.Mem(), +ks: H.Spots(), +wd: Nt.Wd, +deep: Nat, h: Nw.Watched.at(xs, m, Bm.Empty.lay(), ks, Nat.add(1n+b, 0n), wd, deep)) -> Nw.Watched.at(xs, m, Bm.Empty.lay(), ks, 1n+b, wd, deep):
  %K.add.zero(1n+b) : Nw.Watched.at(xs, m, Bm.Empty.lay(), ks, _, wd, deep)
  h

def with.parts(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s0: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top2: Nat, +full: Nat, +ly: S.Lay, +v: Mm.Buffers, +k0: Nat, +end: Nat, +next: Nt.Wd, +qg: Nat, +a: Nat, +x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +rs: U32, +w: Mm.Buffers, +wd: Nt.Wd, +deep: Nat,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +t: Bp.Turned(two, vs), +hon: S.Vars.has(vs, G.On(), 1), +sl: Po.Slice(two, v), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +en: Ro.Ends(p, two), +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +e1: Sc.Buffer.same(v, bs, 1),
  +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next), +of: A.Of(ss, 0n, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}), +c3: Cells3(y, n, ms, bs, m0, notes, ss, shown),
  h: Parts(ps, n, y, top, two, ms, es, gs, id, S.Cells{m0, shown, notes, ss}, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v, a, x, u, m, ks, rs, w, wd, deep), +mi: Gc.And(Sc.Buffer.same(w, u, 1), Se.Words.told(1n, n, ms, m, v, 1n))) ->
  Gone(p, start, size, vs, bs, q0, x, es, id, gs, n, ms, two, b, rs, u, v, qg, ks, m, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next)):
  (((+l1, +nh), (+pk, +fo)), ((+li, +hi), ((+l8, +wa), (((+js, +es2), +sm), (+hw, +wt))))) = h
  (+ew, +fl) = mi
  +c4 = {(%es2 : Cells3(y, n, ms, bs, m0, notes, ss, _); c3) : Cells3(y, n, ms, bs, m0, notes, ss, List.append(&2, Gc.Spot, js, ks))}
  with.shown(p, start, size, vs, bs, q0, ps, n, y, top, two, ms, es, gs, id, m0, js, ks, notes, ss, s0, lim, b, old, Rg(hp, l, from, to, top2, full, end, next), ly, v, a, x, u, m, rs, w, wd, deep, k0, end, next, qg, fz, hb, vw, t, hon, sl, h4, en, fq, pg, le, h64, e1, ek, ls, idl, of, c.fine(y, n, ms, bs, m0, notes, ss, List.append(&2, Gc.Spot, js, ks), c4), c.real(y, n, ms, bs, m0, notes, ss, List.append(&2, Gc.Spot, js, ks), c4), c.told(y, n, ms, bs, m0, notes, ss, List.append(&2, Gc.Spot, js, ks), c4), sm, l1, nh, pk, fo, list.at(two, a, b, u, v, li), hi, l8, wa, hw, ew, fl, watch.at(b, Bw.Frames(es, gs), m, ks, wd, deep, wt))

def with.found(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s0: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top2: Nat, +full: Nat, +ly: S.Lay, +v: Mm.Buffers, +k0: Nat, +end: Nat, +next: Nt.Wd, +qg: Nat,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +t: Bp.Turned(two, vs), +hon: S.Vars.has(vs, G.On(), 1), +sl: Po.Slice(two, v), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +en: Ro.Ends(p, two), +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +e1: Sc.Buffer.same(v, bs, 1),
  +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next), +of: A.Of(ss, 0n, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}), +c3: Cells3(y, n, ms, bs, m0, notes, ss, shown),
  mi: Missing(ps, n, y, top, two, ms, es, gs, id, S.Cells{m0, shown, notes, ss}, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v), h: Found(ps, n, y, top, two, ms, es, gs, id, S.Cells{m0, shown, notes, ss}, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v)) -> Backed(p, start, size, vs, bs, q0, es, id, gs, n, ms, two, b, v, qg, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next)):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+u, Tuple{+m, Tuple{+ks, Tuple{+rs, Tuple{+w, Tuple{+wd, Tuple{+deep, +g}}}}}}}}}:
      (x, (rs, (u, (ks, (m, with.parts(p, start, size, vs, bs, q0, ps, n, y, top, two, ms, es, gs, id, m0, shown, notes, ss, s0, lim, b, old, hp, l, from, to, top2, full, ly, v, k0, end, next, qg, a, x, u, m, ks, rs, w, wd, deep, fz, hb, vw, t, hon, sl, h4, en, fq, pg, le, h64, e1, ek, ls, idl, of, c3, g, mi(a)(x)(u)(m)(ks)(rs)(w)(wd)(deep)(g)))))))

# LEMMA. The first lane is away from its place, and the state says what lies there: 1 + p passes take it back, and then it waits at its call beside
def backs(+p: Nat, +start: U32, +size: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +q0: U32, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +be: Nc.Beside, +fs: S.Frames(), +said: List<&2, Nat>, +id: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s0: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top2: Nat, +full: Nat, +ly: S.Lay, +v: Mm.Buffers, +k0: Nat, +end: Nat, +next: Nt.Wd, +qg: Nat,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +t: Bp.Turned(two, vs), +hon: S.Vars.has(vs, G.On(), 1), +sl: Po.Slice(two, v), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +en: Ro.Ends(p, two), +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +e1: Sc.Buffer.same(v, bs, 1),
  +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next), +of: A.Of(ss, 0n, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}), +c3: Cells3(y, n, ms, bs, m0, notes, ss, shown),
  mi: Missing(ps, n, y, top, two, ms, es, Nc.Beside.frames(be, fs), id, S.Cells{m0, shown, notes, ss}, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v), h: Nw.Root.parks(Nw.Prog{ps, n, y, top, two, ms}, es, be, fs, id, said, S.Cells{m0, shown, notes, ss}, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v)) ->
  Backed(p, start, size, vs, bs, q0, es, id, Nc.Beside.frames(be, fs), n, ms, two, b, v, qg, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next)):
  with.found(p, start, size, vs, bs, q0, ps, n, y, top, two, ms, es, Nc.Beside.frames(be, fs), id, m0, shown, notes, ss, s0, lim, b, old, hp, l, from, to, top2, full, ly, v, k0, end, next, qg, fz, hb, vw, t, hon, sl, h4, en, fq, pg, le, h64, e1, ek, ls, idl, of, c3, mi, parts(ps, n, y, top, two, ms, es, be, fs, id, said, m0, shown, notes, ss, S.Space{s0, lim, Nat.add(960n, b), old, Rg(hp, l, from, to, top2, full, end, next), ly}, v, h))

# How many passes
# ---------------

# 8 words in a pass: q passes before the last one, for 1 + n words
def Near(+n: Nat) -> Data:
  Hp.Ex(Nat, q => Gc.And(Gc.Le(Ro.Words(q), n), Gc.Le(1n+n, Nat.add(8n, Ro.Words(q)))))

def one.more(+n: Nat, h: Near(n)) -> Near(8n+n):
  (+q, (a, b)) = h
  (1n+q, (a, b))

def near(n: Nat) -> Near(n):
  match n:
    case 0n:
      (0n, ({==}, {==}))
    case 1n:
      (0n, ({==}, {==}))
    case 2n:
      (0n, ({==}, {==}))
    case 3n:
      (0n, ({==}, {==}))
    case 4n:
      (0n, ({==}, {==}))
    case 5n:
      (0n, ({==}, {==}))
    case 6n:
      (0n, ({==}, {==}))
    case 7n:
      (0n, ({==}, {==}))
    case 8n+(+m):
      one.more(m, near(m))

def ends.of(+two: Nat, +n: Nat, +e: {Nat.mul(2n, two) == 1n+n : Nat}, h: Near(n)) -> Hp.Ex(Nat, q => Ro.Ends(q, two)):
  (+q, (a, b)) = h
  (q, ((%Equal.sym(Nat, Nat.mul(2n, two), 1n+n, e) : Gc.Le(1n+Ro.Words(q), _); a), (%Equal.sym(Nat, Nat.mul(2n, two), 1n+n, e) : Gc.Le(_, Nat.add(Ro.Words(q), 8n)); (%K.add.comm(8n, Ro.Words(q)) : Gc.Le(1n+n, _); b))))

def twice.one(+k: Nat) -> {Nat.mul(2n, 1n+k) == 1n+Nat.add(k, Nat.add(1n+k, 0n)) : Nat}:
  {==}

# LEMMA: for each program there is a number of passes
def ends(two: Nat, h: Gc.Le(1n, two)) -> Hp.Ex(Nat, q => Ro.Ends(q, two)):
  match two h:
    case 0n h:
      K.ff(Hp.Ex(Nat, q => Ro.Ends(q, 0n)), h)
    case 1n+(+k) _:
      ends.of(1n+k, Nat.add(k, Nat.add(1n+k, 0n)), twice.one(k), near(Nat.add(k, Nat.add(1n+k, 0n))))
