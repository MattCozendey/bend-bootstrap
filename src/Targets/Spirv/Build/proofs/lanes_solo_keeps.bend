# What one turn of the first lane leaves as it is
# ===============================================
#
# LEMMA told: the turn writes no word that the rule of ./lanes_kept_rule.bend shuts, so the memory has the bottom frame as before. LEMMA rest: a turn that is at no next call leaves the machine in the call, and no other status than one
# of the four. With a status for the host it is at the depth where it was (../../Machine/proofs/status_depth.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Machine/proofs/status_depth.bend as Sd
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/turn_same.bend as Ts
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Ls9
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ./seen_law/lane_law.bend as Wl
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_boots.bend as B
import ./lanes_done_touches.bend as Dt
import ./lanes_like_host.bend as Lh
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_shut.bend as Sh
import ./lanes_meets.bend as Mt
import ./lanes_turns.bend as Tu
import ./lanes_quits.bend as Qt
import ./lanes_road.bend as Rl
import ./lanes_solo_near.bend as Ne
import ./lanes_solo_turn.bend as St
import ./lane_group.bend as Lg
import ./lanes_solo_call.bend as Ca

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# The bottom frame
# ----------------

def half.no(+v: Mm.Buffers, +k: Nat, +fk: {U32.to_nat(Gr.U(k)) == k : Nat}, l: Sy.Lacks(W.Size(v, 1), k), i: W.In(v, 1, Gr.U(k))) -> Empty:
  (+n, (+e, +b)) = i
  +l1 = {(%e : Sy.Lacks(_, k); l) : Gc.Le(U32.to_nat(n), k)}
  +a = {Q.lt.nat(Gr.U(k), n, K.and.r(U32.is_lt(Gr.U(k), 1073741824), U32.is_lt(Gr.U(k), n), b)) : Gc.Lt(U32.to_nat(Gr.U(k)), U32.to_nat(n))}
  +c = {K.lt.ne(k, k, K.lt.le.lt(k, U32.to_nat(n), k, (%fk : Gc.Lt(_, U32.to_nat(n)); a), l1)) : {Nat.is_eq(k, k) == False{} : Bool}}
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(k, k), False{}, Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)), c))

# a half that is there, and the same
def half(+v: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +x: U32, +fk: {U32.to_nat(Gr.U(k)) == k : Nat}, +r: {Me.Read(v, 1, Gr.U(k)) == Some{x} : Mu()}, h: Gc.Alt(Sy.Lacks(W.Size(v, 1), k), {Me.Read(w, 1, Gr.U(k)) == Me.Read(v, 1, Gr.U(k)) : Mu()})) -> {Me.Read(w, 1, Gr.U(k)) == Some{x} : Mu()}:
  match h:
    case Inl{l}:
      Empty.absurd({Me.Read(w, 1, Gr.U(k)) == Some{x} : Mu()}, half.no(v, k, fk, l, Lh.in.of.read(v, 1, Gr.U(k), x, r)))
    case Inr{e}:
      Equal.trans(Mu(), Me.Read(w, 1, Gr.U(k)), Me.Read(v, 1, Gr.U(k)), Some{x}, e, r)

def Same(+v: Mm.Buffers, +w: Mm.Buffers, +k: Nat) -> Data:
  Gc.Alt(Sy.Lacks(W.Size(v, 1), k), {Me.Read(w, 1, Gr.U(k)) == Me.Read(v, 1, Gr.U(k)) : Mu()})

def word.two(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, a: Same(v, w, 4n), b: Same(v, w, 5n), h: Se.Word.told(q, n, ms, v, 2n)) -> Se.Word.told(q, n, ms, w, 2n):
  match q h:
    case None{} _:
      Unit{}
    case Some{+k} Tuple{+lo, Tuple{+hi, Tuple{z, Tuple{x, y}}}}:
      (lo, (hi, (z, (half(v, w, 4n, lo, {==}, x, a), half(v, w, 5n, hi, {==}, y, b)))))

def word.three(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, a: Same(v, w, 6n), b: Same(v, w, 7n), h: Se.Word.told(q, n, ms, v, 3n)) -> Se.Word.told(q, n, ms, w, 3n):
  match q h:
    case None{} _:
      Unit{}
    case Some{+k} Tuple{+lo, Tuple{+hi, Tuple{z, Tuple{x, y}}}}:
      (lo, (hi, (z, (half(v, w, 6n, lo, {==}, x, a), half(v, w, 7n, hi, {==}, y, b)))))

def told.same(+n: Lr.Nums, +ms: Lw.Marks(), +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, s: Sy.Places.same([Se.Bottom()], v, w), h: Se.Cells.told(n, ms, v, B.One(m, x))) -> Se.Cells.told(n, ms, w, B.One(m, x)):
  ((s7, (s6, (s5, (s4, _)))), _) = s
  ((a, (b, _)), _) = h
  ((word.two(Nt.Wds.get(m, 2n), n, ms, v, w, s4, s5, a), (word.three(Nt.Wds.get(m, 3n), n, ms, v, w, s6, s7, b), Unit{})), Unit{})

def shut.of(f: Nat, +seen: Ck.Spans(), +off: Ck.Spans()) -> {Sy.Shut([Se.Bottom()], Ck.Rule{0n, seen, Con{Ck.Span{1n, 3n+f}, off}, Nil{}, None{}, True{}}) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+k:
      {==}

# the rule of each lane shuts it
def shut(+n9: Nat, +x: Ss.Fix, +p: Bl.Where) -> {Sy.Shut([Se.Bottom()], Kr.Rule(n9, x, p)) == True{} : Bool}:
  +w = Wl.Of(n9, x, p)
  shut.of(Ls9.Low.first(Gv9.low(w)), Gv9.Wide.seen(w), Con{Ck.Span{Gv9.Hi(w), Gv9.Wide.n9(w)}, Os.Spans.of(Ls9.Low.shut(Gv9.low(w)))})

# LEMMA
def told(+g: N.Prog, +n9: Nat, +fx: Ss.Fix, +p: Bl.Where, +m: Ca.Words(), +x: S.Space, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +run: St.Runs(vs, v, ws, w), +may: Mo.Yes(Mo.Touches.may(Kr.Rule(n9, fx, p), St.T0(vs, v))), h: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x))) ->
  Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)):
  told.same(N.Prog.nums(g), N.Prog.marks(g), m, x, v, w, Sh.places.kept([Se.Bottom()], Kr.Rule(n9, fx, p), Ma.Turn(), vs, v, Me.St{ws, w}, run, may, shut(n9, fx, p)), h)

# In the call
# -----------

def above.cpu(z: S.Cpu, y: S.Cpu, +vs: Vs(), +ws: Vs(), cz: S.Vars.cpu(vs, z), cy: S.Vars.cpu(ws, y), ab: N.Above(z), +e: {Mst.At(ws, Ma.Sp()) == Mst.At(vs, Ma.Sp()) : Mu()}) -> N.Above(y):
  match z y cz cy ab:
    case S.Cpu{_, _, _, +sp, _} S.Cpu{_, _, _, +sp2, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+b, _}}}} ab:
      %K.some.inj(U32, sp, sp2, Equal.trans(Mu(), Some{sp}, Mst.At(ws, Ma.Sp()), Some{sp2}, Equal.sym(Mu(), Mst.At(ws, Ma.Sp()), Some{sp}, Equal.trans(Mu(), Mst.At(ws, Ma.Sp()), Mst.At(vs, Ma.Sp()), Some{sp}, e, a)), b)) : {U32.is_eq(_, 0) == False{} : Bool}
      ab

def above.pick(+z: S.Cpu, +y: S.Cpu, +vs: Vs(), +ws: Vs(), +w: Mm.Buffers, cz: S.Vars.cpu(vs, z), cy: S.Vars.cpu(ws, y), ab: N.Above(z), +no: {Mst.Nope(Me.Read(w, 0, 0)) == False{} : Bool}, h: Sa.Alt(Mst.Yes(Mst.Nope(Me.Read(w, 0, 0))), {Mst.At(ws, Ma.Sp()) == Mst.At(vs, Ma.Sp()) : Mu()})) -> N.Above(y):
  match h:
    case Inl{t}:
      K.ft(N.Above(y), Equal.trans(Bool, True{}, Mst.Nope(Me.Read(w, 0, 0)), False{}, Equal.sym(Bool, Mst.Nope(Me.Read(w, 0, 0)), True{}, t), no))
    case Inr{+e}:
      above.cpu(z, y, vs, ws, cz, cy, ab, e)

# the turn leaves a status: the machine is at the depth where it was
def above(+two: Nat, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +last: Bool, +rn: B.Runs(vs, two, z, i), +z0: S.Control.is(v, 0, 0), m: Lg.Makes(vs, v, y, w), says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, z, v, y, w), ab: N.Above(z), +no: {Mst.Nope(Me.Read(w, 0, 0)) == False{} : Bool}) -> N.Above(y):
  (fu, (+cz, (t, _))) = rn
  (+ws, (+run, +cy)) = m
  (_, (+us, ((+fv, (cu, tu)), (+mu, _)))) = says
  +e = {Equal.sym(T.Touches(), St.T0(vs, v), St.T0(us, v), Dt.turn(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, z, Gr.U(two), Lg.full.to(vs, fu), fv, cz, cu, t, tu), Lg.full.to(vs, fu), fv, run)) : {St.T0(us, v) == St.T0(vs, v) : T.Touches()}}
  above.pick(z, y, vs, ws, w, cz, cy, ab, no, Sd.stays(Gr.U(two), vs, v, ws, w, z0, (%e : Mst.Yes(Fi.Touches.may(Gr.U(two), _)); Sy.may.first(Gr.U(two), z, St.T0(us, v), mu)), run))

def above.one(+nu: Lr.Nums, +two: Nat, y: S.Cpu, +w: Mm.Buffers, +k: Nt.Wd, h: Qt.Returns(nu, two, y, w, k)) -> N.Above(y):
  match y h:
    case S.Cpu{_, _, _, +sp, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}}:
      %Equal.sym(U32, sp, 1, e) : {U32.is_eq(_, 0) == False{} : Bool}
      {==}

def nope.six(+w: Mm.Buffers, +q: {Me.Read(w, 0, 0) == Some{6} : Mu()}) -> {Mst.Nope(Me.Read(w, 0, 0)) == False{} : Bool}:
  %Equal.sym(Mu(), Me.Read(w, 0, 0), Some{6}, q) : {Mst.Nope(_) == False{} : Bool}
  {==}

# what an end or a place in the call says of the turn. Why.end: a trap is one of Flow too
def Kept(+more: Bool, +g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(St.Ends(more, w), Gc.And(N.Rests(g, y, w), Hp.Ex(Nt.Res, r => Gc.Alt({more == True{} : Bool}, Gc.And(Rl.Why.end(x, c, r), Gc.Alt(S.Control.is(w, 0, 0), {r == Nt.Res.trap{} : Nt.Res}))))))

def rest.end(r: Nt.Res, +more: Bool, +g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +q: Ck.Rule, +last: Bool, +rn: B.Runs(vs, N.Prog.two(g), z, i), +z0: S.Control.is(v, 0, 0), m: Lg.Makes(vs, v, y, w), says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, q, N.Prog.two(g), z, v, y, w), ab: N.Above(z),
  en: {N.Enters(g, y) == False{} : Bool}, wy: Rl.Why.end(x, c, r), s: Qt.Quits(g, 0n, y, w, r)) -> Kept(more, g, x, c, y, w):
  match r wy s:
    case Nt.Res.ret{+k, +t} wy Tuple{Tuple{+a, _}, b}:
      (Inr{(0, (a, Inl{{==}}))}, ((en, Inl{above.one(N.Prog.nums(g), N.Prog.two(g), y, w, k, b)}), (Nt.Res.ret{k, t}, Inr{(wy, Inl{a})})))
    case Nt.Res.trap{} wy +a:
      (Inr{(6, (a, Inr{Inr{Inr{{==}}}}))}, ((en, Inl{above(N.Prog.two(g), i, vs, z, v, y, w, q, more, last, rn, z0, m, says, ab, nope.six(w, a))}), (Nt.Res.trap{}, Inr{(wy, Inr{{==}})})))
    case Nt.Res.wrong{} _ s:
      Empty.absurd(Kept(more, g, x, c, y, w), s)
    case Nt.Res.more{} _ s:
      Empty.absurd(Kept(more, g, x, c, y, w), s)

# LEMMA. Ne.Rest: ./lanes_solo_near.bend
def rest(+more: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +i: U32, +vs: Vs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +q: Ck.Rule, +last: Bool, +rn: B.Runs(vs, N.Prog.two(g), z, i), +z0: S.Control.is(v, 0, 0), m: Lg.Makes(vs, v, y, w), says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, q, N.Prog.two(g), z, v, y, w), ab: N.Above(z),
  h: Ne.Rest(more, g, x, 0n, c, y, w)) -> Kept(more, g, x, Mt.Pose.call(c), y, w):
  match h:
    case Tuple{en, Inl{Tuple{+e, a}}}:
      (Inl{e}, ((en, Inl{a}), (Nt.Res.trap{}, Inl{e})))
    case Tuple{en, Inr{Tuple{None{}, Tuple{l, _}}}}:
      K.ff(Kept(more, g, x, Mt.Pose.call(c), y, w), l)
    case Tuple{en, Inr{Tuple{Some{+r}, Tuple{wy, s}}}}:
      rest.end(r, more, g, x, Mt.Pose.call(c), i, vs, z, v, y, w, q, last, rn, z0, m, says, ab, en, wy, s)
