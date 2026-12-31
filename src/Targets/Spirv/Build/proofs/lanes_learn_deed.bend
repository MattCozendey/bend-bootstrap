# The kind learns, from its turn to the noted forks
# ==================================================
#
# LEMMA learns: all of the passes, from what the kind of the turn says (lanes_learn_kind.bend) and what the lane has at the jump. The jump goes on with the frames fs, or with the bottom frame when there are none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/learn_pass.bend as Lp
import ../../Machine/proofs/park_out.bend as Po
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_now.bend as Nw
import ./lanes_learns.bend as Ln
import ./lanes_learns_slice.bend as Sl
import ./lanes_learns_pass.bend as Lq
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_bottom.bend as Bm
import ./lanes_learn_before.bend as Bf
import ./lanes_learn_begins.bend as Lb
import ./lanes_learn_turn.bend as Lt
import ./lanes_learn_kind.bend as Kd
import ./lanes_learn_bottom.bend as Bo
import ../../Machine/proofs/lets.bend as Le

def Vals() -> Data:
  List<&2, U32>

# the words of the frame that the jump goes on with
def Low(+xs: Vals()) -> U32:
  J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))

def High(+xs: Vals()) -> U32:
  J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))

# what the lane has behind the head of the turn, whatever the instruction is. ln: how many lanes take part, m: the mode
def Ready(+xs: Vals(), +v: Mm.Buffers, +two: Nat, +ln: U32, +m: U32) -> Data:
  K.P2(K.P2({List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, S.Vars.has(xs, G.Vars(), ln)), K.P2(K.P2(S.Vars.has(xs, G.Late.var(), 2), S.Vars.has(xs, G.Stage(), 0)), K.P2(K.P2(S.Vars.has(xs, G.Again(), 0), S.Vars.has(xs, G.Fail(), 0)),
    K.P2(Bo.Alone(xs, v, two, m), Hp.Ex(U32, g => {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>})))))

def goto.is(b: Bool, +c: U32, +e: {J.Jump.is_goto(c) == b : Bool}, +h: {b == True{} : Bool}) -> {c == J.Goto() : U32}:
  Q.eq.of(c, J.Goto(), Equal.trans(Bool, J.Jump.is_goto(c), b, True{}, e, h))

def two.yes(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} +b0:
      K.ff(K.P2({False{} == True{} : Bool}, {b0 == True{} : Bool}), h)

# the instruction goto is no other jump
def way.goto(w: Lt.Way, +c: U32, +e: {c == J.Goto() : U32}, h: {U32.and(c, 127) == Lt.Num(w) : U32}) -> {w == Lt.Way.goto{} : Lt.Way}:
  match w:
    case Lt.Way.goto{}:
      {==}
    case Lt.Way.one{}:
      K.ff({Lt.Way.one{} == Lt.Way.goto{} : Lt.Way}, Equal.cong(U32, Bool, z => U32.is_eq(z, Lt.Num(Lt.Way.one{})), U32.and(J.Goto(), 127), Lt.Num(Lt.Way.one{}), (%e : {U32.and(_, 127) == Lt.Num(Lt.Way.one{}) : U32}; h)))
    case Lt.Way.two{}:
      K.ff({Lt.Way.two{} == Lt.Way.goto{} : Lt.Way}, Equal.cong(U32, Bool, z => U32.is_eq(z, Lt.Num(Lt.Way.two{})), U32.and(J.Goto(), 127), Lt.Num(Lt.Way.two{}), (%e : {U32.and(_, 127) == Lt.Num(Lt.Way.two{}) : U32}; h)))

def fetched(+w: Lt.Way, +xs: Vals(), +r: Le.Room(xs), +ea: {U32.and(T.D(xs, Ma.Code()), 127) == Lt.Num(w) : U32}, +hq: S.Vars.has(xs, G.Late.var(), 2), +ha: S.Vars.has(xs, G.Again(), 0), +hs: S.Vars.has(xs, Ma.Sp(), 1), +hf: S.Vars.has(xs, G.Fail(), 0)) ->
  Lt.Fetched(xs, T.D(xs, Ma.Code()), w, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.Left()), T.D(xs, Ma.Pc())):
  (((T.held(xs, Ma.Code(), r, {==}), ea), (T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.XHi(), r, {==}), (T.held(xs, Ma.YL(), r, {==}), T.held(xs, Ma.YHi(), r, {==}))))),
    ((T.held(xs, Ma.PD(), r, {==}), (hq, (T.held(xs, Ma.Left(), r, {==}), T.held(xs, Ma.Pc(), r, {==})))), (ha, (hs, hf))))

def Turned(+vs: Vals(), +v: Mm.Buffers, +xs: Vals()) -> Data:
  Lt.Turned(vs, v, xs, v, Low(xs), High(xs), T.D(xs, Ma.Pc()), T.D(xs, Ma.Left()))

# with the values as they are: c, l0 and w are the instruction, the frame and the jump
def bottom.at(+c: U32, +yl: U32, w: Lt.Way, +ec: {c == J.Goto() : U32}, +el: {yl == G.Bottom.bytes() : U32}, +ew: {w == Lt.Way.goto{} : Lt.Way}, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +two: Nat, +m: U32, +xl: U32, +xh: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +a: U32, +ln: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hn: S.Vars.has(xs, G.Vars(), ln), +hq: S.Vars.has(xs, G.Late.var(), 2), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v),
  f: Lt.Fetched(xs, c, w, xl, xh, yl, yh, d, k, p), o: Bo.Alone(xs, v, two, m), +h1: {Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, +ef: {J.Jump.is_frame(J.Jump.word(c, xh, yh)) == True{} : Bool}, +ek: {U32.is_ne(k, 0) == True{} : Bool}, +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{a} : Maybe<&2, U32>}) ->
  Lt.Turned(vs, v, xs, v, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), p, k):
  %Equal.sym(U32, c, J.Goto(), ec) : Lt.Turned(vs, v, xs, v, J.Jump.word(_, xl, yl), J.Jump.word(_, xh, yh), p, k)
  %Equal.sym(U32, yl, G.Bottom.bytes(), el) : Lt.Turned(vs, v, xs, v, J.Jump.word(J.Goto(), xl, _), J.Jump.word(J.Goto(), xh, yh), p, k)
  Bo.turned(vs, v, xs, two, m, xl, xh, yh, d, k, p, a, long, head, (%ec : Lt.Fetched(xs, _, Lt.Way.goto{}, xl, xh, G.Bottom.bytes(), yh, d, k, p); %el : Lt.Fetched(xs, c, Lt.Way.goto{}, xl, xh, _, yh, d, k, p); %ew : Lt.Fetched(xs, c, _, xl, xh, yl, yh, d, k, p); f), o,
    (%ec : {Bool.and(J.Jump.is_goto(_), U32.is_eq(xh, 1920)) == False{} : Bool}; h1), (%ec : {J.Jump.is_frame(J.Jump.word(_, xh, yh)) == True{} : Bool}; ef), ek, rd, Lt.marked(Lt.Way.goto{}, xs, v, T.room(xs, long), ln, hn, hq))

def turned.if(b: Bool, +w: Lt.Way, +vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +two: Nat, +m: U32, +a: U32, +ln: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hn: S.Vars.has(xs, G.Vars(), ln), +hq: S.Vars.has(xs, G.Late.var(), 2), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +ea: {U32.and(T.D(xs, Ma.Code()), 127) == Lt.Num(w) : U32},
  +f: Lt.Fetched(xs, T.D(xs, Ma.Code()), w, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.Left()), T.D(xs, Ma.Pc())), +o: Bo.Alone(xs, v, two, m), +h1: {Bool.and(J.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(T.D(xs, Ma.XHi()), 1920)) == False{} : Bool},
  +ef: {J.Jump.is_frame(High(xs)) == True{} : Bool}, +ek: {U32.is_ne(T.D(xs, Ma.Left()), 0) == True{} : Bool}, +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{a} : Maybe<&2, U32>}, +e: {Bool.and(J.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(Low(xs), G.Bottom.bytes())) == b : Bool}) -> Turned(vs, v, xs):
  match b:
    case False{}:
      Lt.turn(w, vs, v, xs, v, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.Left()), T.D(xs, Ma.Pc()), ln, long, head, f, hq, hn, ((h1, e), (ef, ek)))
    case True{}:
      +c = T.D(xs, Ma.Code())
      +h = {two.yes(J.Jump.is_goto(c), U32.is_eq(Low(xs), G.Bottom.bytes()), e) : K.P2({J.Jump.is_goto(c) == True{} : Bool}, {U32.is_eq(Low(xs), G.Bottom.bytes()) == True{} : Bool})}
      +ec = {Q.eq.of(c, J.Goto(), K.p2.fst({J.Jump.is_goto(c) == True{} : Bool}, {U32.is_eq(Low(xs), G.Bottom.bytes()) == True{} : Bool}, h)) : {c == J.Goto() : U32}}
      +el = {(%ec : {J.Jump.word(_, T.D(xs, Ma.XL()), T.D(xs, Ma.YL())) == G.Bottom.bytes() : U32}; Q.eq.of(Low(xs), G.Bottom.bytes(), K.p2.snd({J.Jump.is_goto(c) == True{} : Bool}, {U32.is_eq(Low(xs), G.Bottom.bytes()) == True{} : Bool}, h))) : {T.D(xs, Ma.YL()) == G.Bottom.bytes() : U32}}
      bottom.at(c, T.D(xs, Ma.YL()), w, ec, el, way.goto(w, c, ec, ea), vs, v, xs, two, m, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.Left()), T.D(xs, Ma.Pc()), a, ln, long, hn, hq, head, f, o, h1, ef, ek, rd)

# LEMMA. The turn that begins the walk, from what its kind says
def turned(+vs: Vals(), +v: Mm.Buffers, +xs: Vals(), +two: Nat, +ln: U32, +m: U32, +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), h: Ready(xs, v, two, ln, m), l: Kd.Looked(xs)) -> Gc.And(Turned(vs, v, xs), {J.Jump.is_frame(High(xs)) == True{} : Bool}):
  ((+long, +hn), ((+hq, _), ((+ha, +hf), (+o, (+a, +rd))))) = h
  (+w, (+ea, (+hs, (+h1, (+ef, +ek))))) = l
  (turned.if(Bool.and(J.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(Low(xs), G.Bottom.bytes())), w, vs, v, xs, two, m, a, ln, long, hn, hq, head, ea, fetched(w, xs, T.room(xs, long), ea, hq, ha, hs, hf), o, h1, ef, ek, rd, {==}), ef)

# All passes
# ----------

# what the state gives at the jump, in the memory m0 of now. The frames of the jump are asked for only when its word is that of a frame
def At(+lane: Nat, +c: Ss.Call, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  K.P2(K.P2(J.Stands(lane, cs, s, v), S.Space.at(nn, v, s)), K.P2(K.P2(W.In(v, 0, Gr.U(Po.L(two, 49n))), {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}), K.P2(Nw.Room.now(S.Cells.mem(cs), s, 0n), Lw.Words(S.Cells.mem(cs), nn, ms, v, 1, 0n))))

def Goes.on(+c: Ss.Call, +nn: Lr.Nums, +m0: H.Mem(), +y: S.Lay, +shown: H.Spots(), +l: U32, +h: U32) -> Data:
  Hp.Ex(S.Frames(), fs => Gc.And(Nw.On(S.Call.frames(c), fs), Ln.Points(nn, m0, y, shown, fs, l, h)))

def walked(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start0: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +xs: Vals(), +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start0), +vw: Sc.View(v, bs, start0, size),
  +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +fu: Lq.Fine(us), +ks: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs), a: At(lane, c, nn, ms, two, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, v), g: Goes.on(c, nn, m0, S.Lay{ns, os}, shown, Low(xs), High(xs)), t: Turned(vs, v, xs)) ->
  Lq.Learnt(c, Lq.Then(T.D(xs, Ma.Pc()), us), n, start0, size, vs, v, bs, 0, nn, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  ((+st, +hsp), ((+hi, +fl), (+nu, +hwo))) = a
  (+fs, (+o, +fw)) = g
  Lq.learns(c, us, n, start0, size, vs, v, bs, 0, nn, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, xs, T.D(xs, Ma.Left()), T.D(xs, Ma.Pc()), Low(xs), High(xs), fs, fz, hr, h0, hb, vw, long, fu, ks, st, hsp, hi, fl, nu, hwo, o, fw, t)

def looked(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start0: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +xs: Vals(), +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start0), +vw: Sc.View(v, bs, start0, size),
  +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +fu: Lq.Fine(us), +ks: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs), +a: At(lane, c, nn, ms, two, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, v), g: {J.Jump.is_frame(High(xs)) == True{} : Bool} -> Goes.on(c, nn, m0, S.Lay{ns, os}, shown, Low(xs), High(xs)),
  t: Gc.And(Turned(vs, v, xs), {J.Jump.is_frame(High(xs)) == True{} : Bool})) ->
  Lq.Learnt(c, Lq.Then(T.D(xs, Ma.Pc()), us), n, start0, size, vs, v, bs, 0, nn, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (t1, e) = t
  walked(c, us, n, start0, size, vs, v, bs, nn, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, xs, fz, hr, h0, hb, vw, long, fu, ks, a, g(e), t1)

def room.of(+xs: Vals(), +v: Mm.Buffers, +two: Nat, +ln: U32, +m: U32, h: Ready(xs, v, two, ln, m)) -> K.P2({List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, S.Vars.has(xs, G.Vars(), ln)):
  (a, _) = h
  a

def asked.of(+xs: Vals(), +v: Mm.Buffers, +two: Nat, +ln: U32, +m: U32, h: Ready(xs, v, two, ln, m)) -> K.P2(S.Vars.has(xs, G.Late.var(), 2), S.Vars.has(xs, G.Stage(), 0)):
  (_, (a, _)) = h
  a

# LEMMA. n: the number of the lane, vs, bs: before its turn, v: the view of its slice, xs: its variables behind the head of the turn; ln: how many lanes take part, m: the mode; us: variables that stay
def learns(+c: Ss.Call, +us: Le.Sets(), +n: U32, +start0: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +xs: Vals(), +ln: U32, +m: U32, +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hr: S.Vars.has(vs, Ma.Run(), 1), +h0: S.Vars.has(vs, G.Stage(), 0), +hb: Sc.Based(vs, start0), +vw: Sc.View(v, bs, start0, size),
  +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +rd: Ready(xs, v, two, ln, m), +fu: Lq.Fine(us), +ks: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Ln.Kept(two, us)}, xs), +a: At(lane, c, nn, ms, two, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, v), g: {J.Jump.is_frame(High(xs)) == True{} : Bool} -> Goes.on(c, nn, m0, S.Lay{ns, os}, shown, Low(xs), High(xs)),
  e: Kd.Learns(L.Deed.of(n, Me.St{vs, bs}))) ->
  Lq.Learnt(c, Lq.Then(T.D(xs, Ma.Pc()), us), n, start0, size, vs, v, bs, 0, nn, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  +q1 = {room.of(xs, v, two, ln, m, rd) : K.P2({List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, S.Vars.has(xs, G.Vars(), ln))}
  +q2 = {asked.of(xs, v, two, ln, m, rd) : K.P2(S.Vars.has(xs, G.Late.var(), 2), S.Vars.has(xs, G.Stage(), 0))}
  +long = {K.p2.fst({List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, S.Vars.has(xs, G.Vars(), ln), q1) : {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
  looked(c, us, n, start0, size, vs, v, bs, nn, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, xs, fz, hr, h0, hb, vw, long, fu, ks, a, g,
    turned(vs, v, xs, two, ln, m, head, rd, Kd.kind(n, vs, bs, xs, v, start0, size, ln, fz, hb, vw, head, long, K.p2.snd({List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, S.Vars.has(xs, G.Vars(), ln), q1),
      K.p2.fst(S.Vars.has(xs, G.Late.var(), 2), S.Vars.has(xs, G.Stage(), 0), q2), K.p2.snd(S.Vars.has(xs, G.Late.var(), 2), S.Vars.has(xs, G.Stage(), 0), q2), e)))
