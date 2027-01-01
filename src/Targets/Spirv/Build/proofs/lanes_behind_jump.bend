# The turn of a jump comes to the next call
# =========================================
#
# For the jumps of ./lanes_lane_call.bend. The walk of the state (Since) came from the call c to the machine zh, and the turn from there is a jump that is sure, to z2. So this turn is the last one of a way of Native, from the last call d before it:
# no other turn is such a jump (Alone of ./lanes_turns.bend), and its code word is that of no return, no mark and no end (./lanes_sprung.bend).
# LEMMA jump: Meets, or a run of c is wrong, and the rule of d holds for each word that this turn touches.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_aims.bend as Ai
import ./lanes_behind_aims.bend as Ba
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_enters.bend as En

def T() -> Tr.Act:
  Tr.Act.turn{}

def Mu() -> Data:
  Maybe<&2, U32>

# the machine is at the depth 1
def First(d: S.Cpu) -> Data:
  match d:
    case S.Cpu{_, _, _, +sp, _}:
      {U32.is_eq(sp, 1) == True{} : Bool}

def deep.not(-X: Type, d: S.Cpu, h: First(d), k: Tu.Deep(d)) -> X:
  match d h k:
    case S.Cpu{_, _, _, +sp, _} h k:
      K.ft(X, Equal.trans(Bool, True{}, U32.is_eq(sp, 1), False{}, Equal.sym(Bool, U32.is_eq(sp, 1), True{}, h), k))

# what is known of the turn: it is a jump that is sure, to the machine z2 at the depth 1, and it did not trap
def Jump(+two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Tr.Step(T(), two, zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, two, zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))))

def traps.not(-X: Type, +two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, h: Jump(two, zh, vh, z2, u), k: Tu.Traps(two, zh, vh)) -> X:
  match h k:
    case Tuple{+s, Tuple{_, Tuple{_, Tuple{+k, Tuple{+r, +n}}}}} Tuple{+d2, Tuple{+w, Tuple{+gs, Tuple{+t, +six}}}}:
      Ov.six.not(X, u, k, n, (%(K.p2.fst({w == u : Mm.Buffers}, {gs == Nil{} : N.Halfs()}, K.p2.snd({d2 == z2 : S.Cpu}, Gc.And({w == u : Mm.Buffers}, {gs == Nil{} : N.Halfs()}), Tr.step.one(T(), two, zh, vh, d2, w, gs, z2, u, Nil{}, t, s))) : {w == u : Mm.Buffers}) : {Me.Read(_, 0, 0) == Some{6} : Mu()}; six), r)

# such a turn is not alone
def alone.not(-X: Type, +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +h: Jump(N.Prog.two(g), zh, vh, z2, u), k: Tu.Alone(g, zh, vh, z2)) -> X:
  match h k:
    case Tuple{_, Tuple{+j, Tuple{+f, _}}} Inl{Tuple{_, Inl{+d}}}:
      deep.not(X, z2, f, d)
    case Tuple{_, Tuple{+j, _}} Inl{Tuple{_, Inr{Inl{+n}}}}:
      Tr.jumps.not(X, N.Prog.two(g), zh, vh, j, n)
    case _ Inl{Tuple{_, Inr{Inr{+t}}}}:
      traps.not(X, N.Prog.two(g), zh, vh, z2, u, h, t)
    case Tuple{_, Tuple{+j, _}} Inr{+b}:
      Tr.backs.not(X, N.Prog.two(g), zh, vh, b, Sp.back.not(N.Prog.two(g), zh, vh, j))

# One step back
# -------------

def Wrong(+x: Ss.Fix, +c: Mt.Pose) -> Data:
  Mt.Near(x, c)

def wrong.one(+g: N.Prog, +x: Ss.Fix, +n: Nat, +c: Mt.Pose, +d: Mt.Pose, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, b: Mt.Way(n, N.Prog.blocks(g), c, d), +w: Wrong(x, d)) -> Wrong(x, c):
  (b, t) = b
  Mt.near.way(n, x, c, d, (%e : Mt.Blocks(n, _, c, d); b), t, w)

# The turn
# --------

def Said(+q: Ck.Rule, +last: Bool, +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Sy.Step.says(T(), False{}, False{}, last, q, N.Prog.two(g), zh, vh, z2, u))

def Done(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +d: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Wrong(x, d), Gc.And({N.Enters(g, z2) == True{} : Bool}, Said(q, last, g, zh, vh, z2, u)))

def here.enters(+g: N.Prog, +x: Ss.Fix, +l: Nat, e: Mt.Pose, +z: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, h: Mt.Here(g, x, l, e, z, u, cs)) -> Gc.Alt({N.Enters(g, z) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(e)) == Fl.Step.wrong{} : Fl.Step}):
  match e h:
    case Mt.Pose{+c, +w, _, +s, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{k, _}, _}}}}}}}}:
      En.enters(g, l, c, w, z, u, cs, s, k)

def enters.of(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +d: Mt.Pose, +e: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +b: Mt.Blocks(1n, N.Prog.blocks(g), d, e), +y: Said(q, last, g, zh, vh, z2, u),
  h: Gc.Alt({N.Enters(g, z2) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(e)) == Fl.Step.wrong{} : Fl.Step})) -> Done(q, last, g, x, d, zh, vh, z2, u):
  match h:
    case Inl{+k}:
      Inr{(k, y)}
    case Inr{+w}:
      Inl{Mt.near.one(x, N.Prog.blocks(g), d, e, eb, b, w)}

def next.of(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, e: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +y: Said(q, last, g, zh, vh, z2, u), h: Mt.Next(1n, g, x, l, d, cs, e, z2, u, hs)) -> Done(q, last, g, x, d, zh, vh, z2, u):
  match e h:
    case Mt.Pose{+c, +w, +m, +s, +zs} Tuple{+b, Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}}:
      enters.of(q, last, g, x, d, Mt.Pose{c, w, m, s, zs}, zh, vh, z2, u, eb, b, y, here.enters(g, x, l, Mt.Pose{c, w, m, s, zs}, z2, u, S.Cells.with(cs, m), k))

def ahead(more: Bool, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: Jump(N.Prog.two(g), zh, vh, z2, u), +y: Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, z2, u), h: Nx.Ahead(more, g, x, l, d, cs, zh, vh, z2, u)) -> Done(q, last, g, x, d, zh, vh, z2, u):
  match more h:
    case True{} Tuple{a, _}:
      alone.not(Done(q, last, g, x, d, zh, vh, z2, u), g, zh, vh, z2, u, j, a)
    case False{} Inl{Inl{Tuple{+e, Tuple{+hs, Tuple{_, k}}}}}:
      next.of(q, last, g, x, l, d, cs, e, zh, vh, z2, u, hs, eb, (K.p2.fst(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))), j), y), k)
    case False{} Inl{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +b}}}}}}}:
      alone.not(Done(q, last, g, x, d, zh, vh, z2, u), g, zh, vh, z2, u, j, Inr{b})
    case False{} Inr{Tuple{_, Tuple{Tuple{a, _}, _}}}:
      alone.not(Done(q, last, g, x, d, zh, vh, z2, u), g, zh, vh, z2, u, j, a)

def step.at(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: Jump(N.Prog.two(g), zh, vh, z2, u), o: Tr.One(z1, u1, gs, z2, u, Nil{}),
  +y: Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, z1, u1), +h: Nx.Ahead(more, g, x, l, d, cs, zh, vh, z1, u1)) -> Done(q, last, g, x, d, zh, vh, z2, u):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      ahead(more, q, last, g, x, l, d, cs, zh, vh, z2, u, eb, j, (%a : Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, _, u); (%b : Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, z1, _); y)), (%a : Nx.Ahead(more, g, x, l, d, cs, zh, vh, _, u); (%b : Nx.Ahead(more, g, x, l, d, cs, zh, vh, z1, _); h)))

def turn.zero(+two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, s: Tr.Step(T(), two, zh, vh, z2, u, Nil{})) -> S.Control.is(vh, 0, 0):
  (_, (_, (_, (((z, _), _), _)))) = s
  z

def there(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: Jump(N.Prog.two(g), zh, vh, z2, u), +w: Sp.Sprung(zh, vh), h: Nx.There(q, last, g, x, l, d, cs, zh, vh)) -> Done(q, last, g, x, d, zh, vh, z2, u):
  match h:
    case Inl{Inl{Tuple{+more, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+s, Tuple{+y, k}}}}}}}}:
      step.at(q, last, g, x, l, d, cs, zh, vh, more, z1, u1, gs, z2, u, eb, j, Tr.step.one(T(), N.Prog.two(g), zh, vh, z1, u1, gs, z2, u, Nil{}, s, K.p2.fst(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))), j)), y, k)
    case Inl{Inr{Tuple{+d3, Tuple{+y, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{s, _}}}}}}}}:
      Sp.bulk.not(Done(q, last, g, x, d, zh, vh, z2, u), N.Prog.two(g), zh, vh, z1, u1, gs, d3, y, w, s)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{r}}}}}}}}}:
      Sp.ret.not(Done(q, last, g, x, d, zh, vh, z2, u), zh, vh, w, r)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{r}}}}}}}}}:
      Sp.exit.not(Done(q, last, g, x, d, zh, vh, z2, u), zh, vh, turn.zero(N.Prog.two(g), zh, vh, z2, u, K.p2.fst(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))), j)), w, r)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+a, Tuple{+z1, Tuple{+u1, Tuple{+ks, Tuple{o, Tuple{t, Tuple{p, _}}}}}}}}}}}:
      Sp.gives.not(Done(q, last, g, x, d, zh, vh, z2, u), N.Prog.two(g), z1, u1, Sp.hosts(a, N.Prog.two(g), z1, u1, zh, vh, ks, o, t, w), p)

# The place of the last call
# --------------------------

def like.trans(a: S.Space, b: S.Space, c: S.Space, h: Tu.Space.like(a, b), k: Tu.Space.like(b, c)) -> Tu.Space.like(a, c):
  match a b c h k:
    case S.Space{+s1, +l1, +b1, +o1, +r1, _} S.Space{+s2, +l2, +b2, +o2, +r2, _} S.Space{+s3, +l3, +b3, +o3, +r3, _} Tuple{+p1, Tuple{+p2, Tuple{+p3, Tuple{+p4, +p5}}}} Tuple{+q1, Tuple{+q2, Tuple{+q3, Tuple{+q4, +q5}}}}:
      (Equal.trans(Nat, s3, s2, s1, q1, p1), (Equal.trans(Nat, l3, l2, l1, q2, p2), (Equal.trans(Nat, b3, b2, b1, q3, p3), (Equal.trans(Nat, o3, o2, o1, q4, p4), K.le.trans(Gc.Regs.end(r1), Gc.Regs.end(r2), Gc.Regs.end(r3), p5, q5)))))

def stays.like(c: Mt.Pose, d: Mt.Pose, h: Mt.Stays(c, d)) -> Tu.Space.like(Nx.Pose.space(c), Nx.Pose.space(d)):
  match c d h:
    case Mt.Pose{_, _, _, _, _} Mt.Pose{_, _, _, _, _} Tuple{a, _}:
      a

def like.same(a: S.Space) -> Tu.Space.like(a, a):
  match a:
    case S.Space{_, _, _, _, +r, _}:
      ({==}, ({==}, ({==}, ({==}, K.le.refl(Gc.Regs.end(r))))))

def like.far(n: Nat, +bs: S.Blocks(), +c: Mt.Pose, +d: Mt.Pose, h: Mt.Blocks(n, bs, c, d)) -> Tu.Space.like(Nx.Pose.space(c), Nx.Pose.space(d)):
  match n h:
    case 0n +e:
      %e : Tu.Space.like(Nx.Pose.space(c), Nx.Pose.space(_))
      like.same(Nx.Pose.space(c))
    case 1n+(+k) Tuple{+f, Tuple{Tuple{_, Tuple{s, _}}, Tuple{_, r}}}:
      like.trans(Nx.Pose.space(c), Nx.Pose.space(f), Nx.Pose.space(d), stays.like(c, f, s), like.far(k, bs, f, d, r))

def where.back(+l: Nat, +y: Rt.Layout, cs: S.Cells, +m: Bl.Words(), a: S.Space, b: S.Space, p: Bl.Where, k: Tu.Space.like(a, b), h: Bl.Where.is(l, y, S.Cells.with(cs, m), b, p)) -> Bl.Where.is(l, y, cs, a, p):
  match cs a b p k h:
    case S.Cells{_, _, _, _} S.Space{+s1, +l1, +b1, +o1, _, _} S.Space{+s2, +l2, +b2, +o2, _, _} Bl.Where{+q, _, +ks, +w, +x, +far} Tuple{+p1, Tuple{+p2, Tuple{+p3, Tuple{+p4, _}}}} Tuple{+e, Tuple{+e2, Tuple{+e3, +r}}}:
      ((%p1 : {q == R.Places{_, l1, o1} : R.Places}; (%p2 : {q == R.Places{s2, _, o1} : R.Places}; (%p4 : {q == R.Places{s2, l2, _} : R.Places}; e))), (e2, ((%p3 : {Nat.add(w, S.Watch.words()) == _ : Nat}; e3), r)))

# LEMMA
# -----

def Jumped(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Wrong(x, c), Gc.And(Hp.Ex(Nat, n => Hp.Ex(Mt.Pose, e => Mt.Next(1n+n, g, x, l, c, cs, e, z2, u, hh))),
    Hp.Ex(Bl.Where, p => Gc.And(Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p), Gc.And(Said(Kr.Rule(n9, x, p), last, g, zh, vh, z2, u), Ai.Aims(Ai.Top(g), zh, vh))))))

def jumped.met(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +p: Bl.Where, +w: Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p), +y: Said(Kr.Rule(n9, x, p), last, g, zh, vh, z2, u), +k: Tr.Jumps(True{}, N.Prog.two(g), zh, vh), h: Mt.Meets(g, x, l, c, cs, zh, vh, z2, u, hh)) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{ai, n}}:
      Inr{(n, (p, (w, (y, Ba.sure(g, zh, vh, k, ai)))))}

def jumped.done(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +n: Nat, +c: Mt.Pose, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +p: Bl.Where, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +b: Mt.Way(n, N.Prog.blocks(g), c, d), +w: Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p), +ju: Tr.Jumps(True{}, N.Prog.two(g), zh, vh), h: Done(Kr.Rule(n9, x, p), last, g, x, d, zh, vh, z2, u),
  m: {N.Enters(g, z2) == True{} : Bool} -> Mt.Meets(g, x, l, c, cs, zh, vh, z2, u, hh)) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u):
  match h:
    case Inl{+o}:
      Inl{wrong.one(g, x, n, c, d, eb, b, o)}
    case Inr{Tuple{+k, +y}}:
      jumped.met(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u, p, w, y, ju, m(k))

def jumps.of(+two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, h: Jump(two, zh, vh, z2, u)) -> Tr.Jumps(True{}, two, zh, vh):
  (_, (k, _)) = h
  k

def jumped.found(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: Jump(N.Prog.two(g), zh, vh, z2, u), +k: Sp.Sprung(zh, vh), h: Nx.Found(n9, last, g, x, l, c, cs, zh, vh, hh),
  m: {N.Enters(g, z2) == True{} : Bool} -> Mt.Meets(g, x, l, c, cs, zh, vh, z2, u, hh)) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+n, Tuple{+d, Tuple{Tuple{+b, +tk}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+p, Tuple{Tuple{_, w}, Tuple{_, t}}}}}}}}}}}:
      jumped.done(n9, last, g, x, l, n, c, d, cs, zh, vh, hh, z2, u, p, eb, (b, tk), where.back(l, N.Prog.layout(g), cs, Mt.Pose.mem(d), Nx.Pose.space(c), Nx.Pose.space(d), p, like.far(n, N.Prog.blocks(g), c, d, b), w), jumps.of(N.Prog.two(g), zh, vh, z2, u, j), there(Kr.Rule(n9, x, p), last, g, x, l, d, S.Cells.with(cs, Mt.Pose.mem(d)), zh, vh, z2, u, eb, j, k, t), m)

def open.of(+two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, h: Tr.Jumps(True{}, two, zh, vh)) -> S.Control.is(vh, 0, 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{c, _}, _}, _}}}}}}:
      c

def jump.at(+n9: Nat, nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +h: Mt.Here(g, x, l, c, z, v, cs), +s: N.Since(j, l, g, z, v, zh, vh, last, hh),
  +t: Jump(N.Prog.two(g), zh, vh, z2, u), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +k: Tr.Jumps(True{}, N.Prog.two(g), zh, vh), w: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, l, g, z, v, zh, vh, hh))) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u):
  match w:
    case Tuple{+as, Tuple{+a1, Tuple{+b1, fl}}}:
      jumped.found(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u, Mt.same.blocks(g, x, l, c, z, v, cs, h), t, Sp.sprung(N.Prog.two(g), zh, vh, k), nl(n9)(last)(g)(x)(l)(c)(z)(v)(cs)(as)(zh)(vh)(hh)(h)((a1, b1))(fl)(open.of(N.Prog.two(g), zh, vh, k)),
        en => ml(g)(x)(l)(c)(z)(v)(cs)(j)(zh)(vh)(last)(hh)(u)(z2)(h)(s)(st)(en)(Sp.back.not(N.Prog.two(g), zh, vh, k))(Sp.poor.of(l, N.Prog.two(g), zh, vh, k)))

# LEMMA. From the state of the walk, and what is known of the turn
def jump(+n9: Nat, nl: Nx.Next.law(), ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +h: Mt.Here(g, x, l, c, z, v, cs), +s: N.Since(j, l, g, z, v, zh, vh, last, hh), +t: Jump(N.Prog.two(g), zh, vh, z2, u)) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z2, u):
  jump.at(n9, nl, ml, j, last, g, x, l, c, z, v, cs, zh, vh, hh, z2, u, h, s, t, K.p2.fst(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))), t),
    K.p2.fst(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool}))), K.p2.snd(Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), Gc.And(Tr.Jumps(True{}, N.Prog.two(g), zh, vh), Gc.And(First(z2), Hp.Ex(U32, k => Gc.And({Me.Read(u, 0, 0) == Some{k} : Mu()}, {U32.is_eq(6, k) == False{} : Bool})))), t)),
    Sf.of.since(j, l, g, z, v, zh, vh, last, hh, s))

# The same in two steps
# ---------------------
#
# The lane knows its own slice, and what the turn did there, only when the turn of the walk is known. So first the turn from the word at pc (LEMMA begin), and then the next call (LEMMA finish)

# n blocks from c to the last call d, with the places p, and the turn from there to z1 and u1
def Turns(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +n: Nat, +d: Mt.Pose, +p: Bl.Where, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs()) -> Data:
  Gc.And(Gc.And(Mt.Way(n, N.Prog.blocks(g), c, d), Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p)), Gc.And(Tr.Step(T(), N.Prog.two(g), zh, vh, z1, u1, gs), Gc.And(Sy.Step.says(T(), False{}, more, last, Kr.Rule(n9, x, p), N.Prog.two(g), zh, vh, z1, u1), Nx.Ahead(more, g, x, l, d, S.Cells.with(cs, Mt.Pose.mem(d)), zh, vh, z1, u1))))

def Turn(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Mt.Pose, d => Hp.Ex(Bl.Where, p => Hp.Ex(Bool, more => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Turns(n9, last, g, x, l, c, cs, zh, vh, n, d, p, more, z1, u1, gs))))))))

def begin.there(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +n: Nat, +d: Mt.Pose, +p: Bl.Where, +b: Mt.Way(n, N.Prog.blocks(g), c, d), +w: Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p), +o0: S.Control.is(vh, 0, 0), +k: Sp.Sprung(zh, vh), h: Nx.There(Kr.Rule(n9, x, p), last, g, x, l, d, S.Cells.with(cs, Mt.Pose.mem(d)), zh, vh)) -> Turn(n9, last, g, x, l, c, cs, zh, vh):
  match h:
    case Inl{Inl{Tuple{+more, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+s, Tuple{+y, +a}}}}}}}}:
      (n, (d, (p, (more, (z1, (u1, (gs, ((b, w), (s, (y, a))))))))))
    case Inl{Inr{Tuple{+d3, Tuple{+y, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{s, _}}}}}}}}:
      Sp.bulk.not(Turn(n9, last, g, x, l, c, cs, zh, vh), N.Prog.two(g), zh, vh, z1, u1, gs, d3, y, k, s)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{r}}}}}}}}}:
      Sp.ret.not(Turn(n9, last, g, x, l, c, cs, zh, vh), zh, vh, k, r)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{r}}}}}}}}}:
      Sp.exit.not(Turn(n9, last, g, x, l, c, cs, zh, vh), zh, vh, o0, k, r)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+a, Tuple{+z1, Tuple{+u1, Tuple{+ks, Tuple{o, Tuple{t, Tuple{q, _}}}}}}}}}}}:
      Sp.gives.not(Turn(n9, last, g, x, l, c, cs, zh, vh), N.Prog.two(g), z1, u1, Sp.hosts(a, N.Prog.two(g), z1, u1, zh, vh, ks, o, t, k), q)

def begin.found(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +o: S.Control.is(vh, 0, 0), +k: Sp.Sprung(zh, vh), h: Nx.Found(n9, last, g, x, l, c, cs, zh, vh, hh)) -> Gc.Alt(Wrong(x, c), Turn(n9, last, g, x, l, c, cs, zh, vh)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+n, Tuple{+d, Tuple{Tuple{+b, +tk}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+p, Tuple{Tuple{_, w}, Tuple{_, t}}}}}}}}}}}:
      Inr{begin.there(n9, last, g, x, l, c, cs, zh, vh, n, d, p, (b, tk), where.back(l, N.Prog.layout(g), cs, Mt.Pose.mem(d), Nx.Pose.space(c), Nx.Pose.space(d), p, like.far(n, N.Prog.blocks(g), c, d, b), w), o, k, t)}

def begin.at(+n9: Nat, nl: Nx.Next.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +h: Mt.Here(g, x, l, c, z, v, cs), +o: S.Control.is(vh, 0, 0), +k: Sp.Sprung(zh, vh), w: Hp.Ex(Tr.Acts(), as => Sf.On(as, False{}, last, l, g, z, v, zh, vh, hh))) -> Gc.Alt(Wrong(x, c), Turn(n9, last, g, x, l, c, cs, zh, vh)):
  match w:
    case Tuple{+as, Tuple{+a1, Tuple{+b1, fl}}}:
      begin.found(n9, last, g, x, l, c, cs, zh, vh, hh, o, k, nl(n9)(last)(g)(x)(l)(c)(z)(v)(cs)(as)(zh)(vh)(hh)(h)((a1, b1))(fl)(o))

# LEMMA
def begin(+n9: Nat, nl: Nx.Next.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +h: Mt.Here(g, x, l, c, z, v, cs), +s: N.Since(j, l, g, z, v, zh, vh, last, hh), +o: S.Control.is(vh, 0, 0), +k: Sp.Sprung(zh, vh)) -> Gc.Alt(Wrong(x, c), Turn(n9, last, g, x, l, c, cs, zh, vh)):
  begin.at(n9, nl, last, g, x, l, c, z, v, cs, zh, vh, hh, h, o, k, Sf.of.since(j, l, g, z, v, zh, vh, last, hh, s))

# LEMMA
def finish(+n9: Nat, ml: Mt.Meets.law(), +j: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +n: Nat, +d: Mt.Pose, +p: Bl.Where, +more: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +h: Mt.Here(g, x, l, c, z, v, cs), +s: N.Since(j, l, g, z, v, zh, vh, last, hh), +t: Jump(N.Prog.two(g), zh, vh, z1, u1), +k: Tr.Jumps(True{}, N.Prog.two(g), zh, vh), w: Turns(n9, last, g, x, l, c, cs, zh, vh, n, d, p, more, z1, u1, Nil{})) -> Jumped(n9, last, g, x, l, c, cs, zh, vh, hh, z1, u1):
  match w:
    case Tuple{Tuple{+b, +w}, Tuple{+st, Tuple{+y, +a}}}:
      +eb = {Mt.same.blocks(g, x, l, c, z, v, cs, h) : {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}}
      jumped.done(n9, last, g, x, l, n, c, d, cs, zh, vh, hh, z1, u1, p, eb, b, w, k, ahead(more, Kr.Rule(n9, x, p), last, g, x, l, d, S.Cells.with(cs, Mt.Pose.mem(d)), zh, vh, z1, u1, eb, t, y, a),
        en => ml(g)(x)(l)(c)(z)(v)(cs)(j)(zh)(vh)(last)(hh)(u1)(z1)(h)(s)(st)(en)(Sp.back.not(N.Prog.two(g), zh, vh, k))(Sp.poor.of(l, N.Prog.two(g), zh, vh, k)))
