# A lane that wrote base or many is at the start of its call
# ==========================================================
#
# Between the memories u and w the slice of the lane l changed in the words base and many only (Moved of ./lanes_links_tasks.bend).
#
#   steady, up, counted   LEMMAS: what the frames of the state ask for
#   now                   LEMMA: Start.now of ./lanes_lane_call.bend
#   status                LEMMA: there the word 0 of the first lane is 0

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as Sn
import ./lanes_next_call.bend as Nc
import ./lanes_lane_call.bend as Lc
import ../../Machine/proofs/writes.bend as W
import ./lanes_kept_back.bend as Kb
import ./lanes_known_on.bend as Ko
import ./lanes_shows_views.bend as Vi
import ./lanes_links_slice.bend as Is
import ./lanes_links_sim.bend as R
import ./lanes_links_tasks.bend as Tt
import ../../Code/impl.bend as Cd
import ../../Link/proofs/state.bend as Ls
import ./lanes_boots_act.bend as Boa
import ./lanes_ground.bend as E
import ./lanes_clean_code.bend as Cc

def Mu() -> Data:
  Maybe<&2, U32>

# The words of control
# --------------------

# LEMMA: a word of the slice, but base and many
def raw(+l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {R.Is.loose(Sl.Slice.links(two), p) == False{} : Bool}, h: Tt.Moved(two, l, u, w)) ->
  {Me.Read(w, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, +s}}}:
      +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
      K.trans3(Mu(), Me.Read(w, 0, j), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Equal.sym(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(w, 0, j), Kb.in.view(x, w, l, two, p, lt, vx)), R.same(two, v, x, p, lt, nl, s), Kb.in.view(v, u, l, two, p, lt, vv))

def low(+l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 66n), h: Tt.Moved(two, l, u, w)) -> {Me.Read(w, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  raw(l, two, u, w, p, Q.first.lt(two, p, K.le.trans(1n+p, 66n, 128n, hp, {==})), R.low.of(two, p, hp), h)

def first(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 66n), h: Tt.Moved(two, 0n, u, w)) -> {Me.Read(w, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Mu()}:
  %Boa.zero.add(Gr.U(p)) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Mu()}
  low(0n, two, u, w, p, hp, h)

def link(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, h: Tt.Moved(two, 0n, u, w)) -> Is.Link.same(two, u, w, Gr.U(q)):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Mu()}
  %Boa.zero.add(Gr.U(Nat.add(z, q))) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Mu()}
  raw(0n, two, u, w, Nat.add(z, q), K.le.lt(Nat.add(z, q), Sl.Slice.size(two), Sl.link.word(two, q, hq)), R.link.loose(two, q, nl), h)

def Lows(ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Gc.Le(1n+p, 66n), Lows(rest))

def sames(ps: List<&2, Nat>, +l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, q: Lows(ps), +h: Tt.Moved(two, l, u, w)) -> Is.Sames(ps, l, two, u, w):
  match ps q:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Tuple{a, more}:
      (low(l, two, u, w, p, a, h), sames(rest, l, two, u, w, more, h))

# LEMMA
def steady(l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Tt.Moved(two, l, u, w)) -> Is.Steady(l, two, u, w):
  match l h:
    case 0n +h:
      Inr{((link(two, u, w, 20n, {==}, {==}, h), link(two, u, w, 21n, {==}, {==}, h)), (link(two, u, w, 44n, {==}, {==}, h), link(two, u, w, 45n, {==}, {==}, h)))}
    case 1n++i +h:
      sames(Is.Named(), 1n+i, two, u, w, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))), h)

# The memory of the first lane
# ----------------------------

def adr(+u: Mm.Buffers, +v: Mm.Buffers, +e: Nat, +a: {Me.Read(u, 0, Gr.U(28n)) == Me.Read(v, 0, Gr.U(28n)) : Mu()}, +b: {Me.Read(u, 0, Gr.U(29n)) == Me.Read(v, 0, Gr.U(29n)) : Mu()}, h: Cc.Adr(v, 14n, e)) -> Cc.Adr(u, 14n, e):
  (x, y) = h
  (Equal.trans(Mu(), Me.Read(u, 0, 28), Me.Read(v, 0, 28), Some{Cd.Low8(e)}, a, x), Equal.trans(Mu(), Me.Read(u, 0, 29), Me.Read(v, 0, 29), Some{0}, b, y))

def ends.out(+w: Mm.Buffers, +z: Mm.Buffers, +e: Nat, +a: {Me.Read(z, 0, Gr.U(28n)) == Me.Read(w, 0, Gr.U(28n)) : Mu()}, +b: {Me.Read(z, 0, Gr.U(29n)) == Me.Read(w, 0, Gr.U(29n)) : Mu()}, h: Hp.Ex(Nat, f => Gc.And(Cc.Adr(w, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f))))) -> Hp.Ex(Nat, f => Gc.And(Cc.Adr(z, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f)))):
  (+f, (x, y)) = h
  (f, (adr(z, w, f, a, b, x), y))

def ends(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a1: {Me.Read(v, 0, Gr.U(28n)) == Me.Read(u, 0, Gr.U(28n)) : Mu()}, +a2: {Me.Read(v, 0, Gr.U(29n)) == Me.Read(u, 0, Gr.U(29n)) : Mu()}, +b1: {Me.Read(z, 0, Gr.U(28n)) == Me.Read(w, 0, Gr.U(28n)) : Mu()}, +b2: {Me.Read(z, 0, Gr.U(29n)) == Me.Read(w, 0, Gr.U(29n)) : Mu()}, up: E.Ends.up(v, w)) -> E.Ends.up(u, z):
  +e => h => i => ends.out(w, z, e, b1, b2, up(e)(adr(v, u, e, a1, a2, h))(i))

# LEMMA
def up(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Tt.Moved(two, 0n, u, w)) -> E.Ends.up(u, w):
  ends(u, u, u, w, {==}, {==}, first(two, u, w, 28n, {==}, h), first(two, u, w, 29n, {==}, h), e => a => i => (e, (a, (i, K.le.refl(e)))))

# LEMMA
def pages(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Tt.Moved(two, 0n, u, w)) -> {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}:
  first(two, u, w, 34n, {==}, h)

# LEMMA
def counted(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Tt.Moved(two, 0n, u, w), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, c: N.Counted(u)) -> N.Counted(w):
  match c:
    case Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, d}}}}:
      (p, (n, (Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), Some{p}, first(two, u, w, 34n, {==}, h), a), (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, sz, b), d))))

# The start of the call
# ---------------------

def arrays(l: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Buffer.same(u, v, 2), e: Nc.Arrays.same(l, t, v)) -> Nc.Arrays.same(l, t, u):
  match l e:
    case 0n e:
      Sn.buffer(t, v, u, 2, k, e)
    case 1n+_ _:
      Unit{}

def sees.of(+l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, e1: Sc.Buffer.same(t, v, 1), e2: Nc.Arrays.same(l, t, v), e3: Sc.Buffer.same(t, v, 3), w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n), b: N.Scan.same(t, u, two), z: {Me.Read(u, 0, 0) == Me.Read(t, 0, 0) : Maybe<&2, U32>}, k: Sc.Shared.same(u, v)) -> Nc.Seen(l, two, t, u):
  match k:
    case (k1, (k2, k3)):
      ((Sn.buffer(t, v, u, 1, k1, e1), (arrays(l, t, v, u, k2, e2), Sn.buffer(t, v, u, 3, k3, e3))), (w, (b, z)))

def sees(+l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: R.Sim(two, v, u), h: Nc.Seen(l, two, t, v)) -> Nc.Seen(l, two, t, u):
  match h:
    case ((e1, (e2, e3)), (w, (b, z))):
      sees.of(l, two, t, v, u, e1, e2, e3, R.machine(Nat.sub(Sl.Slice.links(two), 16n), two, t, v, u, s, Sn.rest(two), w), R.scan.same(two, t, v, u, s, b), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Me.Read(t, 0, 0), R.same(two, v, u, 0n, Q.first.lt(two, 0n, {==}), R.low.of(two, 0n, {==}), s), z), R.shared(two, v, u, s))

def start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +z: R.Sim(N.Prog.two(g), v, u), h: Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, v)) ->
  Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, u):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{Tuple{sn, Tuple{c, se}}, Tuple{call, Tuple{Tuple{me, cp}, Tuple{nf, w}}}}:
      ((sn, (R.stands(x, two, v, u, z, c), sees(l, two, t, v, u, z, se))), (call, ((me, R.cap(l, two, s, v, u, z, cp)), (nf, R.task.words(own, e, k, es, xs, Nil{}, two, v, u, Se.Cells.seen(cs, m, Se.Cells.shown(cs)), s, z, w)))))

# LEMMA
def on(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +v: Mm.Buffers, +u: Mm.Buffers, +z: R.Sim(N.Prog.two(g), v, u), h: Vi.On(g, ep, said, cs, l, own, e, es, v)) -> Vi.On(g, ep, said, cs, l, own, e, es, u):
  match h:
    case (ek, ((ed, (pl, rd)), (+s, (sp, (+m, (st, (+xs, (+k, (+x, (+t, a)))))))))):
      +two = N.Prog.two(g)
      (R.link(two, v, u, 47n, ep, z, {==}, {==}, ek), ((R.link(two, v, u, 17n, S.Doing(l, own), z, {==}, {==}, ed), (R.place(own, two, v, u, z, pl), R.ready(two, v, u, own, es, said, z, rd))),
        (s, (sp, (m, (st, (xs, (k, (x, (t, start(g, l, own, e, es, xs, cs, s, m, k, x, t, v, u, z, a)))))))))))

def start.seen(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +w: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +v: Mm.Buffers, re: S.Records.at(es, cs), o: Vi.On(g, ep, said, cs, l, own, e, es, v), z: Tt.Seen(N.Prog.two(g), l, v, w)) -> Lc.Start.now(g, ep, said, cs, w, l, own, e, es):
  match z:
    case Tuple{+x, Tuple{vx, +m}}:
      (re, (x, (vx, on(g, ep, said, cs, l, own, e, es, v, x, m, o))))

# LEMMA
def now(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, mv: Tt.Moved(N.Prog.two(g), l, u, w), h: Lc.Start.now(g, ep, said, cs, u, l, own, e, es)) -> Lc.Start.now(g, ep, said, cs, w, l, own, e, es):
  match h:
    case Tuple{re, Tuple{+v, Tuple{+vo, o}}}:
      start.seen(g, ep, said, cs, w, l, own, e, es, v, re, o, Tt.any(N.Prog.two(g), l, u, w, v, vo, mv))

# The first lane works, so its status is 0
def status.at(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +t: Mm.Buffers, +v: Mm.Buffers, h: Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, v)) -> S.Control.is(v, 0, 0):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, z}}}}}, Tuple{call, _}}:
      Equal.trans(Mu(), Me.Read(v, 0, 0), Me.Read(t, 0, 0), Some{0}, z, Nc.calm(n, ms, top, l, e, k, x, t, Se.Cells.seen(cs, m, Se.Cells.shown(cs)), s, call))

# LEMMA
def status(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, h: Lc.Start.now(g, ep, said, cs, u, 0n, own, e, es)) -> S.Control.is(u, 0, 0):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vo, Tuple{_, Tuple{_, Tuple{+s, Tuple{_, Tuple{+m, Tuple{_, Tuple{+xs, Tuple{+k, Tuple{+x, Tuple{+t, a}}}}}}}}}}}}}:
      Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(u, 0, 0), Kb.in.view(v, u, 0n, N.Prog.two(g), 0n, Q.first.lt(N.Prog.two(g), 0n, {==}), vo)), status.at(g, 0n, own, e, es, xs, cs, s, m, k, x, t, v, a))
