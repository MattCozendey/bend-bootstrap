# From a call some steps ago to the state behind it
# =================================================
#
# Came of lanes_boots.bend says that the first lane was at a call some steps ago: it is a fact of the link, and says nothing of the call where it is now. LEMMA along: with Next.law of lanes_solo_call.bend for each turn since then, the state Stands holds
# where the lane is. The steps are turns and answers of the host. An answer lets the memory grow, and says that all its words stay. But a word past 2^30 cannot be read, so it says nothing of a longer memory: LEMMA small, no memory on the way was
# longer than the last one, which has whole pages, fewer than 65536.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Oq
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/passes_count.bend as Pc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/proofs/up.bend as Up
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/boot.bend as Bo
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_sees.bend as Se
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_track.bend as Tk
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_solo_turns.bend as Tn
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_break.bend as Br
import ./lanes_solo_answer.bend as An

def Mu() -> Data:
  Maybe<&2, U32>

# the last word that can be read
def Last() -> U32:
  1073741823

def under(+d: U32, +h: {U32.is_lt(d, 65536) == True{} : Bool}) -> Gc.Le(U32.to_nat(d), U32.to_nat(65535)):
  +e = {{==} : {U32.to_nat(65536) == 1n+U32.to_nat(65535) : Nat}}
  (%e : Gc.Le(1n+U32.to_nat(d), _); K.lt.le(U32.to_nat(d), U32.to_nat(65536), Q.lt.nat(d, 65536, h)))

# The length of the memory
# ------------------------

def Small(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Mu()}, Gc.Le(U32.to_nat(n), U32.to_nat(Last()))))

# LEMMA
def paged(+v: Mm.Buffers, h: B.Memory(v)) -> Small(v):
  (+n, (s, (+l, +e))) = h
  +d = U32.div(n, 16384)
  +le : {U32.is_le(n, 1073725440) == True{} : Bool} = (%e : {U32.is_le(_, 1073725440) == True{} : Bool}; Bo.u32.mul.page.le(d, 65535, Bh.le.size(d, 65535, under(d, l)), {==}))
  (n, (s, K.lt.weak(U32.to_nat(n), U32.to_nat(Last()), Q.lt.nat(n, Last(), Q.le.lt.trans(n, 1073725440, Last(), le, {==})))))

# the word i is there
def word(+v: Mm.Buffers, +n: U32, +i: U32, +s: {W.Size(v, 1) == Some{n} : Mu()}, +l: {U32.is_lt(i, 1073741824) == True{} : Bool}, +h: {U32.is_lt(i, n) == True{} : Bool}) -> Sigma<&2, &2, U32, x => {Me.Read(v, 1, i) == Some{x} : Mu()}>:
  A.some.in(Mm.Buffers.at(v, 1), i, (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), l, h))))

# so it is one of the words
def before.of(+v: Mm.Buffers, +n: U32, +i: U32, +s: {W.Size(v, 1) == Some{n} : Mu()}, h: W.In(v, 1, i)) -> {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool}:
  (+m, (+e, +l)) = h
  %Br.size.one(v, m, n, e, s) : {Nat.is_lt(U32.to_nat(i), U32.to_nat(_)) == True{} : Bool}
  Q.lt.nat(i, m, K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, m), l))

def before(+v: Mm.Buffers, +n: U32, +i: U32, +x: U32, +s: {W.Size(v, 1) == Some{n} : Mu()}, r: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool}:
  before.of(v, n, i, s, A.in.some(Mm.Buffers.at(v, 1), i, x, r))

# all n words of v are in w
def reads(+n: U32, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +both: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n), +l: {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool}, +r: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Me.Read(w, 1, i) == Some{x} : Mu()}:
  +e : {Me.Read(v, 1, i) == Me.Read(w, 1, i) : Mu()} = (%Ar.as.nat(i) : {Me.Read(v, 1, _) == Me.Read(w, 1, _) : Mu()}; Bh.both.at(U32.to_nat(n), U32.to_nat(i), v, 1, 0n, w, l, both))
  Equal.trans(Mu(), Me.Read(w, 1, i), Me.Read(v, 1, i), Some{x}, Equal.sym(Mu(), Me.Read(v, 1, i), Me.Read(w, 1, i), e), r)

def last.of(+n: U32, +n2: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s2: {W.Size(w, 1) == Some{n2} : Mu()}, +both: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n), +l: {Nat.is_lt(U32.to_nat(Last()), U32.to_nat(n)) == True{} : Bool}, h: Sigma<&2, &2, U32, x => {Me.Read(v, 1, Last()) == Some{x} : Mu()}>) ->
  {Nat.is_lt(U32.to_nat(Last()), U32.to_nat(n2)) == True{} : Bool}:
  (+x, +r) = h
  before(w, n2, Last(), x, s2, reads(n, v, w, Last(), x, both, l, r))

def host.if(b: Bool, +n: U32, +n2: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: {W.Size(v, 1) == Some{n} : Mu()}, +s2: {W.Size(w, 1) == Some{n2} : Mu()}, +le: Gc.Le(U32.to_nat(n2), U32.to_nat(Last())), +both: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n), +e: {Nat.is_lt(U32.to_nat(Last()), U32.to_nat(n)) == b : Bool}) -> Gc.Le(U32.to_nat(n), U32.to_nat(Last())):
  match b:
    case False{}:
      K.lt.not(U32.to_nat(Last()), U32.to_nat(n), e)
    case True{}:
      K.ft(Gc.Le(U32.to_nat(n), U32.to_nat(Last())), Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(Last()), U32.to_nat(Last())), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(Last()), U32.to_nat(Last())), True{},
        K.lt.le.lt(U32.to_nat(Last()), U32.to_nat(n2), U32.to_nat(Last()), last.of(n, n2, v, w, s2, both, e, word(v, n, Last(), s, {==}, (%Ar.as.nat(Last()) : {U32.is_lt(_, n) == True{} : Bool}; Bh.before.size(U32.to_nat(Last()), n, e)))), le)), {==}))

# LEMMA: when the memory after an answer is small, the one before it is
def small.host(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Longer(v, w, 1), t: Small(w)) -> Small(v):
  (+n, (+s, +both)) = h
  (+n2, (+s2, +le)) = t
  (n, (s, host.if(Nat.is_lt(U32.to_nat(Last()), U32.to_nat(n)), n, n2, v, w, s, s2, le, both, {==})))

def less.at(+q: Nat, +n: U32, +n2: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s2: {W.Size(w, 1) == Some{n2} : Mu()}, +both: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n), +ln: {Nat.is_lt(U32.to_nat(Gr.U(q)), U32.to_nat(n)) == True{} : Bool}, +lt: {Nat.is_lt(q, U32.to_nat(n)) == True{} : Bool}, h: Sigma<&2, &2, U32, x => {Me.Read(v, 1, Gr.U(q)) == Some{x} : Mu()}>) -> Gc.Le(1n+q, U32.to_nat(n2)):
  (+x, +r) = h
  +f : {Nm.fits(Nu.n32(), q) == True{} : Bool} = Nm.fits.le(Nu.n32(), q, U32.to_nat(n), K.lt.weak(q, U32.to_nat(n), lt), Na.to.fits(n))
  K.lt.le(q, U32.to_nat(n2), (%Pc.to.u(q, f) : {Nat.is_lt(_, U32.to_nat(n2)) == True{} : Bool}; before(w, n2, Gr.U(q), x, s2, reads(n, v, w, Gr.U(q), x, both, ln, r))))

def less(p: Nat, +n: U32, +n2: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: {W.Size(v, 1) == Some{n} : Mu()}, +s2: {W.Size(w, 1) == Some{n2} : Mu()}, +le: Gc.Le(U32.to_nat(n), U32.to_nat(Last())), +both: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n), +e: {U32.to_nat(n) == p : Nat}) -> Gc.Le(p, U32.to_nat(n2)):
  match p:
    case 0n:
      K.le.of_zero(U32.to_nat(n2))
    case 1n++q:
      +i = Gr.U(q)
      +lt : {Nat.is_lt(q, U32.to_nat(n)) == True{} : Bool} = (%Equal.sym(Nat, U32.to_nat(n), 1n+q, e) : {Nat.is_lt(q, _) == True{} : Bool}; K.lt.next(q))
      +li : {U32.is_lt(i, n) == True{} : Bool} = Bh.before.size(q, n, lt)
      +ln : {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == True{} : Bool} = Q.lt.nat(i, n, li)
      less.at(q, n, n2, v, w, s2, both, ln, lt, word(v, n, i, s, Q.lt.le.trans(i, n, 1073741824, li, Oq.lt.le(n, 1073741824, Q.le.lt.trans(n, Last(), 1073741824, Bh.le.size(n, Last(), le), {==}))), li))

# LEMMA
def longer(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Longer(v, w, 1), t: Small(w)) -> Br.Longer(v, w):
  (+n, (+s, +both)) = h
  (+n2, (+s2, +le)) = t
  (n, (n2, ((s, s2), An.shr.mono(n, n2, less(U32.to_nat(n), n, n2, v, w, s, s2, host.if(Nat.is_lt(U32.to_nat(Last()), U32.to_nat(n)), n, n2, v, w, s, s2, le, both, {==}), both, {==})))))

# a word of the memory stays
def stays(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, h: N.Longer(v, w, 1), +r: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Me.Read(w, 1, i) == Some{x} : Mu()}:
  (+n, (+s, +both)) = h
  reads(n, v, w, i, x, both, before(v, n, i, x, s, r), r)

# An answer
# ---------

def told.word(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +l: N.Longer(v, w, 1), h: Se.Word.told(q, n, ms, v, a)) -> Se.Word.told(q, n, ms, w, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+x} Tuple{+l0, Tuple{+k, Tuple{i, Tuple{b, c}}}}:
      (l0, (k, (i, (stays(v, w, Ls.At(a), l0, l, b), stays(v, w, U32.add(Ls.At(a), 1), k, l, c)))))

def told(+n: Lr.Nums, +ms: Lw.Marks(), +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +l: N.Longer(v, w, 1), h: Se.Cells.told(n, ms, v, B.One(m, x))) -> Se.Cells.told(n, ms, w, B.One(m, x)):
  ((a, (b, _)), _) = h
  ((told.word(Nt.Wds.get(m, 2n), n, ms, v, w, 2n, l, a), (told.word(Nt.Wds.get(m, 3n), n, ms, v, w, 3n, l, b), Unit{})), Unit{})

def places(g: N.Prog, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +l: N.Longer(v, w, 1), +t: Small(w), h: Ca.Places(g, m, x, v)) -> Ca.Places(g, m, x, w):
  match g h:
    case N.Prog{_, +n, +y, _, _, +ms} Tuple{r, e}:
      (Br.real(y, B.One(m, x), v, w, longer(v, w, l, t), r), told(n, ms, m, x, v, w, l, e))

def walk.of(+g: N.Prog, +c: Sx.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +p: N.Break.puts(v, w, N.Prog.two(g)), +x0: S.Cpu, +u0: Mm.Buffers, +k: Nt.Wd, +j: Nat,
  r: Gc.And(N.Scan.none(u0, N.Prog.two(g)), N.Prog.calls(g, 0n, c, k, x0, u0, B.One(m, x), x)), n: N.Since(j, 0n, g, x0, u0, z, v, False{}, hs), +nx: Bool, +q: N.Break.next(False{}, v, w, nx), +sv: N.Served(0n, v, w)) -> Ca.Walk(g, c, m, x, hs, z, w):
  (x0, (u0, (k, (1n+j, (nx, (r, Br.walk(j, False{}, False{}, 0n, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u0, z, v, hs, w, nx, p, q, sv, n)))))))

def host.real(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +t: Small(w), pl: S.Placed(z), +c: Sx.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(),
  h: Gc.And(Ca.Calls(g, s, c), Gc.And(Ca.Space(g, fx, m, x), Gc.And(Ca.Places(g, m, x, e), Ca.Walk.read(g, c, m, x, hs, z, e)))), +nx: Bool, +q: N.Break.next(False{}, e, w, nx), +sv: N.Served(0n, e, w), +p: N.Break.puts(e, w, N.Prog.two(g))) -> Ca.Stands.walk(g, fx, s, z, w):
  (a, (b, (o, (+x0, (+u0, (+k, (+j, (r, n)))))))) = h
  ((_, (_, (_, (_, (_, (_, (_, (_, (+l, _))))))))), _) = p
  (pl, (c, (m, (x, (hs, (w, ((a, (b, (places(g, m, x, e, w, l, t, o), walk.of(g, c, m, x, hs, z, e, w, p, x0, u0, k, j, r, n, nx, q, sv)))), Inl{{==}})))))))

def host.walk(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +p: N.Break.puts(v, w, N.Prog.two(g)), q: Gc.Alt(Gc.And(Hp.Ex(Bool, b => N.Break.next(False{}, v, w, b)), N.Served(0n, v, w)), Qu.Rides(N.Prog.two(g), v, w)), +t: Small(w), h: Ca.Fresh.walk(g, fx, s, z, v)) -> Ca.Stands.walk(g, fx, s, z, w):
  match q h:
    case Inl{Tuple{Tuple{+nx, +n}, +sv}} Tuple{pl, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{a, +rd}}}}}}}:
      host.real(g, fx, s, z, e, v, w, fw, t, pl, c, m, x, hs, a, nx, Ri.next(N.Prog.two(g), e, v, w, False{}, nx, rd, n), Ri.served(N.Prog.two(g), e, v, w, rd, sv), Ri.breaks(N.Prog.two(g), e, v, w, fw, rd, p))
    case Inr{rw} Tuple{pl, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{Tuple{a, Tuple{b, Tuple{o, Tuple{+x0, Tuple{+u0, Tuple{+k, Tuple{+j, n}}}}}}}, rd}}}}}}}:
      (pl, (c, (m, (x, (hs, (e, ((a, (b, (o, (x0, (u0, (k, (j, (False{}, n)))))))), Ri.then(N.Prog.two(g), e, v, w, fw, rd, rw))))))))

# LEMMA
def host(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +p: N.Break.puts(v, w, N.Prog.two(g)), q: Gc.Alt(Gc.And(Hp.Ex(Bool, b => N.Break.next(False{}, v, w, b)), N.Served(0n, v, w)), Qu.Rides(N.Prog.two(g), v, w)), +t: Small(w), h: Ca.Fresh(g, fx, s, z, v)) -> Ca.Stands(g, fx, s, z, w):
  (co, x) = h
  (Ca.there(g, fx, v, w, Ca.host.code(N.Prog.two(g), v, w, p), co), host.walk(g, fx, s, z, v, w, fw, p, q, t, x))

# A turn
# ------

# the memory is as long as before a turn
def small.turn(+vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +e: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, h: Small(w)) -> Small(v):
  (+n, (+s, le)) = h
  (n, (Equal.trans(Mu(), W.Size(v, 1), W.Size(w, 1), Some{n}, Equal.sym(Mu(), W.Size(w, 1), W.Size(v, 1), Ca.size(v, w, Tt.sizes(Ma.Turn(), 0, 0, 0, vs, v, Mz.Sizes(v), Me.St{ws, w}, e, {==}))), s), le))

def from(+z: S.Cpu, +two: Nat, h: B.Runs(Fs.Vs(z, two, 0), two, z, 0)) -> Tk.From(two, Fs.Vs(z, two, 0), z):
  (f, (c, (t, _))) = h
  (Ca.full(Fs.Vs(z, two, 0), f), (c, t))

def ran.cpu(+ws: B.Vars(), +two: Nat, +y: S.Cpu, +i: U32, +q: U32, h: B.Ran(ws, two, y, i, q)) -> S.Vars.cpu(ws, y):
  (_, (c, _)) = h
  c

# a turn from one place gives one state
def same.of(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +y: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +y2: S.Cpu, +w2: Mm.Buffers, +ks: N.Halfs(), o: Tk.One(y, w, hs, y2, w2, ks), h: Ca.Behind(g, fx, s, y, w)) -> Ca.Behind(g, fx, s, y2, w2):
  (+e, (+q, _)) = o
  %e : Ca.Behind(g, fx, s, _, w2)
  %q : Ca.Behind(g, fx, s, y, _)
  h

# whether the turn is at the note of a fork: that is one for all variables of a machine
def unmarked(+vs: B.Vars(), +us: B.Vars(), z: S.Cpu, +v: Mm.Buffers, a: S.Vars.cpu(vs, z), b: S.Vars.cpu(us, z), h: N.Unmarked(vs, v)) -> N.Unmarked(us, v):
  match z a b h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+a1, _} Tuple{b1, _} Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+r, m}}}}:
      (pc, (k, (b1, ((%Tk.at.one(p, pc, Me.At(U32, vs, Ma.Pc(), 0), c, a1) : {Me.Read(v, 3, _) == Some{k} : Mu()}; r), m))))

def unmarked.on(+vs: B.Vars(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, f: Tk.From(two, vs, z), g: Tk.From(two, Fs.Vs(z, two, 0), z), h: N.Unmarked(vs, v)) -> N.Unmarked(Fs.Vs(z, two, 0), v):
  (_, (a, _)) = f
  (_, (b, _)) = g
  unmarked(vs, Fs.Vs(z, two, 0), z, v, a, b, h)

def may.on(+vs: B.Vars(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, f: Tk.From(two, vs, z), g: Tk.From(two, Fs.Vs(z, two, 0), z), h: N.Turn.may(two, vs, v)) -> N.Turn.may(two, Fs.Vs(z, two, 0), v):
  match h:
    case Inl{h}:
      Inl{unmarked.on(vs, two, z, v, f, g, h)}
    case Inr{h}:
      Inr{h}

def turn.of(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +y2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +st: S.Control.is(v, 0, 0), +um: N.Turn.may(N.Prog.two(g), Fs.Vs(z, N.Prog.two(g), 0), v), a: Tk.Step(Tk.Act.turn{}, N.Prog.two(g), z, v, y2, w2, gs), h: Ca.Stepped(g, fx, s, 0, Fs.Vs(z, N.Prog.two(g), 0), v)) -> Ca.Behind(g, fx, s, y2, w2):
  (+ws, (+y, (+w, (+q, ((+e, (+ran, _)), n))))) = h
  +vs = Fs.Vs(z, N.Prog.two(g), 0)
  same.of(g, fx, s, y, w, N.Turn.half(ws, w), y2, w2, gs, Tk.turn.one(N.Prog.two(g), z, v, y, w, N.Turn.half(ws, w), y2, w2, gs, (vs, (ws, (from(z, N.Prog.two(g), Fs.runs(z, N.Prog.two(g), 0)), (((st, um), e), (ran.cpu(ws, N.Prog.two(g), y, 0, q, ran), {==}))))), a), n)

# LEMMA
def turn(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +y2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +fw: A.Fits(N.Prog.two(g)), n: Ca.Next.law(), never: V.Never(N.Prog.blocks(g), s), +a: Tk.Step(Tk.Act.turn{}, N.Prog.two(g), z, v, y2, w2, gs), h: Ca.Stands(g, fx, s, z, v)) -> Ca.Behind(g, fx, s, y2, w2):
  (+us, (_, (+f, (((+st, +um), _), _)))) = a
  turn.of(g, fx, s, z, v, y2, w2, gs, st, may.on(us, N.Prog.two(g), z, v, f, from(z, N.Prog.two(g), Fs.runs(z, N.Prog.two(g), 0)), um), a, Ca.step(n, g, fx, s, z, v, Fs.Vs(z, N.Prog.two(g), 0), 0, fw, never, h, st, Fs.runs(z, N.Prog.two(g), 0)))

# All steps
# ---------

def small.step(a: Tk.Act, +ho: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +f: {B.Act.fine(a, True{}, ho) == True{} : Bool}, h: Tk.Step(a, two, z, v, y, w, gs), t: Small(w)) -> Small(v):
  match a h:
    case Tk.Act.turn{} Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{Tuple{_, +e}, _}}}}:
      small.turn(vs, v, ws, w, e, t)
    case Tk.Act.bulk{_, _} _:
      K.ff(Small(v), f)
    case Tk.Act.host{_} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}}}}, _}}:
      small.host(v, w, l, t)

# LEMMA: no memory on the way was longer than the last one
def small(r: Tk.Acts(), +ho: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: {B.Acts.fine(r, True{}, ho) == True{} : Bool}, h: Qu.Track(r, two, z, v, y, w, hs), t: Small(w)) -> Small(v):
  match r h:
    case Nil{} Tuple{_, Tuple{+e, _}}:
      %e : Small(_)
      t
    case Con{+a, +rest} Tuple{+z1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{Tuple{st, _}, Tuple{_, k}}}}}}:
      +f1 = K.and.l(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      +f2 = K.and.r(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      small.step(a, ho, two, z, v, z1, v1, gs, f1, st, small(rest, B.Act.hosts(a), two, z1, v1, y, w, ks, f2, k, t))

def code.step(a: Tk.Act, +ho: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +f: {B.Act.fine(a, True{}, ho) == True{} : Bool}, h: Tk.Step(a, two, z, v, y, w, gs)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}:
  match a h:
    case Tk.Act.turn{} Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{Tuple{_, +e}, _}}}}:
      Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Ca.kept(vs, v, ws, w, e))
    case Tk.Act.bulk{_, _} _:
      K.ff({Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}, f)
    case Tk.Act.host{_} Tuple{_, p}:
      Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Ca.host.code(two, v, w, p))

# LEMMA: the program was there from the start of the way
def code(r: Tk.Acts(), +ho: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: {B.Acts.fine(r, True{}, ho) == True{} : Bool}, h: Qu.Track(r, two, z, v, y, w, hs)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}:
  match r h:
    case Nil{} Tuple{_, Tuple{+e, _}}:
      %e : {Mm.Buffers.at(_, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{+a, +rest} Tuple{+z1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{Tuple{st, _}, Tuple{_, k}}}}}}:
      +f1 = K.and.l(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      +f2 = K.and.r(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(v1, 3), Mm.Buffers.at(w, 3), code.step(a, ho, two, z, v, z1, v1, gs, f1, st), code(rest, B.Act.hosts(a), two, z1, v1, y, w, ks, f2, k))

def Len(r: Tk.Acts()) -> Nat:
  match r:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Len(rest)

# ho: the last step was an answer
def At(ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match ho:
    case False{}:
      Ca.Fresh(g, fx, s, z, v)
    case True{}:
      Ca.Stands(g, fx, s, z, v)

def at(ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: At(ho, g, fx, s, z, v)) -> Ca.Stands(g, fx, s, z, v):
  match ho h:
    case False{} h:
      Ca.fresh(g, fx, s, z, v, h)
    case True{} h:
      h

# behind one step: the turn goes on, or it is over
def Goes(+ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(At(ho, g, fx, s, z, v), Ca.Over(g, fx, s, z, v))

# THE TURN WAS OVER some steps ago (Over), at z1 and v1, and the steps r lead from there to here. Of a turn of the program that is over Next.law says nothing
def Passed(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tk.Acts(), r => Hp.Ex(Bool, ho => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, v1 => Hp.Ex(N.Halfs(), hs => Gc.And(Ca.Over(g, fx, s, z1, v1), Gc.And({B.Acts.fine(r, True{}, ho) == True{} : Bool}, Qu.Track(r, N.Prog.two(g), z1, v1, z, v, hs))))))))

def act(a: Tk.Act, ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +fw: A.Fits(N.Prog.two(g)), n: Ca.Next.law(), never: V.Never(N.Prog.blocks(g), s), +f: {B.Act.fine(a, True{}, ho) == True{} : Bool}, +t: Small(w), +h: Tk.Step(a, N.Prog.two(g), z, v, y, w, gs), nx: Qu.Next(a, N.Prog.two(g), v, w), k: At(ho, g, fx, s, z, v)) ->
  Goes(B.Act.hosts(a), g, fx, s, y, w):
  match a ho f h nx k:
    case Tk.Act.turn{} +o _ +h _ k:
      turn(g, fx, s, z, v, y, w, gs, fw, n, never, h, at(o, g, fx, s, z, v, k))
    case Tk.Act.bulk{_, _} _ f _ _ _:
      K.ff(Goes(False{}, g, fx, s, y, w), f)
    case Tk.Act.host{_} True{} f _ _ _:
      K.ff(Goes(True{}, g, fx, s, y, w), f)
    case Tk.Act.host{_} False{} _ Tuple{Tuple{+e, _}, +p} nx k:
      Inl{(%Equal.sym(S.Cpu, y, z, e) : Ca.Stands(g, fx, s, _, w); host(g, fx, s, z, v, w, fw, p, nx, t, k))}

def passed(+r: Tk.Acts(), +ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z1: S.Cpu, +v1: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), +f: {B.Acts.fine(r, True{}, ho) == True{} : Bool}, h: Qu.Track(r, N.Prog.two(g), z1, v1, z, v, hs), o: Ca.Over(g, fx, s, z1, v1)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Passed(g, fx, s, z, v)):
  Inr{(r, (ho, (z1, (v1, (hs, (o, (f, h)))))))}

# LEMMA
def along(r: Tk.Acts(), +ho: Bool, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +fw: A.Fits(N.Prog.two(g)), uses: Ca.Uses(Len(r), g, s), +f: {B.Acts.fine(r, True{}, ho) == True{} : Bool}, +t: Small(w), h: Qu.Track(r, N.Prog.two(g), z, v, y, w, hs), k: Goes(ho, g, fx, s, z, v)) -> Gc.Alt(Ca.Stands(g, fx, s, y, w), Passed(g, fx, s, y, w)):
  match r uses h k:
    case Nil{} _ Tuple{+e, Tuple{+q, _}} Inl{k}:
      %Equal.sym(S.Cpu, y, z, e) : Gc.Alt(Ca.Stands(g, fx, s, _, w), Passed(g, fx, s, _, w))
      %Equal.sym(Mm.Buffers, w, v, q) : Gc.Alt(Ca.Stands(g, fx, s, z, _), Passed(g, fx, s, z, _))
      Inl{at(ho, g, fx, s, z, v, k)}
    case Nil{} _ h Inr{o}:
      passed(Nil{}, ho, g, fx, s, z, v, y, w, hs, f, h, o)
    case Con{+a, +rest} Tuple{Tuple{n, never}, more} Tuple{+z1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+st, nx}, Tuple{_, +tr}}}}}} Inl{k}:
      +f1 = K.and.l(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      +f2 = K.and.r(B.Act.fine(a, True{}, ho), B.Acts.fine(rest, True{}, B.Act.hosts(a)), f)
      along(rest, B.Act.hosts(a), g, fx, s, z1, v1, y, w, ks, fw, more, f2, t, tr, act(a, ho, g, fx, s, z, v, z1, v1, gs, fw, n, never, f1, small(rest, B.Act.hosts(a), N.Prog.two(g), z1, v1, y, w, ks, f2, tr, t), st, nx, k))
    case Con{+a, +rest} _ h Inr{o}:
      passed(Con{a, rest}, ho, g, fx, s, z, v, y, w, hs, f, h, o)

def joined(+p: Nat, +b: Nat, +g: N.Prog, +s: Fl.Step, u: Ca.Next.law() & V.Never(N.Prog.blocks(g), s), h: Ca.Uses(p, g, s) & Ca.Uses(b, g, s)) -> Ca.Uses(1n+p, g, s) & Ca.Uses(b, g, s):
  (x, y) = h
  ((u, x), y)

def split(a: Nat, +b: Nat, +g: N.Prog, +s: Fl.Step, h: Ca.Uses(Nat.add(a, b), g, s)) -> Ca.Uses(a, g, s) & Ca.Uses(b, g, s):
  match a h:
    case 0n h:
      (Unit{}, h)
    case 1n++p Tuple{u, more}:
      joined(p, b, g, s, u, split(p, b, g, s, more))

def came.of(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +n: Nat, +z0: S.Cpu, +v0: Mm.Buffers, +r: Tk.Acts(), +hs: N.Halfs(), +fw: A.Fits(N.Prog.two(g)), u: Ca.Uses(Len(r), g, s) & Ca.Uses(n, g, s), co: B.Code.there(g, fx, v), +m: B.Memory(v), pl: S.Placed(z0), +f: {B.Acts.fine(r, True{}, False{}) == True{} : Bool}, +t: Qu.Track(r, N.Prog.two(g), z0, v0, z, v, hs), a: B.Arrives(g, fx, s, z0, v0)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Passed(g, fx, s, z, v)) & Ca.Uses(n, g, s):
  (us, more) = u
  (along(r, False{}, g, fx, s, z0, v0, z, v, hs, fw, us, f, paged(v, m), t, Ca.enter(g, fx, s, z0, v0, Ca.there(g, fx, v, v0, code(r, False{}, N.Prog.two(g), z0, v0, z, v, hs, f, t), co), pl, a)), more)

# LEMMA. The lane is behind a call, with the state of it, or its turn was over on the way (Passed). uses: of the law of a turn, one for each step since then, and n that are left
def came(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +n: Nat, +fw: A.Fits(N.Prog.two(g)), uses: @+k: Nat -> Ca.Uses(k, g, s), co: B.Code.there(g, fx, v), +m: B.Memory(v), h: B.Came(True{}, g, fx, s, z, v)) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Passed(g, fx, s, z, v)) & Ca.Uses(n, g, s):
  (_, (+z0, (+v0, ((pl, (+r, (+hs, (+f, +t)))), a)))) = h
  came.of(g, fx, s, z, v, n, z0, v0, r, hs, fw, split(Len(r), n, g, s, uses(Nat.add(Len(r), n))), co, m, pl, f, t, a)
