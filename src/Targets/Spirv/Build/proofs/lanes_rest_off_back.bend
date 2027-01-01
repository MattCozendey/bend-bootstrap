# The program on its way back stays in the turn of another lane
# =============================================================
#
# For ./lanes_rest_off.bend, beside ./lanes_rest_off_stood.bend. LEMMA aside: N.Root.aside.far. LEMMA program: N.Root.stood.far in both forms.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_lines.bend as Li
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_memory.bend as Rm
import ./lanes_rest_walk.bend as Wk
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_off_low.bend as Lo
import ./lanes_rest_off_stood.bend as St

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Far() -> Data:
  Maybe<&2, N.Far>

def Only(+m: H.Mem(), +t: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, t}]}

# The way back
# ------------

# what the lane 0 has in its slice, before and after: all but the memory from b on
def Kept(+b: Nat, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(La.Ctl(v, x), Gc.And(S.Words.both(Nat.double(b), v, 1, 0n, x, 1, 0n), Gc.And(Sc.Buffer.same(v, x, 2), Sc.Buffer.same(v, x, 3))))

def loads(+m: H.Mem(), +two: Nat, +b: Nat, +o: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +le: Gc.Le(List.length(&2, Nt.Wd, m), b), t: Kept(b, v, x), h: N.Loads.same(m, o, v, two)) -> N.Loads.same(m, o, x, two):
  match t h:
    case Tuple{+e0, Tuple{+lo, Tuple{+e2, +e3}}} Tuple{a1, Tuple{a2, Tuple{a3, c}}}:
      +n = List.length(&2, Nt.Wd, m)
      (Se.words.trans(Nat.double(n), o, v, x, 1, 0n, a1, Lo.part(0n, n, 0n, b, v, x, {==}, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Gc.Le(_, Nat.add(b, 0n)); %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Gc.Le(n, _); le), lo)), (St.thru(o, v, x, 2, a2, e2), (St.thru(o, v, x, 3, a3, e3), La.right(Nat.sub(Sl.Slice.links(two), 16n), o, v, x, 0, 16n, e0, c))))

def Go(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +cs: S.Cells, +s: S.Space, +a: S.Cpu, +o: Mm.Buffers, +j: Nat, +q: Nt.Wd, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cpu.stands(a, v), Gc.And(N.Loads.same(S.Cells.mem(cs), o, v, two), Gc.And(N.Scan.same(o, v, two), Gc.And(S.Control.is(o, 0, 0), Gc.And(Hp.Ex(U32, z => Gc.And(S.Link.is(v, two, G.At.mode(), z), {Se.Cap.of(z) == 24n : Nat})), N.Silent.back(v, two)))))), Gc.And(Gc.And(N.Calls.in(o, two), N.Loads.way(j, n, ms, top, two, c, q, a, o, cs, s)),
    Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, v, two, cs, s))))

def go(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +m: H.Mem(), +s: S.Space, +a: S.Cpu, +o: Mm.Buffers, +j: Nat, +q: Nt.Wd, +b: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +le: Gc.Le(List.length(&2, Nt.Wd, m), b), t: Kept(b, v, x), h: Go(n, ms, top, two, c, Only(m, s), s, a, o, j, q, v)) -> Go(n, ms, top, two, c, Only(m, s), s, a, o, j, q, x):
  match t h:
    case Tuple{+e0, t} Tuple{Tuple{Tuple{s1, pl}, Tuple{s2, Tuple{s3, Tuple{s4, Tuple{Tuple{+z, Tuple{mv, mn}}, Tuple{sl, so}}}}}}, Tuple{s5, Tuple{rk, tw}}}:
      (((La.saved(a, v, x, e0, s1), pl), (loads(m, two, b, o, v, x, le, (e0, t), s2), (La.right(4n, o, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e0, s3), (s4, ((z, (La.link(v, x, two, G.At.mode(), z, e0, mv), mn)), (La.silent(two, v, x, e0, sl), La.link(v, x, two, G.At.echo(), 0, e0, so))))))),
        (s5, (rk, La.task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, two, m, Nil{}, Nil{}, [S.Lane{0n, s}], Nil{}, [S.Lane{0n, s}], s, v, x, e0, tw))))

def comes(+i: Far(), g: N.Prog, +c: Ss.Call, +m: H.Mem(), +s: S.Space, +b: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +le: Gc.Le(List.length(&2, Nt.Wd, m), b), +t: Kept(b, v, x), h: N.Lane.comes.far(i, g, 0n, None{}, c, Nil{}, Only(m, s), s, v)) -> N.Lane.comes.far(i, g, 0n, None{}, c, Nil{}, Only(m, s), s, x):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{b0, Tuple{+a, Tuple{+o, Tuple{+j, Tuple{+q, d}}}}}:
      (b0, (a, (o, (j, (q, St.asked(i, N.Far.to{j}, Go(n, ms, top, two, c, Only(m, s), s, a, o, j, q, v), Go(n, ms, top, two, c, Only(m, s), s, a, o, j, q, x), d, r => go(n, ms, top, two, c, m, s, a, o, j, q, b, v, x, le, t, r)))))))

def ctl(+b: Nat, +v: Mm.Buffers, +x: Mm.Buffers, h: Kept(b, v, x)) -> La.Ctl(v, x):
  match h:
    case Tuple{e, _}:
      e

def of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +sv: Sc.Shared.same(v, u), new: Vi.New(v, w, x), t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b)) -> Kept(b, v, x):
  match new t:
    case Tuple{+e0, +sx} Tuple{_, Tuple{Tuple{+ne, _}, Tuple{Tuple{+kn, +pa}, +un}}}:
      (e0, (Sn.move(Nat.double(b), u, w, v, x, 1, 0n, Hd.one(v, u, sv), Hd.one(x, w, sx), un), (Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, ne, kn, sv, sx), Hd.program(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, kn, sv, sx))))

def walk.seen(+i: Far(), +g: N.Prog, +e: U32, +c: Ss.Call, +m: H.Mem(), +s: S.Space, +b: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, +le: Gc.Le(List.length(&2, Nt.Wd, m), b), +y: S.View.of(w, 0n, N.Prog.two(g), x), +t: Kept(b, v, x), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: S.Link.is(v, N.Prog.two(g), 17, S.Doing(0n, None{})), a3: N.Own.place(None{}, v, N.Prog.two(g)), a4: N.Ready.of(v, N.Prog.two(g), None{}, Nil{}, Nil{}), a5: N.Lane.comes.far(i, g, 0n, None{}, c, Nil{}, Only(m, s), s, v)) -> N.Root.walk.far(i, g, e, c, Only(m, s), s, w):
  +two = N.Prog.two(g)
  +e0 = ctl(b, v, x, t)
  (x, (y, (La.link(v, x, two, G.At.epoch(), e, e0, a1), ((La.link(v, x, two, 17, S.Doing(0n, None{}), e0, a2), (La.place(None{}, two, v, x, e0, a3), La.ready(two, None{}, Nil{}, Nil{}, v, x, e0, a4))), comes(i, g, c, m, s, b, v, x, le, t, a5)))))

def walk.at(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +c: Ss.Call, +n: H.Mem(), +s: S.Space, +b: Nat, +v: Mm.Buffers, +le: Gc.Le(List.length(&2, Nt.Wd, n), b), +sv: Sc.Shared.same(v, u), +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), z: St.Sees(g, v, w), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: S.Link.is(v, N.Prog.two(g), 17, S.Doing(0n, None{})), a3: N.Own.place(None{}, v, N.Prog.two(g)), a4: N.Ready.of(v, N.Prog.two(g), None{}, Nil{}, Nil{}), a5: N.Lane.comes.far(i, g, 0n, None{}, c, Nil{}, Only(n, s), s, v)) -> N.Root.walk.far(i, g, e, c, Only(n, s), s, w):
  match z:
    case Tuple{+x, Tuple{+new, +y}}:
      walk.seen(i, g, e, c, n, s, b, v, x, w, le, y, of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, v, x, sv, new, t), a1, a2, a3, a4, a5)

def walk(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +c: Ss.Call, +n: H.Mem(), +s: S.Space, +b: Nat, +le: Gc.Le(List.length(&2, Nt.Wd, n), b), +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Root.walk.far(i, g, e, c, Only(n, s), s, u)) -> N.Root.walk.far(i, g, e, c, Only(n, s), s, w):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, a5}}}}:
      walk.at(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, e, c, n, s, b, v, le, St.shared(u, N.Prog.two(g), v, vw), t, St.sees(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, v, vw, t), a1, a2, a3, a4, a5)

# The cells of the program and its memory
# ---------------------------------------

def real(+y: Rt.Layout, +m: H.Mem(), +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Cells.real(y, u, Only(m, s))) -> N.Cells.real(y, w, Only(m, s)):
  match h:
    case Tuple{a, Tuple{+n, Tuple{z, c}}}:
      (a, (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, e, z), c)))

def same(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +e: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: {Me.Read(u, 1, j) == Me.Read(w, 1, j) : Mu()}) -> Sp.Same(u, w, 1, j):
  (Equal.sym(Mu(), Me.Read(u, 1, j), Me.Read(w, 1, j), h), e)

def told(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, b: Se.Spots.both([Se.Bottom()], u, w), h: Se.Cells.told(n, ms, u, Only(m, s))) -> Se.Cells.told(n, ms, w, Only(m, s)):
  match b h:
    case Tuple{Tuple{d3, Tuple{d2, Tuple{d1, Tuple{d0, _}}}}, _} Tuple{Tuple{a, Tuple{c, _}}, _}:
      ((Td.told.moved(Nt.Wds.get(m, 2n), n, ms, u, w, 2n, same(u, w, 4, e, d0), same(u, w, 5, e, d1), a), (Td.told.moved(Nt.Wds.get(m, 3n), n, ms, u, w, 3n, same(u, w, 6, e, d2), same(u, w, 7, e, d3), c), Unit{})), Unit{})

def link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +i: U32, +x: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  match t:
    case Tuple{Tuple{+st, _}, Tuple{Tuple{+ne, _}, _}}:
      Fi.kept(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, ne, i, x, hi, h)

def rests(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +s: S.Space, +o: Nat, +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Root.rests([S.Lane{0n, s}], N.Prog.layout(g), N.Prog.two(g), u, G.Mode.off(), None{}, o)) -> N.Root.rests([S.Lane{0n, s}], N.Prog.layout(g), N.Prog.two(g), w, G.Mode.off(), None{}, o):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+x, Tuple{a, r}}}:
      Inr{(x, (link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.class(), x, {==}, t, a), r))}

def hole(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +n: H.Mem(), +s: S.Space, +o: Nat, +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Hole.now(u, N.Prog.two(g), o, G.Mode.off(), Only(n, s))) -> N.Hole.now(w, N.Prog.two(g), o, G.Mode.off(), Only(n, s)):
  match h:
    case Tuple{+x, Tuple{a, c}}:
      (x, (link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.hole(), S.Bytes(x), {==}, t, a), c))

def ground(+g0: N.Prog, +g1: N.Prog, +q: Ss.Fix, +n: H.Mem(), +s: S.Space, +o: Nat, +u: Mm.Buffers, +w: Mm.Buffers, f: S.Link.is(u, N.Prog.two(g0), G.At.ground(), 0) -> S.Link.is(w, N.Prog.two(g0), G.At.ground(), 0), +e: {g1 == g0 : N.Prog}, h: N.Check.at(g0, q, Only(n, s), u, None{}, o)) -> N.Check.at(g0, q, Only(n, s), w, None{}, o):
  match g0 f e h:
    case N.Prog{_, _, _, _, _, _} f _ h:
      f(h)

def check.none(g: N.Prog, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, h: N.Check.told(None{}, g, cs, u, G.Mode.off(), o)) -> N.Check.told(None{}, g, cs, w, G.Mode.off(), o):
  match g cs h:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} h0:
      h0

def memory(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +q: Ss.Fix, +n: H.Mem(), +s: S.Space, +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Memory.now(g, q, Only(n, s), u, G.Mode.off(), None{})) -> N.Memory.now(g, q, Only(n, s), w, G.Mode.off(), None{}):
  match h:
    case Tuple{Tuple{+o, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{_, a6}}}}}}}, c}:
      ((o, (ground(g, g, q, n, s, o, u, w, z => link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.ground(), 0, {==}, t, z), {==}, a1), (a2, (hole(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, n, s, o, t, a3), (link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.last(), 0, {==}, t, a4), (rests(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, s, o, t, a5), (Unit{}, check.none(g, Only(n, s), u, w, o, a6)))))))), c)

def bottom(+ps: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: Se.Spots.both(Con{Se.Bottom(), ps}, u, w)) -> Se.Spots.both([Se.Bottom()], u, w):
  match h:
    case Tuple{a, _}:
      (a, Unit{})

def low(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b)) -> Gc.And({W.Size(w, 1) == W.Size(u, 1) : Mu()}, Se.Spots.both([Se.Bottom()], u, w)):
  match t:
    case Tuple{_, Tuple{Tuple{_, +nz}, Tuple{Tuple{+kn, +pa}, _}}}:
      (St.size(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, nz, kn, pa), bottom(shown, u, w, Hd.snd(Hp.Spots.same(Con{Se.Bottom(), shown}, m, k), Se.Spots.both(Con{Se.Bottom(), shown}, u, w), Sn.seen(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, kn, pa))))

def aside.at(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), z: Gc.And({W.Size(w, 1) == W.Size(u, 1) : Mu()}, Se.Spots.both([Se.Bottom()], u, w)), h: N.Root.aside.far(i, g, q, e, c, b, u)) -> N.Root.aside.far(i, g, q, e, c, b, w):
  match z h:
    case Tuple{+sz, bo} Tuple{+n, Tuple{+x, Tuple{Tuple{+le, cv}, Tuple{Tuple{Tuple{Tuple{a1, Tuple{a2, a0}}, a3}, Tuple{a4, a5}}, Tuple{a6, a7}}}}}:
      (n, (x, ((le, cv), ((((a1, (real(N.Prog.layout(g), n, x, u, w, sz, a2), told(N.Prog.nums(g), N.Prog.marks(g), n, x, u, w, sz, bo, a0))), a3), (link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.echo(), 0, {==}, t, a4), walk(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, e, c, n, x, b, le, t, a5))),
        (memory(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, q, n, x, t, a6), a7)))))

# LEMMA
def aside(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Root.aside.far(i, g, q, e, c, b, u)) -> N.Root.aside.far(i, g, q, e, c, b, w):
  aside.at(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, q, e, c, b, t, low(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, t), h)

# Both forms
# ----------

def turn(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(l, 0n)), +nz: No(Nat.is_eq(0n, l)), +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), +la: S.Cells.last(N.Prog.layout(g), shown, ns, ss), +ot: N.Others.past(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}), kp: Gc.And(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Sn.Parts(g, S.Cells{m, shown, ns, ss}))) -> St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b):
  match kp:
    case Tuple{+kn, +pa}:
      +se = Wk.setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, re)
      ((st, se), ((ne, nz), ((kn, pa), Lo.under(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, nz, se, kn, pa, la, ot))))

def last(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> S.Cells.last(N.Prog.layout(g), shown, ns, ss):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{f, _}, _}, _}}}:
      Rm.last(N.Prog.layout(g), m, shown, ns, ss, f)

def others.past(+y: Rt.Layout, +b: Nat, +cs: S.Cells, h: N.Others.stood(y, b, cs)) -> N.Others.past(y, b, cs):
  (a, _) = h
  a

def forms(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +b: Nat, +hr: S.Yes(U32.is_lt(r, 2)), +nz: No(Nat.is_eq(0n, l)), +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +mi: Re.Links.miss(ls), +ot: N.Others.stood(N.Prog.layout(g), b, S.Cells{k, shown2, ns2, ss2}), +t: St.Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b),
  h: Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, Gc.And(St.Halted(i, g, q, c, N.All.check(a), b, S.Cells{m, shown, ns, ss}, u), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == N.Alone(c, None{}) : S.All}, Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(Gc.And(N.Root.aside.far(i, g, q, U32.inc(e), c, b, u), Gc.And(N.Board.now(u, N.Prog.two(g), r, U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n), N.Lined(u, N.Prog.two(g), r, U32.inc(e), 0n))), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.off())))))))
  -> N.Root.stood.far(i, g, q, r, e, a, S.Cells{k, shown2, ns2, ss2}, w):
  match h:
    case Inl{Tuple{+c, Tuple{a1, Tuple{a2, a3}}}}:
      (b, (ot, Inl{(c, (a1, (St.halted(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, q, c, N.All.check(a), t, a2), link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.mode(), G.Mode.stop(), {==}, t, a3))))}))
    case Inr{Tuple{+c, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{a4, a5}}, a6}}}}}:
      (b, (ot, Inr{(c, (a1, (a2, ((aside(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, q, U32.inc(e), c, b, t, a3), (Bo.board(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, 0n, r, U32.inc(e), N.All.tasks(N.Alone(c, None{})), {==}, hr, Wo.pre(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, Rj.boards.miss(ls, mi)), a4), Li.lined(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, r, U32.inc(e), 0n, nz, {==}, Li.pre(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st), a5))), link(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, G.At.mode(), G.Mode.off(), {==}, t, a6)))))}))

# LEMMA
def program(+i: Far(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +hr: S.Yes(U32.is_lt(r, 2)), +ne: No(Nat.is_eq(l, 0n)), +nz: No(Nat.is_eq(0n, l)), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +c1: P.Cover(Re.Own.spans(N.Cells.lanes(cs2), l, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), gone)), +re: N.Cells.real(N.Prog.layout(g), u, cs), h: N.Root.stood.far(i, g, q, r, e, a, cs, u)) -> N.Root.stood.far(i, g, q, r, e, a, cs2, w):
  match cs cs2 st c1 re h:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+k, +shown2, +ns2, +ss2} +st +c1 +re Tuple{+b, Tuple{+ot, f}}:
      forms(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, q, r, e, a, b, hr, nz, st, mi, St.others(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, nz, c1, ot, st), turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, nz, st, re, last(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st), others.past(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}, ot), Hd.known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, re)), f)
