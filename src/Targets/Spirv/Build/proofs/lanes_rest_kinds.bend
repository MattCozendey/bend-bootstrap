# The cases of a task that is not in the hand of the lane
# =======================================================
#
# For ./lanes_rest_tasks.bend, with the words of ./lanes_rest_task.bend. One lemma for each case of N.Task.now: the lane goes on (goes, comes), it leaves (leaves), nobody has the task (left), the program is parked (parks), and a
# lane will begin it (due).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_far_plain.bend as Fp
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf

import ./lanes_rest_task.bend as Ta

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

# The way back: a turn that writes no memory
# ------------------------------------------

def wrote.of(vs: List<&2, S.Put>, +m: H.Mem(), +k: H.Mem(), e: {k == S.Puts.on(vs, m) : H.Mem()}, h: S.Puts.in(vs, Nil{})) -> {k == m : H.Mem()}:
  match vs h:
    case Nil{} _:
      e
    case Con{S.Put{_, _}, _} Tuple{no, _}:
      match no:

def wrote.none(+m: H.Mem(), +k: H.Mem(), h: S.Wrote(m, k, Nil{})) -> {k == m : H.Mem()}:
  match h:
    case Tuple{+vs, Tuple{e, i}}:
      wrote.of(vs, m, k, e, i)

def shown.of(js: Re.Spots(), +a: Re.Spots(), +b: Re.Spots(), e: {b == List.append(&2, Gc.Spot, js, a) : Re.Spots()}, h: Re.Shown.new(js, Nil{})) -> {b == a : Re.Spots()}:
  match js h:
    case Nil{} _:
      e
    case Con{Gc.Spot{_, _}, _} Tuple{Tuple{_, no}, _}:
      match no:

def shown.none(+a: Re.Spots(), +b: Re.Spots(), h: Hp.Ex(Re.Spots(), js => Gc.And({b == List.append(&2, Gc.Spot, js, a) : Re.Spots()}, Re.Shown.new(js, Nil{})))) -> {b == a : Re.Spots()}:
  match h:
    case Tuple{+js, Tuple{e, i}}:
      shown.of(js, a, b, e, i)

def one.arrays(l: Nat) -> Vi.Free(Sa.Arrays(l), 1):
  match l:
    case 0n:
      ({==}, Unit{})
    case 1n+_:
      Unit{}

# the zones that are left when nothing is taken, written, or its own
def quiet.free(+g: N.Prog, +l: Nat, +ls: List<&2, U32>) -> Vi.Free(List.append(&2, Zo.Zone, Sa.Control(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Link.zones(ls, Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g)), List.append(&2, Zo.Zone, Sa.Arrays(l), Nil{}))), 1):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +z = {List.append(&2, Zo.Zone, Sa.Arrays(l), Nil{}) : Zo.Zones()}
  Vi.free.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z), 1, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), Vi.free.app(Re.Link.zones(ls, a, two), z, 1, Vi.free.links(ls, a, two, 1, {==}), Vi.free.app(Sa.Arrays(l), Nil{}, 1, one.arrays(l), Unit{})))

# all that is as it was
def Still(+m: H.Mem(), +shown: H.Spots(), +k: H.Mem(), +shown2: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({k == m : H.Mem()}, Gc.And({shown2 == shown : H.Spots()}, Sc.Buffer.same(w, u, 1)))

def still.of(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +rs: Re.Recs(), +gone: Re.Spots(), +os: Re.Spots(), +qs: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +k: H.Mem(), +shown2: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +e1: {rs == Nil{} : Re.Recs()}, +e2: {gone == Nil{} : Re.Spots()}, +e3: {os == Nil{} : Re.Spots()}, +e4: {qs == Nil{} : Re.Spots()},
  a: S.Wrote(m, k, List.append(&2, Gc.Spot, os, List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)))), b: Hp.Ex(Re.Spots(), js => Gc.And({shown2 == List.append(&2, Gc.Spot, js, shown) : Re.Spots()}, Re.Shown.new(js, List.append(&2, Gc.Spot, Re.Places.rest(os), gone)))),
  c: Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Link.zones(ls, Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g)), List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(qs)))))), u, w)) -> Still(m, shown, k, shown2, u, w):
  +two = N.Prog.two(g)
  +s = Nat.mul(l, Sl.Slice.size(two))
  (wrote.none(m, k, (%e1 : S.Wrote(m, k, List.append(&2, Gc.Spot, Nil{}, List.append(&2, Gc.Spot, Nil{}, Re.Rec.spots(_)))); %e2 : S.Wrote(m, k, List.append(&2, Gc.Spot, Nil{}, List.append(&2, Gc.Spot, _, Re.Rec.spots(rs)))); %e3 : S.Wrote(m, k, List.append(&2, Gc.Spot, _, List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)))); a)),
    (shown.none(shown, shown2, (%e2 : Hp.Ex(Re.Spots(), js => Gc.And({shown2 == List.append(&2, Gc.Spot, js, shown) : Re.Spots()}, Re.Shown.new(js, List.append(&2, Gc.Spot, Nil{}, _)))); %e3 : Hp.Ex(Re.Spots(), js => Gc.And({shown2 == List.append(&2, Gc.Spot, js, shown) : Re.Spots()}, Re.Shown.new(js, List.append(&2, Gc.Spot, Re.Places.rest(_), gone)))); b)),
      Vi.whole(List.append(&2, Zo.Zone, Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), List.append(&2, Zo.Zone, Sa.Arrays(l), Nil{}))), u, w, 1, quiet.free(g, l, ls),
        (%e1 : Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), List.append(&2, Zo.Zone, Re.Rec.zones(_), List.append(&2, Zo.Zone, Sa.Arrays(l), Nil{})))), u, w);
          %e4 : Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), Sa.Spots(_))))), u, w);
            %e2 : Sa.Keeps(List.append(&2, Zo.Zone, Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(_), Sa.Spots(qs)))))), u, w); c), {==})))

def still(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), q: Gc.And({rs == Nil{} : Re.Recs()}, Gc.And({gone == Nil{} : Re.Spots()}, {Re.Own.spans(ss, l, N.Prog.layout(g)) == Nil{} : Re.Spots()}))) -> Still(m, shown, k, shown2, u, w):
  match h q:
    case Tuple{Tuple{Tuple{kp, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, wr}}}}}}, _}, Tuple{_, Tuple{_, js}}} Tuple{+e1, Tuple{+e2, +e3}}:
      still.of(g, l, ls, rs, gone, Re.Own.spans(ss, l, N.Prog.layout(g)), Re.Own.all(ss, l, N.Prog.layout(g)), m, shown, k, shown2, u, w, e1, e2, e3, Wh.nil(l, Re.Lanes.only(ss, l), N.Prog.layout(g), e3), wr, js, kp)

def back.same(+m: H.Mem(), +two: Nat, +b: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e0: La.Ctl(v, x), h: N.Loads.same(m, b, v, two), +e1: Sc.Buffer.same(x, v, 1), +e2: Sc.Buffer.same(x, v, 2), +e3: Sc.Buffer.same(x, v, 3)) -> N.Loads.same(m, b, x, two):
  match h:
    case Tuple{a1, Tuple{a2, Tuple{a3, c}}}:
      (La.right(Nat.double(List.length(&2, Nt.Wd, m)), b, v, x, 1, 0n, e1, a1), (Hd.through(v, v, b, x, 2, a2, {==}, e2), (Hd.through(v, v, b, x, 3, a3, {==}, e3), La.right(Nat.sub(Sl.Slice.links(two), 16n), b, v, x, 0, 16n, e0, c))))

# of the cells it takes the memory and what is shown
def way.cells(j: Nat, +n: Lr.Nums, +mk: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +q: Nt.Wd, a: S.Cpu, +b: Mm.Buffers, +t: S.Space, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +em: {k == m : H.Mem()}, +ed: {shown2 == shown : H.Spots()}, h: N.Loads.way(j, n, mk, top, two, c, q, a, b, S.Cells{m, shown, ns, ss}, t)) -> N.Loads.way(j, n, mk, top, two, c, q, a, b, S.Cells{k, shown2, ns2, ss2}, t):
  match j a h:
    case 0n S.Cpu{+r1, +r2, +r3, +r4, +r5} ca:
      %Equal.sym(H.Mem(), k, m, em) : N.Call.at(n, mk, top, 0n, c, q, S.Cpu{r1, r2, r3, r4, r5}, b, S.Cells{_, shown2, ns2, ss2}, t)
      %Equal.sym(H.Spots(), shown2, shown, ed) : N.Call.at(n, mk, top, 0n, c, q, S.Cpu{r1, r2, r3, r4, r5}, b, S.Cells{m, _, ns2, ss2}, t)
      ca
    case 1n+(+i) +a x:
      %Equal.sym(H.Mem(), k, m, em) : N.Loads.at(1n+i, n, mk, top, two, c, q, a, b, S.Cells{_, shown2, ns2, ss2}, t)
      %Equal.sym(H.Spots(), shown2, shown, ed) : N.Loads.at(1n+i, n, mk, top, two, c, q, a, b, S.Cells{m, _, ns2, ss2}, t)
      x

def comes.of(nr: Maybe<&2, N.Far>, g: N.Prog, i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +x: Mm.Buffers, +em: {k == m : H.Mem()}, +ed: {shown2 == shown : H.Spots()}, +e0: La.Ctl(v, x),
  +e1: Sc.Buffer.same(x, v, 1), +e2: Sc.Buffer.same(x, v, 2), +e3: Sc.Buffer.same(x, v, 3), h: N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)) -> N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x):
  match nr g i h:
    case None{} N.Prog{_, +n, _, +top, +two, +mk} +i Tuple{b0, Tuple{+a, Tuple{+b, Tuple{+j, Tuple{+q, Tuple{Tuple{s1, Tuple{s2, Tuple{s3, Tuple{s4, Tuple{Tuple{+md, Tuple{mv, mn}}, Tuple{sl, so}}}}}}, Tuple{Tuple{s5, wy}, Tuple{rk, tw}}}}}}}}:
      (b0, (a, (b, (j, (q, ((La.stands(a, v, x, e0, s1), ((%Equal.sym(H.Mem(), k, m, em) : N.Loads.same(_, b, x, two); back.same(m, two, b, v, x, e0, s2, e1, e2, e3)), (La.right(4n, b, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e0, s3), (s4, ((md, (La.link(v, x, two, G.At.mode(), md, e0, mv), mn)), (La.silent(two, v, x, e0, sl), La.link(v, x, two, G.At.echo(), 0, e0, so))))))), ((s5, way.cells(j, n, mk, top, two, c, q, a, b, t, m, shown, ns, ss, k, shown2, ns2, ss2, em, ed, wy)),
        ((%Equal.sym(H.Mem(), k, m, em) : N.Room.keeps(_, t, 24n); rk),
          (%Equal.sym(H.Mem(), k, m, em) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{_, shown2, ns2, ss2}, t); %Equal.sym(H.Spots(), shown2, shown, ed) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{m, _, ns2, ss2}, t);
            La.task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, two, m, shown, ns, ss, ns2, ss2, t, v, x, e0, tw))))))))))
    case Some{_} N.Prog{_, +n, _, +top, +two, +mk} 0n Tuple{b0, Tuple{+a, Tuple{+b, Tuple{+j, Tuple{+q, Tuple{e9, Tuple{Tuple{s1, Tuple{s2, Tuple{s3, Tuple{s4, Tuple{Tuple{+md, Tuple{mv, mn}}, Tuple{sl, so}}}}}}, Tuple{Tuple{s5, wy}, Tuple{rk, tw}}}}}}}}}:
      (b0, (a, (b, (j, (q, (e9, ((La.stands(a, v, x, e0, s1), ((%Equal.sym(H.Mem(), k, m, em) : N.Loads.same(_, b, x, two); back.same(m, two, b, v, x, e0, s2, e1, e2, e3)), (La.right(4n, b, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e0, s3), (s4, ((md, (La.link(v, x, two, G.At.mode(), md, e0, mv), mn)), (La.silent(two, v, x, e0, sl), La.link(v, x, two, G.At.echo(), 0, e0, so))))))), ((s5, way.cells(j, n, mk, top, two, c, q, a, b, t, m, shown, ns, ss, k, shown2, ns2, ss2, em, ed, wy)),
        ((%Equal.sym(H.Mem(), k, m, em) : N.Room.keeps(_, t, 24n); rk),
          (%Equal.sym(H.Mem(), k, m, em) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{_, shown2, ns2, ss2}, t); %Equal.sym(H.Spots(), shown2, shown, ed) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{m, _, ns2, ss2}, t);
            La.task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, two, m, shown, ns, ss, ns2, ss2, t, v, x, e0, tw)))))))))))
    case Some{_} N.Prog{_, +n, _, +top, +two, +mk} 1n+(+i) Tuple{b0, Tuple{+a, Tuple{+b, Tuple{+j, Tuple{+q, Tuple{Tuple{s1, Tuple{s2, Tuple{s3, Tuple{s4, Tuple{Tuple{+md, Tuple{mv, mn}}, Tuple{sl, so}}}}}}, Tuple{Tuple{s5, wy}, Tuple{rk, tw}}}}}}}}:
      (b0, (a, (b, (j, (q, ((La.stands(a, v, x, e0, s1), ((%Equal.sym(H.Mem(), k, m, em) : N.Loads.same(_, b, x, two); back.same(m, two, b, v, x, e0, s2, e1, e2, e3)), (La.right(4n, b, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e0, s3), (s4, ((md, (La.link(v, x, two, G.At.mode(), md, e0, mv), mn)), (La.silent(two, v, x, e0, sl), La.link(v, x, two, G.At.echo(), 0, e0, so))))))), ((s5, way.cells(j, n, mk, top, two, c, q, a, b, t, m, shown, ns, ss, k, shown2, ns2, ss2, em, ed, wy)),
        ((%Equal.sym(H.Mem(), k, m, em) : N.Room.keeps(_, t, 24n); rk),
          (%Equal.sym(H.Mem(), k, m, em) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{_, shown2, ns2, ss2}, t); %Equal.sym(H.Spots(), shown2, shown, ed) : N.Task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, x, two, S.Cells{m, _, ns2, ss2}, t);
            La.task.words(None{}, c, q, Nil{}, Nil{}, Nil{}, two, m, shown, ns, ss, ns2, ss2, t, v, x, e0, tw))))))))))

def later(+l: Nat, +i: Nat, +e: {i == 0n : Nat}, h: No(Nat.is_eq(l, i))) -> No(Nat.is_eq(l, 0n)):
  %e : No(Nat.is_eq(l, _))
  h

def back(+u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, a: Sc.Buffer.same(v, u, b), c: Sc.Buffer.same(w, u, b), d: Sc.Buffer.same(x, w, b)) -> Sc.Buffer.same(x, v, b):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Mm.Buffers.at(x, b), Hd.through(u, w, v, x, b, a, c, d))

def ctl(+v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, h: Vi.New(v, w, x)) -> La.Ctl(v, x):
  match h:
    case Tuple{e, _}:
      e

# That the first lane keeps 24 roots fewer, as it has it in v: so there are not many lanes
def Mode.few(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat}))

def room.fits(+two: Nat, +h: Re.Room(two)) -> S.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))):
  Nm.fits.le(Nu.n32(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), Vi.fits(two, h))

# LEMMA. With this clause in N.Lane.comes nobody is on the way back while there are many lanes
def few.no(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +f: S.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))), y: S.View.of(u, 0n, two, v), a: S.Link.is(u, two, G.At.mode(), G.Mode.many()), h: Mode.few(two, v)) -> Empty:
  match h:
    case Tuple{+m, Tuple{+e, +n}}:
      K.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 24n), 0n, 24n, (%Equal.sym(U32, G.Mode.many(), m, K.some.inj(U32, G.Mode.many(), m, Equal.trans(Maybe<&2, U32>, Some{G.Mode.many()}, S.Link(v, two, G.At.mode()), Some{m}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, G.At.mode()), Some{G.Mode.many()}, Sw.slot.link(u, 0n, two, v, 49n, G.Mode.many(), f, {==}, y, Sw.first.slot(u, two, 49n, G.Mode.many(), a))), e))) : {Se.Cap.of(_) == 24n : Nat}; n)))

def room.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w)) -> Re.Room(N.Prog.two(g)):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{r, _}}, _}, _}:
      r

def comes.go(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +e: {i == 0n : Nat}, +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), q: Still(m, shown, k, shown2, u, w), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), a: N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)) ->
  N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x):
  match h q new:
    case Tuple{Tuple{+kn, _}, _} Tuple{em, Tuple{ed, +s1}} Tuple{e0, +sx}:
      comes.of(nr, g, i, own, c, es, t, m, shown, ns, ss, k, shown2, ns2, ss2, v, x, em, ed, e0, back(u, w, v, x, 1, Hd.one(v, u, sv), s1, Hd.one(x, w, sx)), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(x, 2), Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, later(l, i, e, ne), kn, sv, sx)),
        Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(x, 3), Hd.program(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, kn, sv, sx)), a)

def zero.of.plain(g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, i, own, c, es, cs, t, v)) -> {i == 0n : Nat}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{e, _}, _}:
      e

def zero.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(nr, g, i, own, c, es, cs, t, v)) -> {i == 0n : Nat}:
  zero.of.plain(g, i, own, c, es, cs, t, v, Fp.comes(nr, g, i, own, c, es, cs, t, v, h))

def few.of.plain(g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, i, own, c, es, cs, t, v)) -> Mode.few(N.Prog.two(g), v):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{m, _}}}}}, _}}}}}}:
      m

def few.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(nr, g, i, own, c, es, cs, t, v)) -> Mode.few(N.Prog.two(g), v):
  few.of.plain(g, i, own, c, es, cs, t, v, Fp.comes(nr, g, i, own, c, es, cs, t, v, h))

# LEMMA. The first lane is on its way back, and l is another lane
def comes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), way: Ta.Way(l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +y: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +a: N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)) ->
  N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x):
  match way:
    case Inl{+e}:
      K.ft(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), Equal.trans(Bool, True{}, Nat.is_eq(l, i), False{}, (%Equal.sym(Nat, l, 0n, e) : {True{} == Nat.is_eq(_, i) : Bool}; %Equal.sym(Nat, i, 0n, zero.of(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)) : {True{} == Nat.is_eq(0n, _) : Bool}; {==}), ne))
    case Inr{Inr{+a1}}:
      Empty.absurd(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), few.no(N.Prog.two(g), u, v, room.fits(N.Prog.two(g), room.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)), (%zero.of(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a) : S.View.of(u, _, N.Prog.two(g), v); y), a1, few.of(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)))
    case Inr{Inl{q}}:
      comes.go(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, zero.of(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a), h, still(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h, q), sv, new, a)

# the same, when the task that is asked for has a record: only a task without one is on its way back
def Ways(+own: Maybe<&2, S.Own>, +l: Nat, +g: N.Prog, +rs: Re.Recs(), +gone: Re.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers) -> Data:
  Gc.Alt(Ta.Way(l, g, rs, gone, ss, u), No(Maybe.is_none(&2, S.Own, own)))

def none.of.plain(g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, i, own, c, es, cs, t, v)) -> {own == None{} : Maybe<&2, S.Own>}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{_, Tuple{e, _}}, _}:
      e

def comes.by(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), way: Ways(own, l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +y: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +a: N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)) ->
  N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x):
  match way:
    case Inl{w0}:
      comes(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, w0, h, y, sv, new, a)
    case Inr{no}:
      K.ft(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), Equal.trans(Bool, True{}, Maybe.is_none(&2, S.Own, own), False{}, Equal.sym(Bool, Maybe.is_none(&2, S.Own, own), True{}, Equal.cong(Maybe<&2, S.Own>, Bool, z => Maybe.is_none(&2, S.Own, z), own, None{}, none.of.plain(g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, Fp.comes(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)))), no))

# A lane that goes on
# -------------------

def gone.first.plain(g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.gathers(g, i, own, c, es, cs, t, v)) -> {i == 0n : Nat}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{e, _}, _}:
      e

def gone.first(+nr: Maybe<&2, N.Far>, +g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(nr, g, i, own, c, es, cs, t, v)) -> {i == 0n : Nat}:
  gone.first.plain(g, i, own, c, es, cs, t, v, Fp.gathers(nr, g, i, own, c, es, cs, t, v, h))

def gathers.arrays(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +e: {i == 0n : Nat}, h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), new: Vi.New(v, w, x)) -> Sc.Buffer.same(x, v, 2):
  match h new:
    case Tuple{Tuple{kn, _}, _} Tuple{_, sx}:
      Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(x, 2), Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, later(l, i, e, ne), kn, sv, sx))

def goes.lane(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), +way: Ways(own, l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +y: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), a: Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)))) ->
  Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x))):
  match a:
    case Inl{a}:
      Inl{La.goes(nr, g, i, own, c, es, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, ctl(v, w, x, new), a, +ks => +n => +b => q => Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, b, q))}
    case Inr{Inl{+a}}:
      Inr{Inl{comes.by(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, way, h, y, sv, new, a)}}
    case Inr{Inr{+a}}:
      +e0 = gone.first(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)
      Inr{Inr{La.gathers(nr, g, i, own, c, es, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, ctl(v, w, x, new), gathers.arrays(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, x, ne, e0, h, sv, new), a, +ks => +n => +b => q =>
        (%e0 : Se.Lane.held(_, N.Prog.layout(g), ks, S.Cells{k, shown2, ns2, ss2}, t, n, b, x, N.Prog.two(g)); Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, b, (%Equal.sym(Nat, i, 0n, e0) : Se.Lane.held(_, N.Prog.layout(g), ks, S.Cells{m, shown, ns, ss}, t, n, b, v, N.Prog.two(g)); q))))}}

def goes.view(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +t: S.Space, +v: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), pl: Gc.And(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n)), +way: Ways(own, l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +vw: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u),
  q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, i, N.Prog.two(g), x))), r: S.Records.at(es, S.Cells{k, shown2, ns2, ss2}), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: S.Link.is(v, N.Prog.two(g), 17, S.Doing(i, own)), a3: N.Own.place(own, v, N.Prog.two(g)), a4: N.Ready.of(v, N.Prog.two(g), own, es, said),
  a5: Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)))) -> N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es}):
  match pl q:
    case Tuple{e2, _} Tuple{+x, Tuple{+new, y}}:
      +two = N.Prog.two(g)
      +e0 = ctl(v, w, x, new)
      (r, (x, (y, (La.link(v, x, two, G.At.epoch(), e, e0, a1), ((La.link(v, x, two, 17, S.Doing(i, own), e0, a2), (La.place(own, two, v, x, e0, a3), La.ready(two, own, es, said, v, x, e0, a4))), (t, (e2, goes.lane(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, ei, way, h, vw, sv, new, a5))))))))

def snd.fit(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), +e: Ap.Of(ss, i, t), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w)) -> Gc.Le(1n+i, 64n):
  Hd.snd(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n), Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, e, h))

# LEMMA
def goes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ne: No(Nat.is_eq(l, i)), +iz: Ta.In(S.Entries.ids(es), ids), +way: Ways(own, l, g, rs, gone, ss, u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.goes.far(nr, g, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es})) ->
  N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es}):
  match a:
    case Tuple{r, Tuple{+v, Tuple{+y, Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+t, Tuple{+ei, a5}}}}}}}:
      goes.view(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, i, own, c, es, t, v, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), way, h, y, Ta.shared(u, i, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, snd.fit(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), h, y), Ta.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, iz, r), a1, a2, a3, a4, a5)
