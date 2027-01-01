# The first lane says what it owes: a lane that goes on
# =========================================================
#
# As ./lanes_rest_kinds.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_task.bend as Ta
import ./lanes_said_task.bend as Tas
import ./lanes_rest_kinds.bend as Old
import ./lanes_said_off.bend as Pf
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/group.bend as Sl
import ./lanes_sees.bend as Se
import ./lanes_far_plain.bend as Fp

# the first lane owes a word, and on its way back it owes none
def owed(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +f: S.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))), y: S.View.of(u, 0n, two, v), h: Pf.Pays(two, u), z: S.Link.is(v, two, G.At.echo(), 0), -X: Type) -> X:
  match h:
    case Tuple{+a, Tuple{e, ne}}:
      K.ff(X, Equal.trans(Bool, False{}, U32.is_eq(a, 0), True{}, Equal.sym(Bool, U32.is_eq(a, 0), False{}, ne), (%(K.some.inj(U32, 0, a, Equal.trans(Maybe<&2, U32>, Some{0}, S.Link(v, two, G.At.echo()), Some{a}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, G.At.echo()), Some{0}, z), Sw.slot.link(u, 0n, two, v, 104n, a, f, {==}, y, Sw.first.slot(u, two, 104n, a, e))))) : {U32.is_eq(_, 0) == True{} : Bool}; {==})))

def echo.of(g: N.Prog, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Old.Es(), +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, i, own, c, es, cs, t, v)) -> S.Link.is(v, N.Prog.two(g), G.At.echo(), 0):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}}}, _}}}}}}:
      e

def comes.by(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: Old.No(Nat.is_eq(l, i)), way: Pf.Pays(N.Prog.two(g), u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +y: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +a: N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)) ->
  N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x):
  +two = N.Prog.two(g)
  +e = {Old.zero.of(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a) : {i == 0n : Nat}}
  owed(two, u, v, Old.room.fits(two, Old.room.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)), (%e : S.View.of(u, _, two, v); y), way, echo.of(g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, Fp.comes(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)), N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x))

def goes.lane(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: Old.No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), +way: Pf.Pays(N.Prog.two(g), u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +y: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), a: Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)))) ->
  Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{k, shown2, ns2, ss2}, t, x))):
  match a:
    case Inl{a}:
      Inl{La.goes(nr, g, i, own, c, es, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, Old.ctl(v, w, x, new), a, +ks => +n => +b => q => Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, b, q))}
    case Inr{Inl{+a}}:
      Inr{Inl{comes.by(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, way, h, y, sv, new, a)}}
    case Inr{Inr{+a}}:
      +e0 = Old.gone.first(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v, a)
      Inr{Inr{La.gathers(nr, g, i, own, c, es, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, Old.ctl(v, w, x, new), Old.gathers.arrays(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, x, ne, e0, h, sv, new), a, +ks => +n => +b => q =>
        (%e0 : Se.Lane.held(_, N.Prog.layout(g), ks, S.Cells{k, shown2, ns2, ss2}, t, n, b, x, N.Prog.two(g)); Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, b, (%Equal.sym(Nat, i, 0n, e0) : Se.Lane.held(_, N.Prog.layout(g), ks, S.Cells{m, shown, ns, ss}, t, n, b, v, N.Prog.two(g)); q))))}}

def goes.view(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +ne: Old.No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), pl: Gc.And(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n)), +way: Pf.Pays(N.Prog.two(g), u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +vw: S.View.of(u, i, N.Prog.two(g), v), +sv: Sc.Shared.same(v, u),
  q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, i, N.Prog.two(g), x))), r: S.Records.at(es, S.Cells{k, shown2, ns2, ss2}), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: S.Link.is(v, N.Prog.two(g), 17, S.Doing(i, own)), a3: N.Own.place(own, v, N.Prog.two(g)), a4: N.Ready.of(v, N.Prog.two(g), own, es, said),
  a5: Gc.Alt(N.Lane.goes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), Gc.Alt(N.Lane.comes.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v), N.Lane.gathers.far(nr, g, i, own, c, es, S.Cells{m, shown, ns, ss}, t, v)))) -> N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es}):
  match pl q:
    case Tuple{e2, _} Tuple{+x, Tuple{+new, y}}:
      +two = N.Prog.two(g)
      +e0 = Old.ctl(v, w, x, new)
      (r, (x, (y, (La.link(v, x, two, G.At.epoch(), e, e0, a1), ((La.link(v, x, two, 17, S.Doing(i, own), e0, a2), (La.place(own, two, v, x, e0, a3), La.ready(two, own, es, said, v, x, e0, a4))), (t, (e2, goes.lane(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, own, c, es, t, v, x, ne, ei, way, h, vw, sv, new, a5))))))))

def goes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Old.Es(), +ne: Old.No(Nat.is_eq(l, i)), +iz: Ta.In(S.Entries.ids(es), ids), +way: Pf.Pays(N.Prog.two(g), u), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.goes.far(nr, g, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es})) ->
  N.Task.goes.far(nr, g, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.runs{i}, S.Point.call{c}, es}):
  match a:
    case Tuple{r, Tuple{+v, Tuple{+y, Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+t, Tuple{+ei, a5}}}}}}}:
      goes.view(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, i, own, c, es, t, v, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), way, h, y, Ta.shared(u, i, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, Old.snd.fit(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), h, y), Tas.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, iz, r), a1, a2, a3, a4, a5)
