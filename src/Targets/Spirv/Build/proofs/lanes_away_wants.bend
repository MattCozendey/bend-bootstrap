# What the first lane away may want
# =================================
#
# While the program is parked there are no arrays, and there is a checkpoint, for the mode is the one of many lanes. Both stay true through the pass. So Wants of ./lanes_lane.bend holds at its end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_asks.bend as Aq
import ./lanes_away_ends.bend as En
import ./lanes_away_kept.bend as Ak
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_away_state.bend as Ap
import ./lanes_boots_opens.bend as Bo
import ./lanes_first_kept.bend as Fk
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_owner_last.bend as Lo2
import ./lanes_owner_start.bend as Lo
import ./lanes_quits_base.bend as Qb
import ./lanes_state.bend as S
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

def None.arrays(+bs: Mm.Buffers) -> Data:
  {Me.Read(bs, 2, 0) == Some{0} : Maybe<&2, U32>}

def Ground(+two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Link.is(bs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))

# the state
# ---------

def two.of(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, h: K.P2({Mm.Buffers.at(v, 1) == Mm.Buffers.at(us, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(us, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(us, 3) : Maybe<&2, Mm.Buffer>}))) -> {Mm.Buffers.at(v, 2) == Mm.Buffers.at(us, 2) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{_, Tuple{+b, _}}:
      b

def arrays.at(+g: N.Prog, +said: Ap.Ids(), +cs: S.Cells, +us: Mm.Buffers, p: S.Point, +es: Ap.Es(), h: N.Task.parks(g, said, cs, us, Ap.Root(p, es))) -> None.arrays(us):
  match p h:
    case S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+s, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +z}}, _}}}}}}}}}}}}}}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(us, 2, 0), Me.Read(v, 2, 0), Some{0}, Fk.read.same(us, v, 2, 0, two.of(N.Prog.two(g), us, v, Bo.shared(N.Prog.two(g), us, v, vw))), z)
    case S.Point.call{_} h:
      Empty.absurd(None.arrays(us), h)

def not.zero(+two: Nat, +bs: Mm.Buffers, +x: U32, +l: S.Link.is(bs, two, G.At.ground(), x), h: {We.At.is(two, bs, G.At.ground(), 0) == False{} : Bool}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), False{}, Na.eq.to(x, 0), (%l : {Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), U32.to_nat(0)) == False{} : Bool} ; h))

def grounds.of(+two: Nat, +us: Mm.Buffers, +gr: U32, +ck: Maybe<&2, Ss.Call>, +l: S.Link.is(us, two, G.At.ground(), gr), h: Qb.Base(two, us, ck)) -> {U32.is_eq(gr, 0) == False{} : Bool}:
  match h:
    case Tuple{_, +z}:
      not.zero(two, us, gr, l, z)

def Has(+us: Mm.Buffers, +gr: U32) -> Data:
  Gc.And(None.arrays(us), {U32.is_eq(gr, 0) == False{} : Bool})

def has.at(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, +gr: U32, +ts: Ap.Ts(), +me: N.Memory.now(g, q, cs, us, m, N.All.check(a)), +l: S.Link.is(us, N.Prog.two(g), G.At.ground(), gr), h: Ap.Heads(ts, g, S.Said.ids(N.All.said(a)), cs, us, m)) -> Has(us, gr):
  match h:
    case Tuple{+p, Tuple{+es, Tuple{_, Tuple{_, Tuple{+tp, +em}}}}}:
      (arrays.at(g, S.Said.ids(N.All.said(a)), cs, us, p, es, tp), grounds.of(N.Prog.two(g), us, gr, N.All.check(a), l, Qb.ground(g, q, cs, us, N.All.check(a), (%em : N.Memory.now(g, q, cs, us, _, N.All.check(a)); me))))

# LEMMA. gr: the word of the checkpoint
def has(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +gr: U32, +l: S.Link.is(us, N.Prog.two(g), G.At.ground(), gr), h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Has(us, gr):
  match h:
    case Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+hd, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+me, _}}}}, _}}}}}}}:
      has.at(g, q, a, cs, us, m, gr, N.All.tasks(a), me, l, hd)

# the pass up to Work.start
# -------------------------

def arrays.near(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs), h: None.arrays(bs)) -> None.arrays(cs):
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{0}, Lo2.memory(two, bs, cs, cs, e, kk, 0n, 0n, 2, 0, {==}, Ak.path(e, kk, two, bs, cs, sm, n)), h)

def ground.free(e: Lo.End, +two: Nat, h: {Am.Many(e) == True{} : Bool}) -> Ak.Free(e, two, G.At.ground()):
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      {==}
    case Lo.End.plain{}:
      K.ff(Ak.Free(Lo.End.plain{}, two, G.At.ground()), h)
    case Lo.End.asked{+how, +cl}:
      K.ff(Ak.Free(Lo.End.asked{how, cl}, two, G.At.ground()), h)

# the look at the place
# ---------------------

def One(+two: Nat, +id: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Nr.One(Ar.Rs(two, id), 0, En.Two(), cs, ds)

def kept.read(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, h: C.Kept(bs, cs, b, j)) -> {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+a, _}:
      a

def back(+ds: Mm.Buffers, +two: Nat, +id: Nat, +q: U32, +x: U32, +g: {A.Has(Ln.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}, h: V.Holds(1n, q, x, Ar.Rs(two, id), 0, ds)) -> S.Link.is(ds, two, q, x):
  match h:
    case Tuple{+a, _}:
      Aq.back(ds, two, q, x, (a, g))

def then.link(+two: Nat, +id: Nat, +q: U32, +x: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: A.Areas.fine(Ar.Rs(two, id)), +g: {A.Has(Ln.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}, +f: {Ie.Free(En.Two(), 1n, q, Ar.Rs(two, id)) == True{} : Bool}, +o: One(two, id, cs, ds), h: V.Holds(1n, q, x, Ar.Rs(two, id), 0, cs)) -> S.Link.is(ds, two, q, x):
  match h:
    case Tuple{+a, +g3}:
      +rs = Ar.Rs(two, id)
      +j = A.Addr(rs, 0, 1n, q)
      back(ds, two, id, q, x, g, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(cs, 0, j), Some{x}, kept.read(cs, ds, 0, j, Nr.one.kept(rs, 0, En.Two(), cs, ds, fi, 0, j, Ie.misses(En.Two(), 1n, q, rs, 0, fi, g3, f), o)), a), g3))

# LEMMA. A link that is none of the two
def link(+two: Nat, +id: Nat, +q: U32, +x: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: A.Areas.fine(Ar.Rs(two, id)), +g3: {A.Has(Ar.Rs(two, id), 1n, q) == True{} : Bool}, +g: {A.Has(Ln.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}, +f: {Ie.Free(En.Two(), 1n, q, Ar.Rs(two, id)) == True{} : Bool}, +o: One(two, id, cs, ds), h: S.Link.is(cs, two, q, x)) -> S.Link.is(ds, two, q, x):
  then.link(two, id, q, x, cs, ds, fi, g, f, o, Ar.link(cs, two, id, q, x, h, g3))

# LEMMA. A word of another buffer
def memory(+two: Nat, +id: Nat, +b: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: A.Areas.fine(Ar.Rs(two, id)), +ne: R.Miss(En.Two(), Ar.Rs(two, id), 0, b, j), +o: One(two, id, cs, ds)) -> {Me.Read(ds, b, j) == Me.Read(cs, b, j) : Maybe<&2, U32>}:
  kept.read(cs, ds, b, j, Nr.one.kept(Ar.Rs(two, id), 0, En.Two(), cs, ds, fi, b, j, ne, o))

# Wants
# -----

# LEMMA. At the end of the pass
def wants(+two: Nat, +id: Nat, +e: Lo.End, +kk: Nat, +gr: U32, +ys: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +fi: A.Areas.fine(Ar.Rs(two, id)), +en: {Am.Many(e) == True{} : Bool}, +n: Ak.Near(e, kk, two, bs, cs), +o: One(two, id, cs, ds), +l: S.Link.is(bs, two, G.At.ground(), gr), +mo: Bt.Vars.has(ys, G.Mode(), G.Mode.many()), h: Has(bs, gr)) -> La.Wants(0n, two, Me.St{ys, ds}):
  match h:
    case Tuple{+z, +nz}:
      (Inr{mo}, (Inr{(gr, (link(two, id, G.At.ground(), gr, cs, ds, fi, {==}, {==}, {==}, o, Ak.link(e, kk, two, 124n, G.At.ground(), gr, bs, cs, sm, {==}, {==}, ground.free(e, two, en), n, l)), nz))},
        (Inl{Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(cs, 2, 0), Some{0}, memory(two, id, 2, 0, cs, ds, fi, ({==}, ({==}, Unit{})), o), arrays.near(e, kk, two, bs, cs, sm, n, z))}, Inl{mo})))
