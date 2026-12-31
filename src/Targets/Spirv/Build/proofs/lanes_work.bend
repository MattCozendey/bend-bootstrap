import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv
import ./lanes_run_ends.bend as En
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/work_over.bend as Wo

# Whether the lane works in this dispatch, in the words of the state
# ====================================================================
#
# The last part of Work.start of ../../Machine/group.bend (P.Part). id: the record of the own work; x: what it says in the bank b, which this dispatch reads: not 0 when nobody needs the work any more.

def Does(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +does: U32) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, 17, does), S.Link.is(u, two, G.At.own(), S.Bytes(id)))))

# the word j of the buffer i is none that this part reads or writes
def Other(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +i: U32, +j: U32) -> Data:
  R.Miss(P.Words(b, 0, 0), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), i, j)

# STATEMENT. A lane that works goes on with its work, or it ends (5) with Fail 1 and Run 0. The first lane away from its place goes on with Park.look when P.Look.after is not 0. i and j: any other word
def Works.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+id: Nat -> @+b: Bool -> @+x: U32 -> @+aside: U32 -> @+fail: U32 -> @+wish: U32 -> @+i: U32 -> @+j: U32 -> @+v: Mm.Buffers -> Sw.Small(two) -> Ar.Areas.fine(P.Areas(Ln.Halves(two), id)) -> L.Room(vs) -> L.Has.all(V.Un(P.Facts(Ln.Start(l, two), b, aside, fail, wish), P.Areas(Ln.Halves(two), id)), vs) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, 17, 1) -> S.Link.is(v, two, G.At.own(), S.Bytes(id)) -> S.Note.is(bs, id, U32.add(9, Me.Bit(b)), x) -> Other(two, l, id, b, i, j) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(P.Part()), n, 0, 0, vs, bs) == T.Code(P.Next(P.Look.after(U32.is_ne(x, 0), aside, fail, wish)), n, L.Puts(V.Un(P.Sets(U32.is_ne(x, 0)), P.Areas(Ln.Halves(two), id)), vs), cs) : Maybe<&2, Me.St>}, Gc.And(Does(cs, two, l, id, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>}))))

# STATEMENT. A lane without work: Run is 0, and the buffers are the very same
def Idles.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+b: Bool -> @+does: U32 -> @+aside: U32 -> @+fail: U32 -> @+wish: U32 -> @+v: Mm.Buffers -> {U32.is_eq(does, 1) == False{} : Bool} -> Sw.Small(two) -> Ar.Areas.fine(P.Areas.few(Ln.Halves(two))) -> L.Room(vs) -> L.Has.all(V.Un(P.Facts(Ln.Start(l, two), b, aside, fail, wish), P.Areas.few(Ln.Halves(two))), vs) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, 17, does) ->
    {Me.Code.run(G.Group.slice(P.Part()), n, 0, 0, vs, bs) == T.Code(P.Next(P.Look(aside, fail, 0, wish)), n, Me.With(U32, vs, Ma.Run(), 0, 0), bs) : Maybe<&2, Me.St>}

# Their proofs
# ------------

def cell(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +x: U32, hx: S.Note.is(bs, id, U32.add(9, Me.Bit(b)), x)) -> V.Holds(2n, U32.add(9, Me.Bit(b)), x, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs):
  match b:
    case True{}:
      Lv.note(bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 2n, id, 0n, 10n, x, hx, {==}, {==}, {==})
    case False{}:
      Lv.note(bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 2n, id, 0n, 9n, x, hx, {==}, {==}, {==})

def done(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +b: Bool, +x: U32, +sm: Sw.Small(two), +al: V.All(P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Does(cs, two, l, id, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)):
  match s:
    case (+u, +vw):
      (u, (vw, (Ln.link([V.Cell{1n, 17, Ar.Num{Bool.pick(U32, U32.is_ne(x, 0), 5, 1)}}], cs, two, l, Ln.Halves(two), u, 17n, Bool.pick(U32, U32.is_ne(x, 0), 5, 1), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), 1n, 17, Ar.Num{Bool.pick(U32, U32.is_ne(x, 0), 5, 1)}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), (%Lv.bare(S.Bytes(id)) : S.Link.is(u, two, 102, _); Ln.link([V.Cell{1n, 102, Ar.Num{U32.add(S.Bytes(id), 0)}}], cs, two, l, Ln.Halves(two), u, 102n, U32.add(S.Bytes(id), 0), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), 1n, 102, Ar.Ptr{2n, 0}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))

def both(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +b: Bool, +x: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +al: V.All(P.Words(b, x, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs), k: En.Kept(bs, cs, Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47))) -> Does(cs, two, l, id, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)):
  match k:
    case Tuple{_, +ks}:
      done(cs, two, l, id, b, x, sm, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +b: Bool, +x: U32, +aside: U32, +fail: U32, +wish: U32, +i: U32, +j: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +fi: Ar.Areas.fine(P.Areas(Ln.Halves(two), id)), +r: L.Room(vs), +vw: S.View.of(bs, l, two, v), +e47: R.Ends(R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(Ln.Halves(two), id)), P.After(b, x, U32.is_ne(x, 0)), vs, P.Facts(Ln.Start(l, two), b, aside, fail, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 0, Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), q: R.Ends(R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(Ln.Halves(two), id)), P.After(b, x, U32.is_ne(x, 0)), vs, P.Facts(Ln.Start(l, two), b, aside, fail, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(P.Part()), n, 0, 0, vs, bs) == T.Code(P.Next(P.Look.after(U32.is_ne(x, 0), aside, fail, wish)), n, L.Puts(V.Un(P.Sets(U32.is_ne(x, 0)), P.Areas(Ln.Halves(two), id)), vs), cs) : Maybe<&2, Me.St>}, Gc.And(Does(cs, two, l, id, Bool.pick(U32, U32.is_ne(x, 0), 5, 1)), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>})))):
  match q:
    case (+cs, (+run, ((+s1, (+s2, (+s3, +al))), (_, (+kr, +kz))))):
      (cs, (Wo.next(vs, bs, cs, Ln.Halves(two), id, Ln.Start(l, two), n, b, x, aside, fail, wish, fi, r, run, (s1, (s2, (s3, al)))), (both(bs, cs, two, l, id, b, x, v, sm, vw, al, En.kept.of(P.After(b, x, U32.is_ne(x, 0)), R.Run(P.Runs(), n, Nil{}, vs, bs, P.Areas(Ln.Halves(two), id)), vs, P.Facts(Ln.Start(l, two), b, aside, fail, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47), cs, run, e47)), (kr, kz))))

def free(b: Bool, +x: U32, +two: Nat, +id: Nat) -> L.Yes(Ln.Free(P.Words(b, x, 1), 47, P.Areas(Ln.Halves(two), id))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def works() -> Works.law():
  +vs => +bs => +two => +l => +n => +id => +b => +x => +aside => +fail => +wish => +i => +j => +v => +sm => +fi => +r => +ha => +vw => +kw => +ko => +hx => +mi =>
    +al = {(Ln.holds(bs, two, l, Ln.Halves(two), v, 17n, 1, Ln.halves(two), sm, vw, kw, {==}), ((%Equal.sym(U32, U32.add(S.Bytes(id), 0), S.Bytes(id), Lv.bare(S.Bytes(id))) : V.Holds(1n, 102, _, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs); Ln.holds(bs, two, l, Ln.Halves(two), v, 102n, S.Bytes(id), Ln.halves(two), sm, vw, ko, {==})), (cell(b, bs, two, l, id, x, hx), Unit{}))) : V.All(P.Words(b, x, 1), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs)}
    ended(vs, bs, two, l, n, id, b, x, aside, fail, wish, i, j, v, sm, fi, r, vw, Wo.runs(vs, bs, Ln.Halves(two), id, Ln.Start(l, two), n, b, x, aside, fail, wish, 0, Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47), fi, r, ha, al, Ln.misses(P.Words(b, x, 1), 47, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), fi, {==}, {==}, free(b, x, two, id))), Wo.runs(vs, bs, Ln.Halves(two), id, Ln.Start(l, two), n, b, x, aside, fail, wish, i, j, fi, r, ha, al, mi))

def idles() -> Idles.law():
  +vs => +bs => +two => +l => +n => +b => +does => +aside => +fail => +wish => +v => +no => +sm => +fi => +r => +ha => +vw => +kw =>
    Wo.idles()(vs)(bs)(Ln.Halves(two))(Ln.Start(l, two))(n)(b)(does)(aside)(fail)(wish)(no)(fi)(r)(ha)((Ln.holds(bs, two, l, Ln.Halves(two), v, 17n, does, Ln.halves(two), sm, vw, kw, {==}), Unit{}))
