# lanes: the words that Pieces.make reads and writes, in a slice of the first lane
# ===============================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/pieces_make.bend as Pm
import ./lanes_state.bend as S
import ./lanes_areas.bend as Ae
import ./lanes_links.bend as Ln

# the word q of the area r of the first lane: 0 its machine, 1 its links
def X(+bs: Mm.Buffers, +two: Nat, +r: Nat, +q: U32) -> U32:
  Maybe.default(&2, U32, Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q)), 0)

def Is(+bs: Mm.Buffers, +two: Nat, +r: Nat, +q: U32) -> Data:
  {Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q)) == Some{X(bs, two, r, q)} : Maybe<&2, U32>}

def is.of(m: Maybe<&2, U32>, h: Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>) -> {m == Some{Maybe.default(&2, U32, m, 0)} : Maybe<&2, U32>}:
  match m h:
    case None{} Tuple{+x, e}:
      K.none.some(U32, ({None{} == Some{0} : Maybe<&2, U32>}), x, e)
    case Some{_} _:
      {==}

# what such a word is
def x.is(+bs: Mm.Buffers, +two: Nat, +r: Nat, +q: U32, +x: U32, h: {Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q)) == Some{x} : Maybe<&2, U32>}) -> {X(bs, two, r, q) == x : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q)), Some{x}, h)

def there(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +lt: Li.Le(1n+p, Sl.Slice.size(two))) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}>:
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, +o)}:
      %Gr.zero.l(Gr.U(p)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
      Sw.there.word(v, bs, bs, 0, Sl.Slice.size(two), p, f, g, K.le.lt(p, Sl.Slice.size(two), lt), w, s, {==})

# a word of the machine
def reg(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +p: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hi: Li.Le(1n+p, 128n)) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}>:
  there(bs, two, v, p, sm, vw, K.le.trans(1n+p, 1n+Nat.add(Sl.Slice.links(two), p), Sl.Slice.size(two), K.le.right(Sl.Slice.links(two), p), Sl.link.word(two, p, hi)))

# a link
def link(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +i: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +hi: Li.Le(1n+i, 128n)) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i))) == Some{x} : Maybe<&2, U32>}>:
  %Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Ln.place(two, 0n, Ln.Halves(two), i, Ln.halves(two))) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
  there(bs, two, v, Nat.add(Sl.Slice.links(two), i), sm, vw, Sl.link.word(two, i, hi))

def Now(+bs: Mm.Buffers, +two: Nat) -> V.Cells():
  Pt.Words(X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide()))

def all(+bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v)) -> V.All(Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, bs):
  (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.many())), link(bs, two, v, 55n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.base())), link(bs, two, v, 54n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.live())), link(bs, two, v, 126n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.ground())), link(bs, two, v, 124n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.hole())), link(bs, two, v, 125n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.back())), link(bs, two, v, 58n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, U32.add(G.At.back(), 1))), link(bs, two, v, 59n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, U32.add(G.At.back(), 2))), link(bs, two, v, 60n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, U32.add(G.At.back(), 3))), link(bs, two, v, 61n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, U32.add(G.At.back(), 4))), link(bs, two, v, 62n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, U32.add(G.At.back(), 5))), link(bs, two, v, 63n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.full())), link(bs, two, v, 87n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.short())), link(bs, two, v, 89n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.need())), link(bs, two, v, 101n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.mode())), link(bs, two, v, 49n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.class())), link(bs, two, v, 100n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.less())), link(bs, two, v, 57n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, G.At.epoch())), link(bs, two, v, 47n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 0)), reg(bs, two, v, 0n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 3)), reg(bs, two, v, 3n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 4)), reg(bs, two, v, 4n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 16)), reg(bs, two, v, 16n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 18)), reg(bs, two, v, 18n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 20)), reg(bs, two, v, 20n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 22)), reg(bs, two, v, 22n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 24)), reg(bs, two, v, 24n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 26)), reg(bs, two, v, 26n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 28)), reg(bs, two, v, 28n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Pages.used())), reg(bs, two, v, 32n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Pages.all())), reg(bs, two, v, 34n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Reg.start())), reg(bs, two, v, 40n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Reg.old())), reg(bs, two, v, 42n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Reg.lim())), reg(bs, two, v, 50n, sm, vw, {==}))), {==}), (((is.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, G.Reg.slide())), reg(bs, two, v, 56n, sm, vw, {==}))), {==}), Unit{}))))))))))))))))))))))))))))))))))

# The words after it
# ------------------

# p: there was a checkpoint already; g: the program uses more pages than before
def Next(+p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r24: U32, +r26: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> V.Cells():
  Pt.Words(Pt.Most(w, le, ep), Pt.Up(r24), U32.sub(r24, ol), Bool.pick(U32, p, gd, O.Left(Pt.Up(r24), 16n)), Bool.pick(U32, p, Pt.Nb(cl), 0), Bool.pick(U32, p, b0, x0), Bool.pick(U32, p, b1, fx), Bool.pick(U32, p, b2, r20), Bool.pick(U32, p, b3, r22), Bool.pick(U32, p, b4, r24), Bool.pick(U32, p, b5, r26), 0, 0, Pt.Need(Pt.Up(r24), cl, Pt.Most(w, le, ep), pc), G.Mode.many(), cl, le, ep, c0, c3, c4, Pt.St(Pt.Up(r24), Pt.Most(w, le, ep), pc), U32.sub(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), 512), Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), U32.add(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), U32.add(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Bool.pick(U32, g, O.Left(Pt.Up(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl)), 16n), r28), Bool.pick(U32, g, Pt.Up(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl)), up), pg, Pt.St(Pt.Up(r24), Pt.Most(w, le, ep), pc), Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), U32.sub(Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl), 512), Pt.End(Pt.Up(r24), Pt.Most(w, le, ep), pc, cl))

def next.is(p: Bool, g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r24: U32, +r26: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> {R.State.ps(Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r24, r26, r28, up, pg, sa, ol, li, sl)) == Next(p, g, x0, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r24, r26, r28, up, pg, sa, ol, li, sl) : V.Cells()}:
  match p g:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# what has to be known for the run
def Ready(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32) -> Data:
  Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, 0n, two, v)), Gc.And(Gc.And(Le.Room(vs), Le.Has.all(V.Un(Pt.Facts(0, fp, pd, fx, w, pc), Ln.Areas(Ln.Halves(two))), vs)), Gc.And(Gc.And({Pt.Can(0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())) == True{} : Bool}, Gc.And({U32.is_ne(X(bs, two, 1n, G.At.ground()), 0) == p : Bool}, {U32.is_lt(X(bs, two, 0n, 28), Pt.End(Pt.Up(X(bs, two, 0n, 24)), Pt.Most(w, X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch())), pc, X(bs, two, 1n, G.At.class()))) == g : Bool})),
    Gc.And({Me.Read(bs, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))) == Some{x0} : Maybe<&2, U32>}, R.Miss(Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n)))))))

def Ends(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +i: U32, +j: U32) -> Data:
  R.Ends(Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs), Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())), vs, Pt.Facts(0, fp, pd, fx, w, pc), bs, Ln.Areas(Ln.Halves(two)), 0, i, j)

def run(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +i: U32, +j: U32, h: Ready(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc), +mi: R.Miss(Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, i, j)) -> Ends(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, i, j):
  ((+sm, +vw), ((+r, +ha), ((+e1, (+e2, +e3)), (+e4, +ms)))) = h
  Pm.makes()(True{})(p)(g)(x0)(vs)(bs)(Ln.Halves(two))(n)(0)(fp)(pd)(fx)(w)(pc)(X(bs, two, 1n, G.At.many()))(X(bs, two, 1n, G.At.base()))(X(bs, two, 1n, G.At.live()))(X(bs, two, 1n, G.At.ground()))(X(bs, two, 1n, G.At.hole()))(X(bs, two, 1n, G.At.back()))(X(bs, two, 1n, U32.add(G.At.back(), 1)))(X(bs, two, 1n, U32.add(G.At.back(), 2)))(X(bs, two, 1n, U32.add(G.At.back(), 3)))(X(bs, two, 1n, U32.add(G.At.back(), 4)))(X(bs, two, 1n, U32.add(G.At.back(), 5)))(X(bs, two, 1n, G.At.full()))(X(bs, two, 1n, G.At.short()))(X(bs, two, 1n, G.At.need()))(X(bs, two, 1n, G.At.mode()))(X(bs, two, 1n, G.At.class()))(X(bs, two, 1n, G.At.less()))(X(bs, two, 1n, G.At.epoch()))(X(bs, two, 0n, 0))(X(bs, two, 0n, 3))(X(bs, two, 0n, 4))(X(bs, two, 0n, 16))(X(bs, two, 0n, 18))(X(bs, two, 0n, 20))(X(bs, two, 0n, 22))(X(bs, two, 0n, 24))(X(bs, two, 0n, 26))(X(bs, two, 0n, 28))(X(bs, two, 0n, G.Pages.used()))(X(bs, two, 0n, G.Pages.all()))(X(bs, two, 0n, G.Reg.start()))(X(bs, two, 0n, G.Reg.old()))(X(bs, two, 0n, G.Reg.lim()))(X(bs, two, 0n, G.Reg.slide()))(i)(j)(e1)(e2)(e3)(e4)(ms)(Ln.fine(two, sm))(r)(ha)(all(bs, two, v, sm, vw))(mi)

def Done(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +cs: Mm.Buffers) -> Data:
  {Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{Le.Puts(V.Un(R.State.us(Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}

def same.of(+vs: List<&2, U32>, +ws: List<&2, U32>, +m: Maybe<&2, Me.St>, +cs: Mm.Buffers, +ds: Mm.Buffers, +a: {m == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, +b: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{ws, ds}, Me.St{vs, cs}, K.some.inj(Me.St, Me.St{ws, ds}, Me.St{vs, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{vs, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, b), a)))

def kept.of(+m: Maybe<&2, Me.St>, z: R.State, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +cs: Mm.Buffers, +us: List<&2, U32>, +rs: Ar.Areas(), +i: U32, +j: U32, +e: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, x: R.Ends(m, z, vs, fs, bs, rs, 0, i, j)) -> C.Kept(bs, cs, i, j):
  match z x:
    case R.State{+u1, +ps} Tuple{+ds, (+run, (_, (_, +kp)))}:
      %same.of(us, Le.Puts(V.Un(u1, rs), vs), m, cs, ds, e, run) : C.Kept(bs, _, i, j)
      kp

# LEMMA: a word that Pieces.make does not write stays
def kept(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +cs: Mm.Buffers, +i: U32, +j: U32, +h: Ready(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc), +e: Done(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, cs), +mi: R.Miss(Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, i, j)) -> C.Kept(bs, cs, i, j):
  kept.of(Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs), Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())), vs, Pt.Facts(0, fp, pd, fx, w, pc), bs, cs, Le.Puts(V.Un(R.State.us(Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), Ln.Areas(Ln.Halves(two)), i, j, e, run(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, i, j, h, mi))

def got.of(+m: Maybe<&2, Me.St>, z: R.State, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +i: U32, +j: U32, x: R.Ends(m, z, vs, fs, bs, rs, 0, i, j)) ->
    Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Some{Me.St{Le.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, V.All(R.State.ps(z), rs, 0, cs))>:
  match z x:
    case R.State{_, _} Tuple{+cs, (+run, ((_, (_, (_, al))), _))}:
      (cs, (run, al))

def slot.miss(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, h: Ready(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc)) -> R.Miss(Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))):
  (_, (_, (_, (_, ms)))) = h
  ms

# LEMMA: the run, and the words that it leaves
def got(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +h: Ready(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc)) -> Sigma<&2, &2, Mm.Buffers, cs => K.P2(Done(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, cs), V.All(Next(p, g, x0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs))>:
  %next.is(p, g, x0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())) : Sigma<&2, &2, Mm.Buffers, cs => K.P2(Done(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, cs), V.All(_, Ln.Areas(Ln.Halves(two)), 0, cs))>
  got.of(Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs), Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide())), vs, Pt.Facts(0, fp, pd, fx, w, pc), bs, Ln.Areas(Ln.Halves(two)), 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n)), run(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n)), h, slot.miss(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, h)))

# the other buffers stay
def others(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +cs: Mm.Buffers, +k: U32, e: Done(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, pc, cs), w1: {Sp.Spares(G.Pieces.make(), k) == True{} : Bool}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  Sp.spares(G.Pieces.make(), k, w1)(n)(vs)(bs)(Le.Puts(V.Un(R.State.us(Pt.Made(True{}, p, g, x0, 0, fp, pd, fx, w, pc, X(bs, two, 1n, G.At.many()), X(bs, two, 1n, G.At.base()), X(bs, two, 1n, G.At.live()), X(bs, two, 1n, G.At.ground()), X(bs, two, 1n, G.At.hole()), X(bs, two, 1n, G.At.back()), X(bs, two, 1n, U32.add(G.At.back(), 1)), X(bs, two, 1n, U32.add(G.At.back(), 2)), X(bs, two, 1n, U32.add(G.At.back(), 3)), X(bs, two, 1n, U32.add(G.At.back(), 4)), X(bs, two, 1n, U32.add(G.At.back(), 5)), X(bs, two, 1n, G.At.full()), X(bs, two, 1n, G.At.short()), X(bs, two, 1n, G.At.need()), X(bs, two, 1n, G.At.mode()), X(bs, two, 1n, G.At.class()), X(bs, two, 1n, G.At.less()), X(bs, two, 1n, G.At.epoch()), X(bs, two, 0n, 0), X(bs, two, 0n, 3), X(bs, two, 0n, 4), X(bs, two, 0n, 16), X(bs, two, 0n, 18), X(bs, two, 0n, 20), X(bs, two, 0n, 22), X(bs, two, 0n, 24), X(bs, two, 0n, 26), X(bs, two, 0n, 28), X(bs, two, 0n, G.Pages.used()), X(bs, two, 0n, G.Pages.all()), X(bs, two, 0n, G.Reg.start()), X(bs, two, 0n, G.Reg.old()), X(bs, two, 0n, G.Reg.lim()), X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs))(cs)(e)

# a word of the machine, or a link, that is none of them
def Free(ps: V.Cells(), +r: Nat, +i: U32, +rs: Ar.Areas()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+k, +q, _}, rest}:
      (Ar.Has(rs, k, q) && Bool.not(V.Same(k, q, r, i))) && Free(rest, r, i, rs)

def misses(ps: V.Cells(), +r: Nat, +i: U32, +rs: Ar.Areas(), +fi: Ar.Areas.fine(rs), +g: {Ar.Has(rs, r, i) == True{} : Bool}, +c: {Ar.Buf(rs, r) == 0 : U32}, +h: {Free(ps, r, i, rs) == True{} : Bool}) -> R.Miss(ps, rs, 0, 0, Ar.Addr(rs, 0, r, i)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+k, +q, +w}, +rest}:
      +h1 = {K.and.l(Ar.Has(rs, k, q) && Bool.not(V.Same(k, q, r, i)), Free(rest, r, i, rs), h) : {Ar.Has(rs, k, q) && Bool.not(V.Same(k, q, r, i)) == True{} : Bool}}
      ((%c : {Wr.Apart(Ar.Buf(rs, k), Ar.Addr(rs, 0, k, q), _, Ar.Addr(rs, 0, r, i)) == True{} : Bool}; R.apart(rs, 0, k, q, r, i, fi, K.and.l(Ar.Has(rs, k, q), Bool.not(V.Same(k, q, r, i)), h1), g, R.not.true(V.Same(k, q, r, i), K.and.r(Ar.Has(rs, k, q), Bool.not(V.Same(k, q, r, i)), h1)))),
        misses(rest, r, i, rs, fi, g, c, K.and.r(Ar.Has(rs, k, q) && Bool.not(V.Same(k, q, r, i)), Free(rest, r, i, rs), h)))
