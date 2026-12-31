# The turns of Rt.slide with a mark, from any of them to the end of the slide
# ===========================================================================
#
# Rt.slide starts with a marked instruction, as Rt.scan does. Here is for it what lanes_scans.bend says for the scan. LAW piece: from any place in it the lane can go on in bulk to the end of the slide, and there the cells are
# the words e of the end of Rt.slide in Native, and the two locals are the ones of the end. LAW inside: none of these acts changes a word that Rt.slide may not write: it writes the two low words of its locals, and the
# cells from lo to last.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Lsl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/marked_slide.bend as Ms
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/slide_spec.bend as Ss
import ../../Link/proofs/slide_cells.bend as Sce
import ../../Link/proofs/slide_means.bend as Sm
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/turn_spec.bend as Ts
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_mem.bend as Tm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_scans.bend as Sc

# The lane in a slide
# -------------------

def Vs() -> Data:
  List<&2, U32>

def Ws() -> Data:
  List<&2, Nt.Wd>

def Mu() -> Data:
  Maybe<&2, U32>

# what a slide does: the words up to top go down by x, and a pointer to them from to on goes down as much. lo: the first cell that it writes; last: the end of them; e: the words of the end
type Goal is Data:
  Goal{lo: Nat, last: Nat, x: Nat, to: Nat, top: Nat, e: List<&2, Nt.Wd>}

# where it is: c words are left, the next goes from i to j, and the words are ws
type Row is Data:
  Row{c: Nat, i: Nat, j: Nat, ws: List<&2, Nt.Wd>}

def Goal.lo(g: Goal) -> Nat:
  match g:
    case Goal{lo, _, _, _, _, _}:
      lo

def Goal.last(g: Goal) -> Nat:
  match g:
    case Goal{_, last, _, _, _, _}:
      last

def Goal.to(g: Goal) -> Nat:
  match g:
    case Goal{_, _, _, to, _, _}:
      to

def Goal.top(g: Goal) -> Nat:
  match g:
    case Goal{_, _, _, _, top, _}:
      top

def Goal.e(g: Goal) -> Ws():
  match g:
    case Goal{_, _, _, _, _, e}:
      e

def Row.c(s: Row) -> Nat:
  match s:
    case Row{c, _, _, _}:
      c

def Row.i(s: Row) -> Nat:
  match s:
    case Row{_, i, _, _}:
      i

def Row.j(s: Row) -> Nat:
  match s:
    case Row{_, _, j, _}:
      j

def Row.ws(s: Row) -> Ws():
  match s:
    case Row{_, _, _, ws}:
      ws

def Writes(+fp: U32) -> Vs():
  [B.Local(fp, 0), B.Local(fp, 1)]

def Not(+fp: U32, +o: U32) -> Data:
  {Ts.Among(Writes(fp), o) == False{} : Bool}

# the words of control that a slide in the frame fp reads
def Words(+fp: U32) -> Vs():
  [22, 24, B.Local(fp, 0), U32.add(B.Local(fp, 0), 1), B.Local(fp, 1), U32.add(B.Local(fp, 1), 1)]

# the frame fp lies so in the slice that these words are different ones, and none is the word 0
def Fit(+two: Nat, +fp: U32) -> Data:
  Gc.And(Gc.And({Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, Gc.And({U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, Gc.And(Not(fp, U32.add(B.Local(fp, 0), 1)), Gc.And(Not(fp, U32.add(B.Local(fp, 1), 1)), Gc.And(Not(fp, 22), Not(fp, 24)))))),
    Gc.And(Sc.Stay.all(Words(fp), two), Not(fp, 0)))

def Highs(+v: Mm.Buffers, +fp: U32) -> Data:
  Gc.And(Tn.There(v, U32.add(B.Local(fp, 0), 1)), Tn.There(v, U32.add(B.Local(fp, 1), 1)))

def Regs(+v: Mm.Buffers, +fp: U32, +i: Nat, +j: Nat, +g: Goal) -> Data:
  B.Slide.has(v, fp, Cd.Low8(i), Cd.Low8(j), Cd.Low8(Goal.to(g)), Cd.Low8(Goal.top(g)))

# the place s is one of the slide g
def Ord(+g: Goal, +s: Row) -> Data:
  match g s:
    case Goal{+lo, +last, +x, +to, +top, +e} Row{+c, +i, +j, +ws}:
      Gc.And(Gc.And({Nat.add(c, i) == top : Nat}, {Nat.add(c, j) == last : Nat}), Gc.And(Gc.And(Li.Le(lo, j), Li.Le(j, i)), Gc.And(Gc.And({Nat.sub(i, j) == x : Nat}, Gc.And(Li.Le(x, to), Li.Le(to, top))), Gc.And(Ss.Asks(c, ws, i), {Ss.Down(c, x, to, top, ws, i, j) == e : Ws()}))))

def In(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Row) -> Data:
  Gc.And(Gc.And(Mt.Marked(v, pc, 1), Highs(v, fp)), Gc.And(Sp.Good(n, q, Row.ws(s), v), Gc.And(Regs(v, fp, Row.i(s), Row.j(s), g), Ord(g, s))))

def End(+n: Lr.Nums, +q: Nat, +g: Goal, +fp: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Sp.Good(n, q, Goal.e(g), v), Regs(v, fp, Goal.top(g), Goal.last(g), g))

def Cpu.pc(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{pc, _, _, _, _}:
      pc

# the lane is at the marked instruction, no question is open, and s is what is left
def At(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +s: Row) -> Data:
  Hp.Ex(Nat, q => Gc.And(Sc.Room(q, Goal.top(g)), Gc.And(S.Control.is(v, 0, 0), In(n, q, g, Cpu.pc(d), Sc.Cpu.fp(d), v, s))))

# the slide is over
def Over(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, q => Gc.And(Sc.Room(q, Goal.top(g)), Gc.And(S.Control.is(v, 0, 0), End(n, q, g, Sc.Cpu.fp(d), v))))

# only the low words of the two locals and the cells from lo to hi change
def Else(+v: Mm.Buffers, +u: Mm.Buffers, +fp: U32, +lo: Nat, +hi: Nat) -> Type:
  @+b: U32 -> @+o: U32 -> @out: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, Sp.Off(o, lo, hi)> -> @ctl: {Bool.and(U32.is_eq(b, 0), Ts.Among(Writes(fp), o)) == False{} : Bool} -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}

def Arrays(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Tm.Same(v, u, 2)

# after a turn the lane is there again with less work, or the slide is over
def After(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +s: Row, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d1 == d : S.Cpu}, Hp.Ex(Row, s2 => Gc.And(At(n, g, d, u, s2), Li.Le(1n+Row.c(s2), Row.c(s))))), Gc.And({d1 == Sc.Cpu.next(d) : S.Cpu}, Over(n, g, d, u)))

# The work of some rounds
# -----------------------

def Split(+k: Nat, +c: Nat) -> Data:
  Hp.Ex(Nat, r => Gc.And({c == Nat.add(Nat.min(k, c), r) : Nat}, Li.Le(r, c)))

def split.up(+k: Nat, +c: Nat, h: Split(k, c)) -> Split(1n+k, 1n+c):
  (+r, (+e, +l)) = h
  (r, (Equal.cong(Nat, Nat, n => 1n+n, c, Nat.add(Nat.min(k, c), r), e), K.le.succ(r, c, l)))

def split(k: Nat, c: Nat) -> Split(k, c):
  match k c:
    case 0n +c0:
      (c0, ({==}, K.le.refl(c0)))
    case 1n+(+p) 0n:
      (0n, ({==}, {==}))
    case 1n+(+p) 1n+(+r):
      split.up(p, r, split(p, r))

def Less(+k: Nat, +c: Nat) -> Data:
  Hp.Ex(Nat, r => Gc.And({c == Nat.add(Nat.min(k, c), r) : Nat}, Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c))))

def less.up(+k: Nat, +c: Nat, h: Split(k, c)) -> Less(1n+k, 1n+c):
  (+r, (+e, +l)) = h
  (r, (Equal.cong(Nat, Nat, n => 1n+n, c, Nat.add(Nat.min(k, c), r), e), Inr{l}))

def less(+k: Nat, c: Nat) -> Less(1n+k, c):
  match c:
    case 0n:
      (0n, ({==}, Inl{{==}}))
    case 1n+(+p):
      less.up(k, p, split(k, p))

def Moved(+q: Nat, +d: Nat, +r: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +i: Nat, +j: Nat, +ws: Ws()) -> Data:
  Gc.And(Ord(Goal{lo, last, x, to, top, e}, Row{r, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, ws, i, j)}), {Nm.fits(Nms.n31(), Nv.Wds.length(Ss.Down(d, x, to, top, ws, i, j))) == True{} : Bool})

def Ask(+w: Nt.Wd) -> Data:
  Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>

def move.one(+c: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +i: Nat, +j: Nat, +ws: Ws(), h: Ord(Goal{lo, last, x, to, top, e}, Row{1n+c, i, j, ws})) -> Ord(Goal{lo, last, x, to, top, e}, Row{c, 1n+i, 1n+j, Nt.Wds.set(ws, j, Lsl.Shift.word(x, to, top, Nt.Mem.get(ws, i)))}):
  ((+a, +b), ((+l, +ji), (m, (as, +dn)))) = h
  ((Equal.trans(Nat, Nat.add(c, 1n+i), 1n+Nat.add(c, i), top, K.add.succ(c, i), a), Equal.trans(Nat, Nat.add(c, 1n+j), 1n+Nat.add(c, j), last, K.add.succ(c, j), b)), ((K.le.succ(lo, j, l), ji), (m, (Sce.asks.move(c, ws, j, Lsl.Shift.word(x, to, top, Nt.Mem.get(ws, i)), 1n+i, ji, K.p2.snd(Ask(Nt.Mem.get(ws, i)), Ss.Asks(c, ws, 1n+i), as)), dn))))

def move.room(+c: Nat, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +i: Nat, +j: Nat, +ws: Ws(), +room: Sc.Room(q, top), h: Ord(Goal{lo, last, x, to, top, e}, Row{1n+c, i, j, ws})) -> Li.Le(1n+j, Q.times2(13n, q)):
  (_, +lq) = room
  ((+a, _), ((_, +ji), _)) = h
  K.le.trans(1n+j, 1n+i, Q.times2(13n, q), ji, K.le.trans(1n+i, top, Q.times2(13n, q), (%a : Li.Le(1n+i, _); K.le.right(c, i)), lq))

def moves(d: Nat, +r: Nat, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +i: Nat, +j: Nat, +ws: Ws(), +room: Sc.Room(q, top), +big: {Nm.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}, +h: Ord(Goal{lo, last, x, to, top, e}, Row{Nat.add(d, r), i, j, ws})) -> Moved(q, d, r, lo, last, x, to, top, e, i, j, ws):
  match d:
    case 0n:
      (h, big)
    case 1n+(+p):
      +w = Lsl.Shift.word(x, to, top, Nt.Mem.get(ws, i))
      +dn = Ss.Down(p, x, to, top, Nt.Wds.set(ws, j, w), 1n+i, 1n+j)
      %K.add.succ(p, i) : Gc.And(Ord(Goal{lo, last, x, to, top, e}, Row{r, _, 1n+Nat.add(p, j), dn}), {Nm.fits(Nms.n31(), Nv.Wds.length(dn)) == True{} : Bool})
      %K.add.succ(p, j) : Gc.And(Ord(Goal{lo, last, x, to, top, e}, Row{r, Nat.add(p, 1n+i), _, dn}), {Nm.fits(Nms.n31(), Nv.Wds.length(dn)) == True{} : Bool})
      moves(p, r, q, lo, last, x, to, top, e, 1n+i, 1n+j, Nt.Wds.set(ws, j, w), room,
        Ce.wds.set.fits31(ws, j, w, q, K.p2.fst({Nm.fits(Nms.n16(), q) == True{} : Bool}, Li.Le(top, Q.times2(13n, q)), room), move.room(Nat.add(p, r), q, lo, last, x, to, top, e, i, j, ws, room, h), big), move.one(Nat.add(p, r), lo, last, x, to, top, e, i, j, ws, h))

# The two locals
# --------------

def or.no(p: Bool, q1: Bool, q2: Bool, h: {Bool.and(p, Bool.or(q1, Bool.or(q2, False{}))) == False{} : Bool}) -> Gc.And({Bool.or(Bool.not(p), Bool.not(q1)) == True{} : Bool}, {Bool.or(Bool.not(p), Bool.not(q2)) == True{} : Bool}):
  match p q1 q2:
    case False{} _ _:
      ({==}, {==})
    case True{} False{} False{}:
      ({==}, {==})
    case True{} True{} _:
      K.ft(Gc.And({False{} == True{} : Bool}, {Bool.not(q2) == True{} : Bool}), h)
    case True{} False{} True{}:
      K.ft(Gc.And({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)

# two writes give u from s
def Put(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, a => Gc.And(Tm.Wr(s, 0, B.Local(fp, 0), x, a), Tm.Wr(a, 0, B.Local(fp, 1), y, u)))

def put.locals(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +u: Mm.Buffers, h: Put(s, fp, x, y, u)) -> {B.Slide.locals(s, fp, x, y) == Some{u} : Maybe<&2, Mm.Buffers>}:
  (+a, (+w1, w2)) = h
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(s, 0, B.Local(fp, 0), x), Some{a}, w1) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +n => Me.Write(n, 0, B.Local(fp, 1), y)) == Some{u} : Maybe<&2, Mm.Buffers>}
  w2

def put.same(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +u: Mm.Buffers, +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}, h: Put(s, fp, x, y, u)) -> Tm.Same(s, u, b):
  (+a, (w1, w2)) = h
  Tm.same.then(s, a, u, b, Tm.same.write(s, 0, B.Local(fp, 0), x, a, b, n, w1), Tm.same.write(a, 0, B.Local(fp, 1), y, u, b, n, w2))

def put.new(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +u: Mm.Buffers, +ne: {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, h: Put(s, fp, x, y, u)) -> K.P2(Tm.Holds(u, B.Local(fp, 0), x), Tm.Holds(u, B.Local(fp, 1), y)):
  (+a, (+w1, +w2)) = h
  (Tm.holds.other(a, u, B.Local(fp, 1), y, B.Local(fp, 0), x, w2, ne, Tm.holds.new(s, a, B.Local(fp, 0), x, w1)), Tm.holds.new(a, u, B.Local(fp, 1), y, w2))

def put.read(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +u: Mm.Buffers, h: Put(s, fp, x, y, u), +b: U32, +o: U32, c: {Bool.and(U32.is_eq(b, 0), Ts.Among(Writes(fp), o)) == False{} : Bool}) -> {Me.Read(u, b, o) == Me.Read(s, b, o) : Mu()}:
  (+a, (+w1, +w2)) = h
  +l0 = B.Local(fp, 0)
  +l1 = B.Local(fp, 1)
  +z = {or.no(U32.is_eq(b, 0), U32.is_eq(o, l0), U32.is_eq(o, l1), c) : Gc.And({W.Apart(0, l0, b, o) == True{} : Bool}, {W.Apart(0, l1, b, o) == True{} : Bool})}
  Equal.trans(Mu(), Me.Read(u, b, o), Me.Read(a, b, o), Me.Read(s, b, o), W.other(a, 0, l1, y, u, b, o, w2, K.p2.snd({W.Apart(0, l0, b, o) == True{} : Bool}, {W.Apart(0, l1, b, o) == True{} : Bool}, z)), W.other(s, 0, l0, x, a, b, o, w1, K.p2.fst({W.Apart(0, l0, b, o) == True{} : Bool}, {W.Apart(0, l1, b, o) == True{} : Bool}, z)))

def put.next(+s: Mm.Buffers, +a: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +w1: Tm.Wr(s, 0, B.Local(fp, 0), x, a), c: W.Can(a, 0, B.Local(fp, 1), y)) -> Hp.Ex(Mm.Buffers, u => Put(s, fp, x, y, u)):
  (+u, w2) = c
  (u, (a, (w1, w2)))

def put.first(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +y0: U32, +ne: {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, +r1: Tm.Holds(s, B.Local(fp, 1), y0), c: W.Can(s, 0, B.Local(fp, 0), x)) -> Hp.Ex(Mm.Buffers, u => Put(s, fp, x, y, u)):
  (+a, +w1) = c
  put.next(s, a, fp, x, y, w1, Tm.can(a, 0, B.Local(fp, 1), y, y0, Tm.holds.other(s, a, B.Local(fp, 0), x, B.Local(fp, 1), y0, w1, Q.eq.sym(B.Local(fp, 0), B.Local(fp, 1), False{}, ne), r1)))

def put(+s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +x0: U32, +y0: U32, +ne: {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, +r0: Tm.Holds(s, B.Local(fp, 0), x0), +r1: Tm.Holds(s, B.Local(fp, 1), y0)) -> Hp.Ex(Mm.Buffers, u => Put(s, fp, x, y, u)):
  put.first(s, fp, x, y, y0, ne, r1, Tm.can(s, 0, B.Local(fp, 0), x, x0, r0))

# The steps leave the arrays
# --------------------------

def Slide.m(s: B.Slide) -> Mm.Buffers:
  match s:
    case B.Slide{m, _, _}:
      m

def set.keeps(w: B.Two, +b: U32, +nb: {U32.is_eq(b, 1) == False{} : Bool}, +m: Mm.Buffers, +a: U32, +m2: Mm.Buffers, h: {B.Cell.set(m, a, w) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Tm.Same(m, m2, b):
  match w:
    case B.Two{+l, +hi}:
      Tm.same.puts(m, 1, O.Right(a, 2n), l, hi, m2, b, nb, h)

def set.done(m0: Maybe<&2, Mm.Buffers>, +b: U32, +m: Mm.Buffers, +x: U32, +y: U32, +r: B.Slide, k: @+m2: Mm.Buffers -> {m0 == Some{m2} : Maybe<&2, Mm.Buffers>} -> Tm.Same(m, m2, b), h: {Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(x, 8), U32.add(y, 8)}, m0) == Some{r} : Maybe<&2, B.Slide>}) -> Tm.Same(m, Slide.m(r), b):
  match m0:
    case None{}:
      K.none.some(B.Slide, Tm.Same(m, Slide.m(r), b), r, h)
    case Some{+m2}:
      %K.some.inj(B.Slide, B.Slide{m2, U32.add(x, 8), U32.add(y, 8)}, r, h) : Tm.Same(m, Slide.m(_), b)
      k(m2)({==})

def step.keeps(s: B.Slide, +b: U32, +nb: {U32.is_eq(b, 1) == False{} : Bool}, +to: U32, +top: U32, +r: B.Slide, h: {B.Slide.step(s, to, top) == Some{r} : Maybe<&2, B.Slide>}) -> Tm.Same(Slide.m(s), Slide.m(r), b):
  match s:
    case B.Slide{+m, +x, +y}:
      X.given(B.Two, B.Slide, Tm.Same(m, Slide.m(r), b), B.Cell.get(m, x), +w => Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(x, 8), U32.add(y, 8)}, B.Cell.set(m, y, B.Slide.moved(w, to, top, x, y))), r, h, +w => _ => g =>
        set.done(B.Cell.set(m, y, B.Slide.moved(w, to, top, x, y)), b, m, x, y, r, +m2 => e => set.keeps(B.Slide.moved(w, to, top, x, y), b, nb, m, y, m2, e), g))

def steps.if(z: Bool, k: Nat, +b: U32, +nb: {U32.is_eq(b, 1) == False{} : Bool}, +s: B.Slide, +to: U32, +top: U32, +r: B.Slide, h: {Bool.pick(Maybe<&2, B.Slide>, z, Maybe.bind(&2, B.Slide, B.Slide, B.Slide.step(s, to, top), +r1 => B.Slide.steps(k, r1, to, top)), Some{s}) == Some{r} : Maybe<&2, B.Slide>},
  ih: @+s1: B.Slide -> {B.Slide.steps(k, s1, to, top) == Some{r} : Maybe<&2, B.Slide>} -> Tm.Same(Slide.m(s1), Slide.m(r), b)) -> Tm.Same(Slide.m(s), Slide.m(r), b):
  match z:
    case True{}:
      X.given(B.Slide, B.Slide, Tm.Same(Slide.m(s), Slide.m(r), b), B.Slide.step(s, to, top), +r1 => B.Slide.steps(k, r1, to, top), r, h, +r1 => p => g => Tm.same.then(Slide.m(s), Slide.m(r1), Slide.m(r), b, step.keeps(s, b, nb, to, top, r1, p), ih(r1)(g)))
    case False{}:
      %K.some.inj(B.Slide, s, r, h) : Tm.Same(Slide.m(s), Slide.m(_), b)
      Tm.same.id(Slide.m(s), b)

def steps.keeps(k: Nat, +b: U32, +nb: {U32.is_eq(b, 1) == False{} : Bool}, +s: B.Slide, +to: U32, +top: U32, +r: B.Slide, h: {B.Slide.steps(k, s, to, top) == Some{r} : Maybe<&2, B.Slide>}) -> Tm.Same(Slide.m(s), Slide.m(r), b):
  match k:
    case 0n:
      %K.some.inj(B.Slide, s, r, h) : Tm.Same(Slide.m(s), Slide.m(_), b)
      Tm.same.id(Slide.m(s), b)
    case 1n+(+p):
      steps.if(B.Slide.more(s, top), p, b, nb, s, to, top, r, h, +s1 => g => steps.keeps(p, b, nb, s1, to, top, r, g))

# One turn, with all variables of the lane
# ----------------------------------------

def Vars(+ps: Vs(), +pc: U32, +fp: U32, +left: U32, +run: U32) -> Data:
  Gc.And(K.P2(K.P2(B.V(ps, Ma.Pc(), pc), B.V(ps, Ma.Fp(), fp)), K.P2(B.V(ps, Ma.Left(), left), K.P2(B.V(ps, G.On(), 1), Mt.Quiet(ps)))), Gc.And(B.V(ps, Ma.Run(), run), Sc.Size(ps)))

def Way(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +c: Nat, +zs: Vs(), +u: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Row, s2 => Gc.And(B.V(zs, Ma.Pc(), pc), Gc.And(In(n, q, g, pc, fp, u, s2), Li.Le(1n+Row.c(s2), c)))), Gc.And(B.V(zs, Ma.Pc(), U32.add(pc, 4)), End(n, q, g, fp, u)))

def Next(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +zs: Vs(), +u: Mm.Buffers) -> Type:
  Gc.And(Gc.And({Bs.Mask(Mt.Changed(), zs) == Bs.Mask(Mt.Changed(), ps) : Vs()}, Arrays(v, u)), Way(n, q, g, pc, fp, c, zs, u)) & Else(v, u, fp, Goal.lo(g), Goal.last(g))

def Nexts(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat) -> Type:
  Sigma<&1, &1, Vs(), +zs => Sigma<&1, &1, Mm.Buffers, +u => Sc.Runs(ps, v, zs, u) & Next(n, q, g, pc, fp, ps, v, c, zs, u)>>

# the cells of these rounds are some of those of the slide
def off.way(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +j: Nat, +k: Nat, +l: Li.Le(lo, j), +m: Li.Le(k, hi), h: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, Sp.Off(o, lo, hi)>) -> Sce.Way(b, o, Nat.double(j), Nat.double(k)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{K.le.trans(1n+U32.to_nat(o), Nat.double(lo), Nat.double(j), e, K.double.le(lo, j, l))}}
    case Inr{Inr{e}}:
      Inr{Inr{K.le.trans(Nat.double(k), Nat.double(hi), U32.to_nat(o), K.double.le(k, hi, m), e)}}

def way.of(r: Nat, +n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +zs: Vs(), +u: Mm.Buffers, +room: Sc.Room(q, top), +hp: B.V(zs, Ma.Pc(), Bool.pick(U32, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), pc, U32.add(pc, 4))),
  +mk: Gc.And(Mt.Marked(u, pc, 1), Highs(u, fp)), +good: Sp.Good(n, q, ws, u), +regs: Regs(u, fp, i, j, Goal{lo, last, x, to, top, e}), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{r, i, j, ws}), l: Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c))) -> Way(n, q, Goal{lo, last, x, to, top, e}, pc, fp, c, zs, u):
  match r room ord l:
    case 0n Tuple{+fq, +lq} Tuple{Tuple{+a, +b}, Tuple{_, Tuple{_, Tuple{_, +dn}}}} _:
      +ft = Sm.fit.in(top, q, fq, lq)
      +fi = {(%Equal.sym(Nat, i, top, a) : Sw.Fit(_); ft) : Sw.Fit(i)}
      +no = {Equal.trans(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), Nat.is_lt(i, top), False{}, Sw.low8.lt(i, top, fi, ft), Sm.lt.no(i, top, (%a : Li.Le(_, i); K.le.refl(i)))) : {U32.is_lt(Cd.Low8(i), Cd.Low8(top)) == False{} : Bool}}
      Inr{((%no : B.V(zs, Ma.Pc(), Bool.pick(U32, _, pc, U32.add(pc, 4))); hp), ((%dn : Sp.Good(n, q, _, u); good), (%a : Regs(u, fp, _, last, Goal{lo, last, x, to, top, e}); %b : Regs(u, fp, i, _, Goal{lo, last, x, to, top, e}); regs)))}
    case 1n+(+p) _ _ Inl{+z}:
      K.zero.succ(Way(n, q, Goal{lo, last, x, to, top, e}, pc, fp, c, zs, u), p, Equal.sym(Nat, 1n+p, 0n, z))
    case 1n+(+p) Tuple{+fq, +lq} Tuple{Tuple{+a, +b}, +more} Inr{+l1}:
      +ft = Sm.fit.in(top, q, fq, lq)
      +lt = {(%a : Li.Le(1n+i, _); K.le.right(p, i)) : Li.Le(1n+i, top)}
      +fi = Sm.fit.in(i, q, fq, K.le.trans(i, top, Q.times2(13n, q), K.le.trans(i, 1n+i, top, K.le.succ(i, i, K.le.refl(i)), lt), lq))
      +yes = {Equal.trans(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), Nat.is_lt(i, top), True{}, Sw.low8.lt(i, top, fi, ft), K.le.lt(i, top, lt)) : {U32.is_lt(Cd.Low8(i), Cd.Low8(top)) == True{} : Bool}}
      Inl{(Row{1n+p, i, j, ws}, ((%yes : B.V(zs, Ma.Pc(), Bool.pick(U32, _, pc, U32.add(pc, 4))); hp), ((mk, (good, (regs, ((a, b), more)))), l1)))}

# what holds after the turn, from the two halves of it
def Tight(+fp: U32) -> Data:
  Gc.And({Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, Gc.And({U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, Gc.And(Not(fp, U32.add(B.Local(fp, 0), 1)), Gc.And(Not(fp, U32.add(B.Local(fp, 1), 1)), Gc.And(Not(fp, 22), Not(fp, 24))))))

def held(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, e: {Me.Read(u, b, i) == Me.Read(v, b, i) : Mu()}, h: {Me.Read(v, b, i) == Some{x} : Mu()}) -> {Me.Read(u, b, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(u, b, i), Me.Read(v, b, i), Some{x}, e, h)

def there.held(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +e: {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Mu()}, h: Tn.There(v, i)) -> Tn.There(u, i):
  (+x, r) = h
  (x, held(v, u, 0, i, x, e, r))

def marked.held(+v: Mm.Buffers, +u: Mm.Buffers, +pc: U32, +e: Tm.Same(v, u, 3), h: Mt.Marked(v, pc, 1)) -> Mt.Marked(u, pc, 1):
  ((a, b), (c, d)) = h
  ((Sc.code.held(v, u, pc, 189, e, a), Sc.code.held(v, u, U32.add(pc, 1), 1, e, b)), (Sc.code.held(v, u, U32.add(pc, 2), 0, e, c), Sc.code.held(v, u, U32.add(pc, 3), 4, e, d)))

def else.of(+v: Mm.Buffers, +s: Mm.Buffers, +u: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +lo: Nat, +last: Nat, +j: Nat, +d: Nat, +l: Li.Le(lo, j), +m: Li.Le(Nat.add(d, j), last), f: Ss.Else(v, s, j, d), +p: Put(s, fp, x, y, u)) -> Else(v, u, fp, lo, last):
  +b => +o => out => ctl =>
    Equal.trans(Mu(), Me.Read(u, b, o), Me.Read(s, b, o), Me.Read(v, b, o), put.read(s, fp, x, y, u, p, b, o, ctl), f(b)(o)(Sce.out(b, o, j, d, off.way(b, o, lo, last, j, Nat.add(d, j), l, m, out))))

# a word of control that the turn does not write
def kept(+v: Mm.Buffers, +s: Mm.Buffers, +u: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +c0: Tm.Same(v, s, 0), +p: Put(s, fp, x, y, u), +o: U32, no: Not(fp, o)) -> {Me.Read(u, 0, o) == Me.Read(v, 0, o) : Mu()}:
  Equal.trans(Mu(), Me.Read(u, 0, o), Me.Read(s, 0, o), Me.Read(v, 0, o), put.read(s, fp, x, y, u, p, 0, o, no), Tm.same.read(v, s, 0, o, c0))

def in.next(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +zs: Vs(), +u: Mm.Buffers, +r: Nat, +i: Nat, +j: Nat, +ws: Ws(), +s: Mm.Buffers, +room: Sc.Room(q, top), tight: Tight(fp), els: Else(v, u, fp, lo, last), +ar: Arrays(v, u), +c3: Tm.Same(v, u, 3), +c0: Tm.Same(v, s, 0), +p: Put(s, fp, Cd.Low8(i), Cd.Low8(j), u), +mk: Mt.Marked(v, pc, 1), hs: Highs(v, fp), old: K.P2({Me.Read(v, 0, 22) == Some{Cd.Low8(to)} : Mu()}, {Me.Read(v, 0, 24) == Some{Cd.Low8(top)} : Mu()}),
  +good: Sp.Good(n, q, ws, u), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{r, i, j, ws}), +l: Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)), +hp: B.V(zs, Ma.Pc(), Bool.pick(U32, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), pc, U32.add(pc, 4))), +mask: {Bs.Mask(Mt.Changed(), zs) == Bs.Mask(Mt.Changed(), ps) : Vs()}) ->
  Next(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c, zs, u):
  (_, (+ne, (+n1, (+n2, (+n3, +n4))))) = tight
  (+h1, +h2) = hs
  (+o1, +o2) = old
  +px = Cd.Low8(i)
  +py = Cd.Low8(j)
  (((mask, ar), way.of(r, n, q, lo, last, x, to, top, e, pc, fp, c, i, j, ws, zs, u, room, hp,
      (marked.held(v, u, pc, c3, mk), (there.held(v, u, U32.add(B.Local(fp, 0), 1), kept(v, s, u, fp, px, py, c0, p, U32.add(B.Local(fp, 0), 1), n1), h1), there.held(v, u, U32.add(B.Local(fp, 1), 1), kept(v, s, u, fp, px, py, c0, p, U32.add(B.Local(fp, 1), 1), n2), h2))),
      good, (put.new(s, fp, px, py, u, ne, p), (held(v, u, 0, 22, Cd.Low8(to), kept(v, s, u, fp, px, py, c0, p, 22, n3), o1), held(v, u, 0, 24, Cd.Low8(top), kept(v, s, u, fp, px, py, c0, p, 24, n4), o2))), ord, l)), els)

def Rounds(+q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +r: Nat) -> Data:
  Gc.And(Moved(q, Nat.min(8n, c), r, lo, last, x, to, top, e, i, j, ws), Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)))

def rounds(+q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +room: Sc.Room(q, top), +big: {Nm.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}, +ord: Ord(Goal{lo, last, x, to, top, e}, Row{c, i, j, ws}), h: Less(8n, c)) -> Hp.Ex(Nat, r => Rounds(q, lo, last, x, to, top, e, c, i, j, ws, r)):
  (+r, (+er, +l)) = h
  (r, (moves(Nat.min(8n, c), r, q, lo, last, x, to, top, e, i, j, ws, room, big, (%er : Ord(Goal{lo, last, x, to, top, e}, Row{_, i, j, ws}); ord)), l))

def below(+r: Nat, +d: Nat, +j: Nat, +last: Nat, e: {Nat.add(r, Nat.add(d, j)) == last : Nat}) -> Li.Le(Nat.add(d, j), last):
  %e : Li.Le(Nat.add(d, j), _)
  K.le.right(r, Nat.add(d, j))

def Ran(+ps: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +pc1: U32) -> Data:
  Sigma<&2, &2, Vs(), zs => K.P2(K.P2(Mt.Does(G.Group.turn(), ps, v, zs, u), B.V(zs, Ma.Pc(), pc1)), {Bs.Mask(Mt.Changed(), zs) == Bs.Mask(Mt.Changed(), ps) : Vs()})>

def next.cut(+ps: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +left: U32, +run: U32, +pc1: U32, h: Sigma<&2, &2, Bs.Vs(), +ws => K.P2(K.P2(Mt.Does(G.Group.turn(), ps, v, ws, u), B.V(ws, Ma.Pc(), pc1)), K.P2({Bs.Mask(Mt.Changed(), ws) == Bs.Mask(Mt.Changed(), ps) : Bs.Vs()}, K.P2(B.V(ws, Ma.Left(), Mt.Left.next(left)), B.V(ws, Ma.Run(), Mt.Run.next(run, left)))))>) -> Ran(ps, v, u, pc1):
  (+zs, (a, (m, _))) = h
  (zs, (a, m))

def ord.last(+r: Nat, +i: Nat, +j: Nat, +ws: Ws(), +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), h: Ord(Goal{lo, last, x, to, top, e}, Row{r, i, j, ws})) -> {Nat.add(r, j) == last : Nat}:
  ((_, b), _) = h
  b

# after the d rounds: r are left
def next.ran(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +d: Nat, +s: Mm.Buffers, +u: Mm.Buffers, +r: Nat, +room: Sc.Room(q, top), +tight: Tight(fp), +mk: Mt.Marked(v, pc, 1), +hs: Highs(v, fp), +size: {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +regs: Regs(v, fp, i, j, Goal{lo, last, x, to, top, e}), +l: Li.Le(lo, j), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{r, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, ws, i, j)}), +big: {Nm.fits(Nms.n31(), Nv.Wds.length(Ss.Down(d, x, to, top, ws, i, j))) == True{} : Bool}, +alt: Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)),
  +steps: {B.Slide.steps(8n, B.Slide{v, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{s, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j))}} : Maybe<&2, B.Slide>}, +cells: Ss.Cells(n, Ss.Down(d, x, to, top, ws, i, j), s), els: Ss.Else(v, s, j, d), +p: Put(s, fp, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j)), u),
  ran: Ran(ps, v, u, Bool.pick(U32, U32.is_lt(Cd.Low8(Nat.add(d, i)), Cd.Low8(top)), pc, U32.add(pc, 4)))) -> Nexts(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c):
  (+zs, ((+does, +hp), +mask)) = ran
  +px = Cd.Low8(Nat.add(d, i))
  +py = Cd.Low8(Nat.add(d, j))
  +a = {B.Slide{v, Cd.Low8(i), Cd.Low8(j)} : B.Slide}
  +z = {B.Slide{s, px, py} : B.Slide}
  (zs, (u, (does,
    in.next(n, q, lo, last, x, to, top, e, pc, fp, ps, v, c, zs, u, r, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, ws, i, j), s, room, tight,
      else.of(v, s, u, fp, px, py, lo, last, j, d, l, below(r, d, j, last, ord.last(r, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, ws, i, j), lo, last, x, to, top, e, ord)), els, p),
      Tm.same.then(v, s, u, 2, steps.keeps(8n, 2, {==}, a, Cd.Low8(to), Cd.Low8(top), z, steps), put.same(s, fp, px, py, u, 2, {==}, p)),
      Tm.same.then(v, s, u, 3, steps.keeps(8n, 3, {==}, a, Cd.Low8(to), Cd.Low8(top), z, steps), put.same(s, fp, px, py, u, 3, {==}, p)),
      steps.keeps(8n, 0, {==}, a, Cd.Low8(to), Cd.Low8(top), z, steps), p, mk, hs, K.p2.snd(K.P2({Me.Read(v, 0, B.Local(fp, 0)) == Some{Cd.Low8(i)} : Mu()}, {Me.Read(v, 0, B.Local(fp, 1)) == Some{Cd.Low8(j)} : Mu()}), K.P2({Me.Read(v, 0, 22) == Some{Cd.Low8(to)} : Mu()}, {Me.Read(v, 0, 24) == Some{Cd.Low8(top)} : Mu()}), regs),
      (Tm.words.same(Ss.Down(d, x, to, top, ws, i, j), n, s, u, 0n, put.same(s, fp, px, py, u, 1, {==}, p), cells), (Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Pu.sizes(G.Group.turn(), 1, 0, 0, ps, v, zs, u, does), size), big)), ord, alt, hp, mask))))

def next.put(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +d: Nat, +s: Mm.Buffers, +r: Nat, +left: U32, +run: U32, +room: Sc.Room(q, top), +tight: Tight(fp), +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, vars: Vars(ps, pc, fp, left, run), +mk: Mt.Marked(v, pc, 1), +hs: Highs(v, fp), +size: {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +regs: Regs(v, fp, i, j, Goal{lo, last, x, to, top, e}), +l: Li.Le(lo, j), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{r, Nat.add(d, i), Nat.add(d, j), Ss.Down(d, x, to, top, ws, i, j)}), +big: {Nm.fits(Nms.n31(), Nv.Wds.length(Ss.Down(d, x, to, top, ws, i, j))) == True{} : Bool}, +alt: Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)),
  +steps: {B.Slide.steps(8n, B.Slide{v, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{s, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j))}} : Maybe<&2, B.Slide>}, +cells: Ss.Cells(n, Ss.Down(d, x, to, top, ws, i, j), s), els: Ss.Else(v, s, j, d), h1: Tn.There(v, U32.add(B.Local(fp, 0), 1)), h2: Tn.There(v, U32.add(B.Local(fp, 1), 1)), p: Hp.Ex(Mm.Buffers, u => Put(s, fp, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j)), u))) -> Nexts(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c):
  (+vs1, (+runs, +sz)) = vars
  (+x1, +hx) = h1
  (+y1, +hy) = h2
  (+u, +p1) = p
  next.ran(n, q, lo, last, x, to, top, e, pc, fp, ps, v, c, i, j, ws, d, s, u, r, room, tight, mk, hs, size, regs, l, ord, big, alt, steps, cells, els, p1,
    next.cut(ps, v, u, left, run, Bool.pick(U32, U32.is_lt(Cd.Low8(Nat.add(d, i)), Cd.Low8(top)), pc, U32.add(pc, 4)),
      Ms.slide.next()(ps)(v)(u)(s)(fp)(pc)(left)(run)(Cd.Low8(i))(x1)(Cd.Low8(j))(y1)(Cd.Low8(Nat.add(d, i)))(Cd.Low8(Nat.add(d, j)))(Cd.Low8(to))(Cd.Low8(top))(free)(regs)((hx, hy))(mk)(vs1)(runs)(sz)(steps)(put.locals(s, fp, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j)), u, p1))))

def next.done(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +left: U32, +run: U32, +d: Nat, +room: Sc.Room(q, top), +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, +ne: {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, +tight: Tight(fp), +vars: Vars(ps, pc, fp, left, run), +mk: Mt.Marked(v, pc, 1), +h1: Tn.There(v, U32.add(B.Local(fp, 0), 1)), +h2: Tn.There(v, U32.add(B.Local(fp, 1), 1)), +size: {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +l0: {Me.Read(v, 0, B.Local(fp, 0)) == Some{Cd.Low8(i)} : Mu()}, +l1: {Me.Read(v, 0, B.Local(fp, 1)) == Some{Cd.Low8(j)} : Mu()}, +old: K.P2({Me.Read(v, 0, 22) == Some{Cd.Low8(to)} : Mu()}, {Me.Read(v, 0, 24) == Some{Cd.Low8(top)} : Mu()}), +l: Li.Le(lo, j), +ex: {Nat.sub(i, j) == x : Nat},
  rs: Hp.Ex(Nat, r => Gc.And(Moved(q, d, r, lo, last, x, to, top, e, i, j, ws), Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)))), h: Sm.End(n, 8n, d, ws, v, i, j, to, top)) -> Nexts(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c):
  (+r, ((+ord, +big), +alt)) = rs
  (+s, (+steps, (+cells, els))) = h
  +c0 = steps.keeps(8n, 0, {==}, B.Slide{v, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top), B.Slide{s, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j))}, steps)
  next.put(n, q, lo, last, x, to, top, e, pc, fp, ps, v, c, i, j, ws, d, s, r, left, run, room, tight, free, vars, mk, (h1, h2), size, ((l0, l1), old), l, ord, big, alt, steps, (%ex : Ss.Cells(n, Ss.Down(d, _, to, top, ws, i, j), s); cells), els, h1, h2,
    put(s, fp, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j)), Cd.Low8(i), Cd.Low8(j), ne, Tm.holds.same(v, s, B.Local(fp, 0), Cd.Low8(i), c0, l0), Tm.holds.same(v, s, B.Local(fp, 1), Cd.Low8(j), c0, l1)))

def tight.two(+fp: U32, h: Tight(fp)) -> Gc.And({Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}):
  (a, (b, _)) = h
  (a, b)

def next.in(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +i: Nat, +j: Nat, +ws: Ws(), +left: U32, +run: U32, +room: Sc.Room(q, top), +fq: {Nm.fits(Nms.n16(), q) == True{} : Bool}, +lq: Li.Le(top, Q.times2(13n, q)), +tight: Tight(fp), two: Gc.And({Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, {U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}), +vars: Vars(ps, pc, fp, left, run), mh: Gc.And(Mt.Marked(v, pc, 1), Highs(v, fp)), good: Sp.Good(n, q, ws, v), regs: Regs(v, fp, i, j, Goal{lo, last, x, to, top, e}), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{c, i, j, ws}), ord2: Ord(Goal{lo, last, x, to, top, e}, Row{c, i, j, ws})) -> Nexts(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c):
  (+free, +ne) = two
  (+mk, (+h1, +h2)) = mh
  (+cells, (+size, +big)) = good
  ((+l0, +l1), +old) = regs
  ((+a, _), ((+l, +ji), ((+ex, (+most, +low)), (+asks, _)))) = ord2
  next.done(n, q, lo, last, x, to, top, e, pc, fp, ps, v, c, i, j, ws, left, run, Nat.min(8n, c), room, free, ne, tight, vars, mk, h1, h2, size, l0, l1, old, l, ex, rounds(q, lo, last, x, to, top, e, c, i, j, ws, room, big, ord, less(7n, c)),
    Sm.means()(n)(8n)(c)(q)(ws)(v)(i)(j)(to)(top)(cells)((size, (fq, (lq, big))))(a)(ji)((%Equal.sym(Nat, Nat.sub(i, j), x, ex) : Li.Le(_, to); most))(low)(asks))

def nexts(+n: Lr.Nums, +q: Nat, g: Goal, +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, s: Row, +left: U32, +run: U32, room: Sc.Room(q, Goal.top(g)), +tight: Tight(fp), +vars: Vars(ps, pc, fp, left, run), h: In(n, q, g, pc, fp, v, s)) -> Nexts(n, q, g, pc, fp, ps, v, Row.c(s)):
  match g s room h:
    case Goal{+lo, +last, +x, +to, +top, +e} Row{+c, +i, +j, +ws} Tuple{+fq, +lq} Tuple{+mh, Tuple{+good, Tuple{+regs, +ord}}}:
      next.in(n, q, lo, last, x, to, top, e, pc, fp, ps, v, c, i, j, ws, left, run, (fq, lq), fq, lq, tight, tight.two(fp, tight), vars, mh, good, regs, ord, ord)
