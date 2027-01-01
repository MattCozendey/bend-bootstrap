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
def Tight(+fp: U32) -> Data:
  Gc.And({Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, Gc.And({U32.is_eq(B.Local(fp, 0), B.Local(fp, 1)) == False{} : Bool}, Gc.And(Not(fp, U32.add(B.Local(fp, 0), 1)), Gc.And(Not(fp, U32.add(B.Local(fp, 1), 1)), Gc.And(Not(fp, 22), Gc.And(Not(fp, 24), Not(fp, 0)))))))

def Fit(+two: Nat, +fp: U32) -> Data:
  Gc.And(Tight(fp), Sc.Stay.all(Words(fp), two))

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

# the arrays, the code and the status stay
def Held(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Tm.Same(v, u, 2), Gc.And(Tm.Same(v, u, 3), {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Mu()}))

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
  Gc.And(Gc.And({Bs.Mask(Mt.Changed(), zs) == Bs.Mask(Mt.Changed(), ps) : Vs()}, Held(v, u)), Way(n, q, g, pc, fp, c, zs, u)) & Else(v, u, fp, Goal.lo(g), Goal.last(g))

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

def in.next(+n: Lr.Nums, +q: Nat, +lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ws(), +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +c: Nat, +zs: Vs(), +u: Mm.Buffers, +r: Nat, +i: Nat, +j: Nat, +ws: Ws(), +s: Mm.Buffers, +room: Sc.Room(q, top), tight: Tight(fp), els: Else(v, u, fp, lo, last), +ar: Tm.Same(v, u, 2), +c3: Tm.Same(v, u, 3), +c0: Tm.Same(v, s, 0), +p: Put(s, fp, Cd.Low8(i), Cd.Low8(j), u), +mk: Mt.Marked(v, pc, 1), hs: Highs(v, fp), old: K.P2({Me.Read(v, 0, 22) == Some{Cd.Low8(to)} : Mu()}, {Me.Read(v, 0, 24) == Some{Cd.Low8(top)} : Mu()}),
  +good: Sp.Good(n, q, ws, u), +ord: Ord(Goal{lo, last, x, to, top, e}, Row{r, i, j, ws}), +l: Gc.Alt({r == 0n : Nat}, Li.Le(1n+r, c)), +hp: B.V(zs, Ma.Pc(), Bool.pick(U32, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), pc, U32.add(pc, 4))), +mask: {Bs.Mask(Mt.Changed(), zs) == Bs.Mask(Mt.Changed(), ps) : Vs()}) ->
  Next(n, q, Goal{lo, last, x, to, top, e}, pc, fp, ps, v, c, zs, u):
  (_, (+ne, (+n1, (+n2, (+n3, (+n4, +n5)))))) = tight
  (+h1, +h2) = hs
  (+o1, +o2) = old
  +px = Cd.Low8(i)
  +py = Cd.Low8(j)
  (((mask, (ar, (c3, kept(v, s, u, fp, px, py, c0, p, 0, n5)))), way.of(r, n, q, lo, last, x, to, top, e, pc, fp, c, i, j, ws, zs, u, room, hp,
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

# Any turn with a mark
# --------------------

def Turned(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +s: Row, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And(After(n, g, d, s, d1, u), Held(v, u)) & Else(v, u, Sc.Cpu.fp(d), Goal.lo(g), Goal.last(g))

def land.way(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +s: Row, +d1: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +room: Sc.Room(q, Goal.top(g)), +z: S.Control.is(u, 0, 0), +c: S.Vars.cpu(ws, d1), f: Sc.Fixed(Sc.Full(ws, ys, m), fp, alt, sp, acc), w: Way(n, q, g, pc, fp, Row.c(s), Sc.Full(ws, ys, m), u)) -> After(n, g, S.Cpu{pc, fp, alt, sp, acc}, s, d1, u):
  match f w:
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}} Inl{Tuple{+s2, Tuple{hp, Tuple{i, l}}}}:
      Inl{(Sc.cpu.is(d1, ws, ys, m, pc, fp, alt, sp, acc, c, hp, f1, f2, f3, f4), (s2, ((q, (room, (z, i))), l)))}
    case Tuple{+f1, Tuple{+f2, Tuple{+f3, +f4}}} Inr{Tuple{hp, e}}:
      Inr{(Sc.cpu.is(d1, ws, ys, m, U32.add(pc, 4), fp, alt, sp, acc, c, hp, f1, f2, f3, f4), (q, (room, (z, e))))}

def land.at(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ps: Vs(), +v: Mm.Buffers, +s: Row, +d1: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +room: Sc.Room(q, Goal.top(g)), +z: S.Control.is(v, 0, 0), +c: S.Vars.cpu(ws, d1), +f: Sc.Fixed(ps, fp, alt, sp, acc), h: Next(n, q, g, pc, fp, ps, v, Row.c(s), Sc.Full(ws, ys, m), u)) -> Turned(n, g, S.Cpu{pc, fp, alt, sp, acc}, s, v, d1, u):
  (((+mask, (+ar, (+c3, +c0))), +way), els) = h
  ((land.way(n, q, g, pc, fp, alt, sp, acc, s, d1, ws, ys, m, u, room, Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, c0, z), c, Sc.fixed(ps, Sc.Full(ws, ys, m), fp, alt, sp, acc, mask, f), way), (ar, (c3, c0))), els)

def land(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ps: Vs(), +v: Mm.Buffers, +s: Row, +d1: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +room: Sc.Room(q, Goal.top(g)), +z: S.Control.is(v, 0, 0), +c: S.Vars.cpu(ws, d1), +f: Sc.Fixed(ps, fp, alt, sp, acc), +r: Sc.Runs(ps, v, Sc.Full(ws, ys, m), u), h: Nexts(n, q, g, pc, fp, ps, v, Row.c(s))) -> Turned(n, g, S.Cpu{pc, fp, alt, sp, acc}, s, v, d1, u):
  (+zs, (+u2, (+does, nx))) = h
  +same = Sc.ends(ps, v, zs, u2, Sc.Full(ws, ys, m), u, does, r)
  land.at(n, q, g, pc, fp, alt, sp, acc, ps, v, s, d1, ws, ys, m, u, room, z, c, f,
    (%Equal.cong(Me.St, Vs(), s => C.St.vs(s), Me.St{zs, u2}, Me.St{Sc.Full(ws, ys, m), u}, same) : Next(n, q, g, pc, fp, ps, v, Row.c(s), _, u);
     %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{zs, u2}, Me.St{Sc.Full(ws, ys, m), u}, same) : Next(n, q, g, pc, fp, ps, v, Row.c(s), zs, _); nx))

def Lefts(+ps: Vs(), +pc: U32, +fp: U32) -> Data:
  Hp.Ex(U32, left => Hp.Ex(U32, run => Vars(ps, pc, fp, left, run)))

# the variables of the lane, as marked_slide.bend wants them
def lefts(+ps: Vs(), +pc: U32, +fp: U32, +vp: B.V(ps, Ma.Pc(), pc), +vf: B.V(ps, Ma.Fp(), fp), +on: B.V(ps, G.On(), 1), +goes: B.V(ps, G.Goes(), 0), +again: B.V(ps, G.Again(), 0), +size: Sc.Size(ps), l: Bs.Some.at(ps, Ma.Left(), 0), r: Bs.Some.at(ps, Ma.Run(), 0)) -> Lefts(ps, pc, fp):
  (+a, +ha) = l
  (+b, +hb) = r
  (a, (b, (((vp, vf), (ha, (on, (goes, again)))), (hb, size))))

def nexts.some(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +ps: Vs(), +v: Mm.Buffers, +s: Row, +room: Sc.Room(q, Goal.top(g)), +tight: Tight(fp), +i: In(n, q, g, pc, fp, v, s), h: Lefts(ps, pc, fp)) -> Nexts(n, q, g, pc, fp, ps, v, Row.c(s)):
  (+left, (+run, +vars)) = h
  nexts(n, q, g, pc, fp, ps, v, s, left, run, room, tight, vars, i)

def turn.any(+n: Lr.Nums, +two: Nat, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Row, +d1: S.Cpu, +vs: Vs(), +xs: Vs(), +ws: Vs(), +ys: Vs(), +u: Mm.Buffers, +room: Sc.Room(q, Goal.top(g)), +z: S.Control.is(v, 0, 0), +tight: Tight(fp), +i: In(n, q, g, pc, fp, v, s), +full: Gt.Full(vs), +cv: S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), +c: S.Vars.cpu(ws, d1),
  +own: Gc.And(N.More.has(xs, G.On(), 1), Gc.And(N.More.has(xs, G.Rel(), Sc.Rel(two)), Gc.And(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0)))), r: Sc.Any(Gt.Lane.vars(ws, ys), u, R.Run(G.Group.turn(), 0, 0, Gt.Lane.vars(Gt.Lane.vars(vs, xs), Sc.All()), v))) -> Turned(n, g, S.Cpu{pc, fp, alt, sp, acc}, s, v, d1, u):
  (+c1, (+c2, (+c3, (+c4, +c5)))) = cv
  (+on, (_, (+goes, +again))) = own
  (+m, +run) = r
  +ps = Gt.Lane.vars(Gt.Lane.vars(vs, xs), Sc.All())
  +sz = Sc.size(Gt.Lane.vars(vs, xs))
  land(n, q, g, pc, fp, alt, sp, acc, ps, v, s, d1, ws, ys, m, u, room, z, c, (Sc.up(vs, xs, Sc.All(), Ma.Fp(), fp, c2), (Sc.up(vs, xs, Sc.All(), Ma.Alt(), alt, c3), (Sc.up(vs, xs, Sc.All(), Ma.Sp(), sp, c4), Sc.up(vs, xs, Sc.All(), Ma.Acc(), acc, c5)))), run,
    nexts.some(n, q, g, pc, fp, ps, v, s, room, tight, i, lefts(ps, pc, fp, Sc.up(vs, xs, Sc.All(), Ma.Pc(), pc, c1), Sc.up(vs, xs, Sc.All(), Ma.Fp(), fp, c2), Sc.more(vs, xs, G.On(), 1, full, {==}, on), Sc.more(vs, xs, G.Goes(), 0, full, {==}, goes), Sc.more(vs, xs, G.Again(), 0, full, {==}, again), sz,
      Bs.var.at(U32.to_nat(Ma.Left()), ps, Ma.Left(), {==}, {==}, sz), Bs.var.at(U32.to_nat(Ma.Run()), ps, Ma.Run(), {==}, {==}, sz))))

def turn.open(+n: Lr.Nums, +two: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Row, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +d1: S.Cpu, fit: Fit(two, fp), h: At(n, g, S.Cpu{pc, fp, alt, sp, acc}, v, s), fr: Sc.From(vs, S.Cpu{pc, fp, alt, sp, acc}), b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1)) -> Turned(n, g, S.Cpu{pc, fp, alt, sp, acc}, s, v, d1, u):
  (+tight, _) = fit
  (+q, (+room, (+z, +i))) = h
  (+full, +cv) = fr
  (+xs, (+ys, (_, (+own, (_, +run))))) = b
  turn.any(n, two, q, g, pc, fp, alt, sp, acc, v, s, d1, vs, xs, ws, ys, u, room, z, tight, i, full, cv, c, own, Sc.any(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, xs), Sc.All(), v, Gt.Lane.vars(ws, ys), u, run))

# FACT turn: any turn with a mark goes on in the slide or to the end of it, and changes only what Rt.slide may write
def turn(+n: Lr.Nums, +two: Nat, +g: Goal, d: S.Cpu, +v: Mm.Buffers, +s: Row, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +d1: S.Cpu, fit: Fit(two, Sc.Cpu.fp(d)), h: At(n, g, d, v, s), fr: Sc.From(vs, d), b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1)) -> Turned(n, g, d, s, v, d1, u):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      turn.open(n, two, g, pc, fp, alt, sp, acc, v, s, vs, ws, u, d1, fit, h, fr, b, c)

# There is such a turn
# --------------------

def goes.next(+n: Lr.Nums, +two: Nat, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +v: Mm.Buffers, +c: Nat, +vs: Vs(), +full: Gt.Full(vs), +z: S.Control.is(v, 0, 0), +hp: S.Vars.has(vs, Ma.Pc(), pc), +mk: {Me.Read(v, 3, pc) == Some{189} : Mu()}, h: Nexts(n, q, g, pc, fp, Gt.Lane.vars(vs, Sc.Owns(two)), v, c)) -> Sc.Went(two, vs, v):
  (+zs, (+u, (+does, (((+mask, _), _), _)))) = h
  Sc.goes.cut(two, vs, v, full, pc, z, hp, mk, zs, u, does, Sc.cut(28n, zs, K.le.trans(28n, 87n, List.length(&2, U32, zs), {==}, K.lt.le(U32.to_nat(G.Vars()), List.length(&2, U32, zs), Mt.same.size(Mt.Changed(), Gt.Lane.vars(vs, Sc.Owns(two)), zs, mask, Sc.owns.size(two, vs, full))))))

def mark.of(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Row, h: In(n, q, g, pc, fp, v, s)) -> {Me.Read(v, 3, pc) == Some{189} : Mu()}:
  ((((a, _), _), _), _) = h
  a

def goes.open(+n: Lr.Nums, +two: Nat, +g: Goal, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Row, +vs: Vs(), fit: Fit(two, fp), h: At(n, g, S.Cpu{pc, fp, alt, sp, acc}, v, s), fr: Sc.From(vs, S.Cpu{pc, fp, alt, sp, acc})) -> Sc.Went(two, vs, v):
  (+tight, _) = fit
  (+q, (+room, (+z, +i))) = h
  (+full, (+c1, (+c2, _))) = fr
  +ps = Gt.Lane.vars(vs, Sc.Owns(two))
  +sz = Sc.owns.size(two, vs, full)
  goes.next(n, two, q, g, pc, fp, v, Row.c(s), vs, full, z, c1, mark.of(n, q, g, pc, fp, v, s, i),
    nexts.some(n, q, g, pc, fp, ps, v, s, room, tight, i, lefts(ps, pc, fp, Gt.at.app(vs, Sc.Owns(two), Ma.Pc(), 0, pc, c1), Gt.at.app(vs, Sc.Owns(two), Ma.Fp(), 0, fp, c2), Gt.own(vs, Sc.Owns(two), G.On(), 1, full, {==}, {==}), Gt.own(vs, Sc.Owns(two), G.Goes(), 0, full, {==}, {==}), Gt.own(vs, Sc.Owns(two), G.Again(), 0, full, {==}, {==}), sz,
      Bs.var.at(U32.to_nat(Ma.Left()), ps, Ma.Left(), {==}, {==}, sz), Bs.var.at(U32.to_nat(Ma.Run()), ps, Ma.Run(), {==}, {==}, sz))))

def goes(+n: Lr.Nums, +two: Nat, +g: Goal, d: S.Cpu, +v: Mm.Buffers, +s: Row, +vs: Vs(), fit: Fit(two, Sc.Cpu.fp(d)), h: At(n, g, d, v, s), fr: Sc.From(vs, d)) -> Sc.Went(two, vs, v):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      goes.open(n, two, g, pc, fp, alt, sp, acc, v, s, vs, fit, h, fr)

# The end of a dispatch between two turns
# ---------------------------------------

def good.long(+n: Lr.Nums, +q: Nat, +ws: Ws(), +v: Mm.Buffers, +w: Mm.Buffers, +q2: Nat, +long: N.Longer(v, w, 1), +z: {W.Size(w, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Mu()}, h: Sp.Good(n, q, ws, v)) -> Sp.Good(n, q2, ws, w):
  (a, (_, big)) = h
  (Sc.words.long(ws, n, v, w, 0n, long, a), (z, big))

def regs.held(+v: Mm.Buffers, +w: Mm.Buffers, +fp: U32, +i: Nat, +j: Nat, +g: Goal, all: Sc.Kept.all(Words(fp), v, w), h: Regs(v, fp, i, j, g)) -> Regs(w, fp, i, j, g):
  (a, (b, (c, (_, (d, _))))) = all
  ((l0, l1), (o1, o2)) = h
  ((Sc.held(v, w, B.Local(fp, 0), Cd.Low8(i), c, l0), Sc.held(v, w, B.Local(fp, 1), Cd.Low8(j), d, l1)), (Sc.held(v, w, 22, Cd.Low8(Goal.to(g)), a, o1), Sc.held(v, w, 24, Cd.Low8(Goal.top(g)), b, o2)))

def highs.held(+v: Mm.Buffers, +w: Mm.Buffers, +fp: U32, all: Sc.Kept.all(Words(fp), v, w), h: Highs(v, fp)) -> Highs(w, fp):
  (_, (_, (_, (a, (_, (b, _)))))) = all
  (r1, r2) = h
  (Sc.there.held(v, w, U32.add(B.Local(fp, 0), 1), a, r1), Sc.there.held(v, w, U32.add(B.Local(fp, 1), 1), b, r2))

def size.of(+n: Lr.Nums, +q: Nat, +ws: Ws(), +v: Mm.Buffers, h: Sp.Good(n, q, ws, v)) -> {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}:
  (_, (a, _)) = h
  a

def Kept.host(+two: Nat, +fp: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(w, 0, 0), Gc.And(Sc.Kept.all(Words(fp), v, w), Gc.And(N.Longer(v, w, 1), Tm.Same(v, w, 3))))

def kept.host(+two: Nat, +fp: U32, +v: Mm.Buffers, +w: Mm.Buffers, fit: Fit(two, fp), b: N.Break.puts(v, w, two)) -> Kept.host(two, fp, v, w):
  (_, stay) = fit
  ((z, (+low, (_, (_, (_, (+high, (_, (_, (long, (_, c3)))))))))), _) = b
  (z, (Sc.kept.all(Words(fp), two, v, w, low, high, stay), (long, c3)))

def host.new(+n: Lr.Nums, +two: Nat, +q: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +s: Row, k: Kept.host(two, Sc.Cpu.fp(d), v, w), i: In(n, q, g, Cpu.pc(d), Sc.Cpu.fp(d), v, s), r: Sc.Roomy(w, Goal.top(g))) -> At(n, g, d, w, s):
  (z, (+all, (+long, +c3))) = k
  ((mk, hs), (good, (regs, ord))) = i
  (+q2, (room, size)) = r
  (q2, (room, (z, ((marked.held(v, w, Cpu.pc(d), c3, mk), highs.held(v, w, Sc.Cpu.fp(d), all, hs)), (good.long(n, q, Row.ws(s), v, w, q2, long, size, good), (regs.held(v, w, Sc.Cpu.fp(d), Row.i(s), Row.j(s), g, all, regs), ord))))))

def in.size(+n: Lr.Nums, +q: Nat, +g: Goal, +pc: U32, +fp: U32, +v: Mm.Buffers, +s: Row, h: In(n, q, g, pc, fp, v, s)) -> {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}:
  (_, (good, _)) = h
  size.of(n, q, Row.ws(s), v, good)

# FACT host: the lane is where it was, with the same work left
def host(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +s: Row, fit: Fit(two, Sc.Cpu.fp(d)), h: At(n, g, d, v, s), b: N.Break.puts(v, w, two), gr: Sc.Grown(v, w)) -> At(n, g, d, w, s):
  (+q, (+room, (_, +i))) = h
  host.new(n, two, q, g, d, v, w, s, kept.host(two, Sc.Cpu.fp(d), v, w, fit, b), i, Sc.room.more(q, Goal.top(g), v, w, room, in.size(n, q, g, Cpu.pc(d), Sc.Cpu.fp(d), v, s, i), gr))

def over.new(+n: Lr.Nums, +two: Nat, +q: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, k: Kept.host(two, Sc.Cpu.fp(d), v, w), i: End(n, q, g, Sc.Cpu.fp(d), v), r: Sc.Roomy(w, Goal.top(g))) -> Over(n, g, d, w):
  (z, (+all, (+long, _))) = k
  (good, regs) = i
  (+q2, (room, size)) = r
  (q2, (room, (z, (good.long(n, q, Goal.e(g), v, w, q2, long, size, good), regs.held(v, w, Sc.Cpu.fp(d), Goal.top(g), Goal.last(g), g, all, regs)))))

def end.size(+n: Lr.Nums, +q: Nat, +g: Goal, +fp: U32, +v: Mm.Buffers, h: End(n, q, g, fp, v)) -> {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}:
  (good, _) = h
  size.of(n, q, Goal.e(g), v, good)

def over.host(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, fit: Fit(two, Sc.Cpu.fp(d)), h: Over(n, g, d, v), b: N.Break.puts(v, w, two), gr: Sc.Grown(v, w)) -> Over(n, g, d, w):
  (+q, (+room, (_, +i))) = h
  over.new(n, two, q, g, d, v, w, kept.host(two, Sc.Cpu.fp(d), v, w, fit, b), i, Sc.room.more(q, Goal.top(g), v, w, room, end.size(n, q, g, Sc.Cpu.fp(d), v, i), gr))

# A whole piece
# -------------

# the machine z is in the slide that starts at the marked instruction of d, or behind it
def Stand(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({z == d : S.Cpu}, Hp.Ex(Row, s => At(n, g, d, v, s))), Gc.And({z == Sc.Cpu.next(d) : S.Cpu}, Over(n, g, d, v)))

# the words that no act of the piece changes: those of the memory outside of the cells lo to last, the arrays, the code, and in control the status and all that the host leaves alone but for the two words of a slide
def Safe(+two: Nat, +fp: U32, +g: Goal, +b: U32, +o: U32) -> Data:
  Gc.Alt({b == 3 : U32}, Gc.Alt({b == 2 : U32}, Gc.Alt(Gc.And({b == 1 : U32}, Sp.Off(o, Goal.lo(g), Goal.last(g))), Gc.And({b == 0 : U32}, Gc.And(Sc.Stays(two, o), Not(fp, o))))))

# LAW piece: the lane is somewhere in the slide after the acts ms. Then it can go on in bulk to the end
def Piece.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+g: Goal -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+s: Row -> @+ms: Sc.Acts() -> @+z: S.Cpu -> @+u: Mm.Buffers ->
    Fit(two, Sc.Cpu.fp(d)) -> Sc.Plain(v, Cpu.pc(d)) -> At(n, g, d, v, s) -> Sc.Piece(ms, two, d, v, z, u) ->
      Hp.Ex(Sc.Acts(), m2 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Sc.Piece(m2, two, z, u, Sc.Cpu.next(d), u2), Over(n, g, d, u2))))

# LAW inside: no act changes a word that is safe, and the status is 0 after each
def Inside.law() -> Type:
  @+n: Lr.Nums -> @+two: Nat -> @+g: Goal -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+z: S.Cpu -> @+ms: Sc.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers ->
    Fit(two, Sc.Cpu.fp(d)) -> Sc.Plain(v, Cpu.pc(d)) -> Stand(n, g, d, z, v) -> Sc.Piece(ms, two, z, v, z2, u) -> Gc.And(Sc.Word.all(ms, 0, 0, 0), Stand(n, g, d, z2, u)) &
      (@+b: U32 -> @+o: U32 -> @+x: U32 -> Safe(two, Sc.Cpu.fp(d), g, b, o) -> {Me.Read(v, b, o) == Some{x} : Mu()} -> Sc.Word.all(ms, b, o, x))

def Out(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Stand(n, g, d, z, u), Sc.Plain(u, Cpu.pc(d)))

def out.stand(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, h: Out(n, g, d, z, u)) -> Stand(n, g, d, z, u):
  (a, _) = h
  a

def out.plain(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, h: Out(n, g, d, z, u)) -> Sc.Plain(u, Cpu.pc(d)):
  (_, b) = h
  b

def stand.after(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +s: Row, +d1: S.Cpu, +u: Mm.Buffers, h: After(n, g, d, s, d1, u)) -> Stand(n, g, d, d1, u):
  match h:
    case Inl{Tuple{e1, Tuple{+s2, Tuple{a, _}}}}:
      Inl{(e1, (s2, a))}
    case Inr{o}:
      Inr{o}

def next.pc(+vs: Vs(), d: S.Cpu, h: Sc.From(vs, Sc.Cpu.next(d))) -> S.Vars.has(vs, Ma.Pc(), U32.add(Cpu.pc(d), 4)):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Tuple{a, _}}:
      a

def out.turn(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +s: Row, +d1: S.Cpu, +u: Mm.Buffers, +pl: Sc.Plain(v, Cpu.pc(d)), h: Turned(n, g, d, s, v, d1, u)) -> Out(n, g, d, d1, u):
  ((a, (_, (c3, _))), _) = h
  (stand.after(n, g, d, s, d1, u, a), Sc.plain.held(v, u, Cpu.pc(d), Tm.same.read(v, u, 3, U32.add(Cpu.pc(d), 4), c3), pl))

def out.bulk(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, Sc.Cpu.fp(d)), +pl: Sc.Plain(v, Cpu.pc(d)), +c: S.Vars.cpu(ws, d1), +b: N.Bulk(two, vs, v, ws, u), st: Stand(n, g, d, z, v), fr: Sc.From(vs, z)) -> Out(n, g, d, d1, u):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, +a}}}:
      out.turn(n, g, d, v, s, d1, u, pl, turn(n, two, g, d, v, s, vs, ws, u, d1, fit, a, (%ez : Sc.From(vs, _); fr), b, c))
    case Inr{Tuple{+ez, _}}:
      Sc.no.bulk(two, vs, v, ws, u, Cpu.pc(d), Out(n, g, d, d1, u), pl, next.pc(vs, d, (%ez : Sc.From(vs, _); fr)), b)

def out.host(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +fit: Fit(two, Sc.Cpu.fp(d)), +pl: Sc.Plain(v, Cpu.pc(d)), +b: N.Break.puts(v, w, two), +gr: Sc.Grown(v, w), st: Stand(n, g, d, z, v)) -> Out(n, g, d, z, w):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, +a}}}:
      (Inl{(ez, (s, host(n, two, g, d, v, w, s, fit, a, b, gr)))}, Sc.plain.held(v, w, Cpu.pc(d), Sc.host.code(v, w, two, U32.add(Cpu.pc(d), 4), b), pl))
    case Inr{Tuple{+ez, +o}}:
      (Inr{(ez, over.host(n, two, g, d, v, w, fit, o, b, gr))}, Sc.plain.held(v, w, Cpu.pc(d), Sc.host.code(v, w, two, U32.add(Cpu.pc(d), 4), b), pl))

def status(+n: Lr.Nums, +g: Goal, +d: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, st: Stand(n, g, d, z, u)) -> {Me.Read(u, 0, 0) == Some{0} : Mu()}:
  match st:
    case Inl{Tuple{_, Tuple{+s, Tuple{+q, Tuple{_, Tuple{c, _}}}}}}:
      c
    case Inr{Tuple{_, Tuple{+q, Tuple{_, Tuple{c, _}}}}}:
      c

def Passed(+ms: Sc.Acts(), +n: Lr.Nums, +g: Goal, +d: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Sc.Word.all(ms, 0, 0, 0), Out(n, g, d, z2, u))

def passed.con(+a: Sc.Act, +ms: Sc.Acts(), +n: Lr.Nums, +g: Goal, +d: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, c: {Me.Read(Sc.Act.buffers(a), 0, 0) == Some{0} : Mu()}, h: Passed(ms, n, g, d, z2, u)) -> Passed(Con{a, ms}, n, g, d, z2, u):
  (w, o) = h
  ((c, w), o)

def passed(ms: Sc.Acts(), +n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, Sc.Cpu.fp(d)), +o: Out(n, g, d, z, v), h: Sc.Piece(ms, two, z, v, z2, u)) -> Passed(ms, n, g, d, z2, u):
  match ms h:
    case Nil{} Tuple{+a, +b}:
      %Equal.sym(S.Cpu, z2, z, a) : Passed(Nil{}, n, g, d, _, u)
      %Equal.sym(Mm.Buffers, u, v, b) : Passed(Nil{}, n, g, d, z, _)
      (Unit{}, o)
    case Con{Sc.Act.bulk{+d1, +u1}, +rest} Tuple{Tuple{+vs, Tuple{+ws, Tuple{fr, Tuple{+b, +c}}}}, more}:
      +o1 = out.bulk(n, two, g, d, v, z, vs, ws, d1, u1, fit, out.plain(n, g, d, z, v, o), c, b, out.stand(n, g, d, z, v, o), Sc.from.one(two, vs, z, fr))
      passed.con(Sc.Act.bulk{d1, u1}, rest, n, g, d, z2, u, status(n, g, d, d1, u1, out.stand(n, g, d, d1, u1, o1)), passed(rest, n, two, g, d, u1, d1, z2, u, fit, o1, more))
    case Con{Sc.Act.host{+w}, +rest} Tuple{Tuple{+b, +gr}, more}:
      +o1 = out.host(n, two, g, d, v, z, w, fit, out.plain(n, g, d, z, v, o), b, gr, out.stand(n, g, d, z, v, o))
      passed.con(Sc.Act.host{w}, rest, n, g, d, z2, u, status(n, g, d, z, w, out.stand(n, g, d, z, w, o1)), passed(rest, n, two, g, d, w, z, z2, u, fit, o1, more))

# LAW inside
# ----------

def safe.turn(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +s: Row, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, t: Turned(n, g, d, s, v, d1, u), h: Safe(two, Sc.Cpu.fp(d), g, b, o)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}:
  match t h:
    case Tuple{_, els} Inl{+e3}:
      %Equal.sym(U32, b, 3, e3) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(3)(o)(Inl{{==}})({==})
    case Tuple{_, els} Inr{Inl{+e2}}:
      %Equal.sym(U32, b, 2, e2) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(2)(o)(Inl{{==}})({==})
    case Tuple{_, els} Inr{Inr{Inl{Tuple{+e1, off}}}}:
      %Equal.sym(U32, b, 1, e1) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(1)(o)(Inr{off})({==})
    case Tuple{_, els} Inr{Inr{Inr{Tuple{+e0, Tuple{_, no}}}}}:
      %Equal.sym(U32, b, 0, e0) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Mu()}
      els(0)(o)(Inl{{==}})(no)

# for the host the words of a slide are those of a scan that copies nothing
def safe.host(+two: Nat, +fp: U32, +g: Goal, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +o: U32, +x: U32, p: N.Break.puts(v, w, two), h: Safe(two, fp, g, b, o), +r: Sc.Has.word(v, b, o, x)) -> Sc.Has.word(w, b, o, x):
  match p h:
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inl{+e3}:
      Equal.trans(Mu(), Me.Read(w, b, o), Me.Read(v, b, o), Some{x}, (%Equal.sym(U32, b, 3, e3) : {Me.Read(w, _, o) == Me.Read(v, _, o) : Mu()}; Tm.same.read(v, w, 3, o, c3)), r)
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inl{+e2}}:
      %Equal.sym(U32, b, 2, e2) : Sc.Has.word(w, _, o, x)
      Sc.longer(2, v, w, l2, o, x, (%e2 : Sc.Has.word(v, _, o, x); r))
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inr{Inl{Tuple{+e1, _}}}}:
      %Equal.sym(U32, b, 1, e1) : Sc.Has.word(w, _, o, x)
      Sc.longer(1, v, w, l1, o, x, (%e1 : Sc.Has.word(v, _, o, x); r))
    case Tuple{Tuple{_, Tuple{+low, Tuple{_, Tuple{_, Tuple{_, Tuple{+high, Tuple{_, Tuple{_, Tuple{+l1, Tuple{+l2, +c3}}}}}}}}}}, _} Inr{Inr{Inr{Tuple{+e0, Tuple{st, _}}}}}:
      Equal.trans(Mu(), Me.Read(w, b, o), Me.Read(v, b, o), Some{x}, (%Equal.sym(U32, b, 0, e0) : {Me.Read(w, _, o) == Me.Read(v, _, o) : Mu()}; Sc.kept.of(two, v, w, o, low, high, st)), r)

def safe.bulk(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +sf: Safe(two, Sc.Cpu.fp(d), g, b, o), +fit: Fit(two, Sc.Cpu.fp(d)), +pl: Sc.Plain(v, Cpu.pc(d)), +c: S.Vars.cpu(ws, d1), +t: N.Bulk(two, vs, v, ws, u), st: Stand(n, g, d, z, v), fr: Sc.From(vs, z)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}:
  match st:
    case Inl{Tuple{+ez, Tuple{+s, +a}}}:
      safe.turn(n, two, g, d, s, v, d1, u, b, o, turn(n, two, g, d, v, s, vs, ws, u, d1, fit, a, (%ez : Sc.From(vs, _); fr), t, c), sf)
    case Inr{Tuple{+ez, _}}:
      Sc.no.bulk(two, vs, v, ws, u, Cpu.pc(d), {Me.Read(u, b, o) == Me.Read(v, b, o) : Mu()}, pl, next.pc(vs, d, (%ez : Sc.From(vs, _); fr)), t)

def safe(ms: Sc.Acts(), +n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +x: U32, +sf: Safe(two, Sc.Cpu.fp(d), g, b, o), +fit: Fit(two, Sc.Cpu.fp(d)), +i: Out(n, g, d, z, v), +r: Sc.Has.word(v, b, o, x), h: Sc.Piece(ms, two, z, v, z2, u)) -> Sc.Word.all(ms, b, o, x):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{Sc.Act.bulk{+d1, +u1}, +rest} Tuple{Tuple{+vs, Tuple{+ws, Tuple{+fr, Tuple{+t, +c}}}}, more}:
      +pl = out.plain(n, g, d, z, v, i)
      +st = out.stand(n, g, d, z, v, i)
      +f1 = Sc.from.one(two, vs, z, fr)
      +r1 = {Equal.trans(Mu(), Me.Read(u1, b, o), Me.Read(v, b, o), Some{x}, safe.bulk(n, two, g, d, v, z, vs, ws, d1, u1, b, o, sf, fit, pl, c, t, st, f1), r) : Sc.Has.word(u1, b, o, x)}
      (r1, safe(rest, n, two, g, d, u1, d1, z2, u, b, o, x, sf, fit, out.bulk(n, two, g, d, v, z, vs, ws, d1, u1, fit, pl, c, t, st, f1), r1, more))
    case Con{Sc.Act.host{+w}, +rest} Tuple{Tuple{+t, +gr}, more}:
      +r1 = safe.host(two, Sc.Cpu.fp(d), g, v, w, b, o, x, t, sf, r)
      (r1, safe(rest, n, two, g, d, w, z, z2, u, b, o, x, sf, fit, out.host(n, two, g, d, v, z, w, fit, out.plain(n, g, d, z, v, i), t, gr, out.stand(n, g, d, z, v, i)), r1, more))

def first(+ms: Sc.Acts(), +n: Lr.Nums, +g: Goal, +d: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, h: Passed(ms, n, g, d, z2, u)) -> Gc.And(Sc.Word.all(ms, 0, 0, 0), Stand(n, g, d, z2, u)):
  (a, (b, _)) = h
  (a, b)

def inside() -> Inside.law():
  +n => +two => +g => +d => +v => +z => +ms => +z2 => +u => +fit => +pl => +st => +h =>
    (first(ms, n, g, d, z2, u, passed(ms, n, two, g, d, v, z, z2, u, fit, (st, pl), h)), +b => +o => +x => +sf => +r => safe(ms, n, two, g, d, v, z, z2, u, b, o, x, sf, fit, (st, pl), r, h))

# LAW piece
# ---------

def Finish(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Sc.Acts(), m2 => Hp.Ex(Mm.Buffers, u2 => Gc.And(Sc.Piece(m2, two, z, v, Sc.Cpu.next(d), u2), Over(n, g, d, u2))))

def Fewer(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +k: Nat) -> Type:
  @+v: Mm.Buffers -> @+s: Row -> Li.Le(1n+Row.c(s), k) -> At(n, g, d, v, s) -> Finish(n, two, g, d, d, v)

def finish.con(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d), +fr: Sc.From.two(two, vs, d), h: Finish(n, two, g, d, d, u)) -> Finish(n, two, g, d, d, v):
  (+m2, (+u2, (pi, o))) = h
  (Con{Sc.Act.bulk{d, u}, m2}, (u2, (((vs, (ws, (fr, (b, c)))), pi), o)))

def finish.after(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +s: Row, +k: Nat, +vs: Vs(), +ws: Vs(), +d1: S.Cpu, +u: Mm.Buffers, +b: N.Bulk(two, vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +fr: Sc.From.two(two, vs, d), +jk: Li.Le(1n+Row.c(s), 1n+k), ih: Fewer(n, two, g, d, k), h: Turned(n, g, d, s, v, d1, u)) -> Finish(n, two, g, d, d, v):
  match h:
    case Tuple{Tuple{Inl{Tuple{+ez, Tuple{+s2, Tuple{a, sh}}}}, _}, _}:
      finish.con(n, two, g, d, v, u, vs, ws, b, (%ez : S.Vars.cpu(ws, _); c), fr, ih(u)(s2)(K.le.trans(1n+Row.c(s2), Row.c(s), k, sh, jk))(a))
    case Tuple{Tuple{Inr{Tuple{+ez, +o}}, _}, _}:
      (Con{Sc.Act.bulk{Sc.Cpu.next(d), u}, Nil{}}, (u, (((vs, (ws, (fr, (b, (%ez : S.Vars.cpu(ws, _); c))))), ({==}, {==})), o)))

def finish.next(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +v: Mm.Buffers, +s: Row, +k: Nat, +vs: Vs(), +fit: Fit(two, Sc.Cpu.fp(d)), +fr: Sc.From.two(two, vs, d), +jk: Li.Le(1n+Row.c(s), 1n+k), +a: At(n, g, d, v, s), ih: Fewer(n, two, g, d, k), h: Sc.Went(two, vs, v)) -> Finish(n, two, g, d, d, v):
  (+ws, (+u, (+b, ((+d1, +c), _)))) = h
  finish.after(n, two, g, d, v, s, k, vs, ws, d1, u, b, c, fr, jk, ih, turn(n, two, g, d, v, s, vs, ws, u, d1, fit, a, Sc.from.one(two, vs, d, fr), b, c))

def two.vars(+two: Nat, d: S.Cpu) -> Sc.From.two(two, S.Cpu.vars(d, Gu.U(two)), d):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Sc.two.vars(two, pc, fp, alt, sp, acc)

def finish(k: Nat, +n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +fit: Fit(two, Sc.Cpu.fp(d))) -> Fewer(n, two, g, d, k):
  match k:
    case 0n:
      +v => +s => l => _ => K.ff(Finish(n, two, g, d, d, v), l)
    case 1n+(+p):
      +v => +s => +l => +a =>
        +vs = S.Cpu.vars(d, Gu.U(two))
        +fr = two.vars(two, d)
        finish.next(n, two, g, d, v, s, p, vs, fit, fr, l, a, finish(p, n, two, g, d, fit), goes(n, two, g, d, v, s, vs, fit, a, Sc.from.one(two, vs, d, fr)))

def piece.end(+n: Lr.Nums, +two: Nat, +g: Goal, +d: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +fit: Fit(two, Sc.Cpu.fp(d)), st: Stand(n, g, d, z, u)) -> Finish(n, two, g, d, z, u):
  match st:
    case Inl{Tuple{+ez, Tuple{+s, +a}}}:
      %Equal.sym(S.Cpu, z, d, ez) : Finish(n, two, g, d, _, u)
      finish(1n+Row.c(s), n, two, g, d, fit)(u)(s)(K.le.refl(1n+Row.c(s)))(a)
    case Inr{Tuple{+ez, +o}}:
      (Nil{}, (u, ((Equal.sym(S.Cpu, z, Sc.Cpu.next(d), ez), {==}), o)))

def piece.stand(+ms: Sc.Acts(), +n: Lr.Nums, +g: Goal, +d: S.Cpu, +z2: S.Cpu, +u: Mm.Buffers, h: Passed(ms, n, g, d, z2, u)) -> Stand(n, g, d, z2, u):
  (_, (b, _)) = h
  b

def piece() -> Piece.law():
  +n => +two => +g => +d => +v => +s => +ms => +z => +u => +fit => +pl => +a => h =>
    piece.end(n, two, g, d, z, u, fit, piece.stand(ms, n, g, d, z, u, passed(ms, n, two, g, d, v, d, z, u, fit, (Inl{({==}, (s, a))}, pl), h)))
