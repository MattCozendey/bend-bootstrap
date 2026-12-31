# The first lane speaks to the others and to the host
# ==================================================
#
# Last of ./lanes_end_facts.bend for the lane 0 is Owner.end. ../../Machine/proofs/owner_text.bend says which words it reads and writes. Each other word of the 64 slices stays, and so does each word that it only reads.
# Which of them may change is Is.loose of ./lanes_still.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No

def Vs() -> Data:
  List<&2, U32>

# The words
# ---------

# as in ../../Machine/proofs/owner_text.bend
type Words is Data:
  Words{st: U32, a3: U32, a4: U32, of: U32, tu: U32, a14: U32, a15: U32, e: U32, e0: U32, e1: U32, f0: U32, f1: U32, w0: U32, w1: U32, p0: U32, p1: U32, fr: U32, pg: U32, k: U32, ls: U32, cl: U32, q: U32, y0: U32, y1: U32, y2: U32, y3: U32, y4: U32, y5: U32}

# the mode; the turns, and those that are left; the entries at the start, and now
type Vals is Data:
  Vals{m: U32, tn: U32, lf: U32, ag: U32, en: U32}

def Cells(w: Words) -> C.Cells():
  match w:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5}:
      Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)

def Facts(v: Vals, +two: Nat, +b: Bool, +c: Nat) -> L.Sets():
  match v:
    case Vals{+m, +tn, +lf, +ag, +en}:
      Tx.Facts(two, b, m, c, tn, lf, ag, en)

# after the end. c: 2^c lanes take part
def After(w: Words, v: Vals, +two: Nat, +b: Bool, +c: Nat) -> C.Cells():
  match w v:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en}:
      Tx.Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)

# what the state needs of it
def Ended(w: Words, v: Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: U32, +i: U32) -> Data:
  match w v:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en}:
      Ob.Ended(bs, cs, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, u, i)

def Links(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# The run
# -------

def Run(+vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, vs, bs)

def ends(w: Words, v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +u: U32, +i: U32, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +mi: C.Miss(Cells(w), 0, Links(two), u, i)) ->
    C.Ends(Run(vs, bs), C.State{Tx.Told(b), After(w, v, two, b, c)}, vs, Facts(v, two, b, c), bs, 0, Sl.Slice.links(two), u, i):
  match w v ha al mi:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en} +ha +al +mi:
      Ow.ends()(vs)(bs)(two)(b)(m)(c)(tn)(lf)(ag)(en)(st)(a3)(a4)(of)(tu)(a14)(a15)(e)(e0)(e1)(f0)(f1)(w0)(w1)(p0)(p1)(fr)(pg)(k)(ls)(cl)(q)(y0)(y1)(y2)(y3)(y4)(y5)(u)(i)(hc)(sm)(rm)(ha)(al)(mi)

def Over(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +u: U32, +i: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => Gc.And({Run(vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, Ended(w, v, two, b, c, bs, cs, u, i))>

def speaks(w: Words, v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +u: U32, +i: U32, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +mi: C.Miss(Cells(w), 0, Links(two), u, i)) -> Over(w, v, two, b, c, vs, bs, u, i):
  match w v ha al mi:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en} +ha +al +mi:
      Ob.owner.end()(vs)(bs)(two)(b)(m)(c)(tn)(lf)(ag)(en)(st)(a3)(a4)(of)(tu)(a14)(a15)(e)(e0)(e1)(f0)(f1)(w0)(w1)(p0)(p1)(fr)(pg)(k)(ls)(cl)(q)(y0)(y1)(y2)(y3)(y4)(y5)(u)(i)(hc)(sm)(rm)(ha)(al)(mi)

# no word of the arrays
def misses(w: Words, +two: Nat) -> C.Miss(Cells(w), 0, Links(two), 2, 0):
  match w:
    case Words{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

# THE FIRST LANE ENDS in cs
def Ran(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Run(vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(C.All(After(w, v, two, b, c), 0, Links(two), cs), Ended(w, v, two, b, c, bs, cs, 2, 0)))

def ran.of(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, x: C.Ends(Run(vs, bs), C.State{Tx.Told(b), After(w, v, two, b, c)}, vs, Facts(v, two, b, c), bs, 0, Sl.Slice.links(two), 2, 0), y: Over(w, v, two, b, c, vs, bs, 2, 0)) -> Hp.Ex(Mm.Buffers, cs => Ran(w, v, two, b, c, vs, bs, cs)):
  match x y:
    case Tuple{+ds, Tuple{+e, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +al}}}}, _}}} Tuple{+cs, Tuple{+f, +en}}:
      +ws = L.Puts(Tx.Told(b), vs)
      (cs, (f, ((%Ru.same.bufs(Run(vs, bs), ws, ds, ws, cs, e, f) : C.All(After(w, v, two, b, c), 0, Links(two), _); al), en)))

def ran(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs)) -> Hp.Ex(Mm.Buffers, cs => Ran(w, v, two, b, c, vs, bs, cs)):
  ran.of(w, v, two, b, c, vs, bs, ends(w, v, two, b, c, vs, bs, 2, 0, hc, sm, rm, ha, al, misses(w, two)), speaks(w, v, two, b, c, vs, bs, 2, 0, hc, sm, rm, ha, al, misses(w, two)))

# Each word is there
# ------------------

def Far(+i: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => C.Holds(True{}, Gr.U(i), x, 0, Links(two), bs))

def far.of(+i: Nat, +two: Nat, +bs: Mm.Buffers, +hi: {U32.is_lt(Gr.U(i), 128) == True{} : Bool}, h: Et.There(0n, two, bs, Nat.add(Sl.Slice.links(two), i))) -> Far(i, two, bs):
  match h:
    case (+x, a):
      (x, ((%Gr.nat(Sl.Slice.links(two), i) : {Me.Read(bs, 0, U32.add(0, _)) == Some{x} : Maybe<&2, U32>}; a), hi))

def far(+i: Nat, +two: Nat, +bs: Mm.Buffers, +hi: {U32.is_lt(Gr.U(i), 128) == True{} : Bool}, +hn: Gc.Le(1n+i, 128n), +g: Et.Longs(two, bs)) -> Far(i, two, bs):
  far.of(i, two, bs, hi, Et.there(0n, two, bs, Nat.add(Sl.Slice.links(two), i), {==}, Sl.link.word(two, i, hn), g))

def Near(+i: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => C.Holds(False{}, Gr.U(i), x, 0, Links(two), bs))

def near.of(+i: Nat, +two: Nat, +bs: Mm.Buffers, +hi: {U32.is_lt(Gr.U(i), 128) == True{} : Bool}, h: Et.There(0n, two, bs, i)) -> Near(i, two, bs):
  match h:
    case (+x, a):
      (x, (a, hi))

def near(+i: Nat, +two: Nat, +bs: Mm.Buffers, +hi: {U32.is_lt(Gr.U(i), 128) == True{} : Bool}, +hn: Gc.Le(1n+i, 128n), +g: Et.Longs(two, bs)) -> Near(i, two, bs):
  near.of(i, two, bs, hi, Et.there(0n, two, bs, i, {==}, K.le.trans(1n+i, 128n, Sl.Slice.size(two), hn, {==}), g))

def words.of(+two: Nat, +bs: Mm.Buffers, h0: Near(0n, two, bs), h1: Near(3n, two, bs), h2: Near(4n, two, bs), h3: Near(5n, two, bs), h4: Near(13n, two, bs), h5: Near(14n, two, bs), h6: Near(15n, two, bs), h7: Far(47n, two, bs), h8: Far(50n, two, bs), h9: Far(51n, two, bs), h10: Far(107n, two, bs), h11: Far(108n, two, bs), h12: Far(82n, two, bs), h13: Far(83n, two, bs), h14: Far(52n, two, bs), h15: Far(53n, two, bs), h16: Far(106n, two, bs), h17: Far(54n, two, bs), h18: Far(55n, two, bs), h19: Far(57n, two, bs), h20: Far(100n, two, bs), h21: Far(89n, two, bs), h22: Far(90n, two, bs), h23: Far(91n, two, bs), h24: Far(92n, two, bs), h25: Far(93n, two, bs), h26: Far(94n, two, bs), h27: Far(95n, two, bs)) -> Hp.Ex(Words, w => C.All(Cells(w), 0, Links(two), bs)):
  match h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27:
    case Tuple{+st, h0} Tuple{+a3, h1} Tuple{+a4, h2} Tuple{+of, h3} Tuple{+tu, h4} Tuple{+a14, h5} Tuple{+a15, h6} Tuple{+e, h7} Tuple{+e0, h8} Tuple{+e1, h9} Tuple{+f0, h10} Tuple{+f1, h11} Tuple{+w0, h12} Tuple{+w1, h13} Tuple{+p0, h14} Tuple{+p1, h15} Tuple{+fr, h16} Tuple{+pg, h17} Tuple{+k, h18} Tuple{+ls, h19} Tuple{+cl, h20} Tuple{+q, h21} Tuple{+y0, h22} Tuple{+y1, h23} Tuple{+y2, h24} Tuple{+y3, h25} Tuple{+y4, h26} Tuple{+y5, h27}:
      (Words{st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5}, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (h10, (h11, (h12, (h13, (h14, (h15, (h16, (h17, (h18, (h19, (h20, (h21, (h22, (h23, (h24, (h25, (h26, (h27, Unit{})))))))))))))))))))))))))))))

def words(+two: Nat, +bs: Mm.Buffers, +g: Et.Longs(two, bs)) -> Hp.Ex(Words, w => C.All(Cells(w), 0, Links(two), bs)):
  words.of(two, bs, near(0n, two, bs, {==}, {==}, g), near(3n, two, bs, {==}, {==}, g), near(4n, two, bs, {==}, {==}, g), near(5n, two, bs, {==}, {==}, g), near(13n, two, bs, {==}, {==}, g), near(14n, two, bs, {==}, {==}, g), near(15n, two, bs, {==}, {==}, g), far(47n, two, bs, {==}, {==}, g), far(50n, two, bs, {==}, {==}, g), far(51n, two, bs, {==}, {==}, g), far(107n, two, bs, {==}, {==}, g), far(108n, two, bs, {==}, {==}, g), far(82n, two, bs, {==}, {==}, g), far(83n, two, bs, {==}, {==}, g), far(52n, two, bs, {==}, {==}, g), far(53n, two, bs, {==}, {==}, g), far(106n, two, bs, {==}, {==}, g), far(54n, two, bs, {==}, {==}, g), far(55n, two, bs, {==}, {==}, g), far(57n, two, bs, {==}, {==}, g), far(100n, two, bs, {==}, {==}, g), far(89n, two, bs, {==}, {==}, g), far(90n, two, bs, {==}, {==}, g), far(91n, two, bs, {==}, {==}, g), far(92n, two, bs, {==}, {==}, g), far(93n, two, bs, {==}, {==}, g), far(94n, two, bs, {==}, {==}, g), far(95n, two, bs, {==}, {==}, g))

# All other words
# ---------------

# the words behind the machine that it writes. The next dispatch reads the other bank
def Own.xs(b: Bool) -> Ew.Nats():
  match b:
    case True{}:
      [50n, 52n, 82n, 107n, 89n, 90n, 91n, 92n, 93n, 94n, 95n]
    case False{}:
      [51n, 53n, 83n, 108n, 89n, 90n, 91n, 92n, 93n, 94n, 95n]

def Is.own(+b: Bool, +links: Nat, +p: Nat) -> Bool:
  Q.Is.host(p) || Q.Has(Own.xs(b), Nat.sub(p, links))

def Loose(+b: Bool, far: Bool, +i: U32) -> Bool:
  match far:
    case True{}:
      Q.Has(Own.xs(b), U32.to_nat(i))
    case False{}:
      Q.Is.host(U32.to_nat(i))

# each word of the list may change, or it is the same
def Same.cells(ps: C.Cells(), qs: C.Cells(), +b: Bool) -> Data:
  match ps qs:
    case Nil{} Nil{}:
      Unit
    case Con{C.Cell{+f, +i, +x}, rest} Con{c, more}:
      Gc.And(Gc.Alt({c == C.Cell{f, i, x} : C.Cell}, S.Yes(Loose(b, f, i))), Same.cells(rest, more, b))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

def same.cells(w: Words, v: Vals, +two: Nat, b: Bool, +c: Nat) -> Same.cells(Cells(w), After(w, v, two, b, c), b):
  match w v b:
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en} True{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))
    case Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Vals{+m, +tn, +lf, +ag, +en} False{}:
      (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))))))))))))))))))))))))

# the number of a word in its slice
def Number(+two: Nat, far: Bool, +i: U32) -> Nat:
  match far:
    case True{}:
      Nat.add(Sl.Slice.links(two), U32.to_nat(i))
    case False{}:
      U32.to_nat(i)

def number(+two: Nat, far: Bool, +i: U32) -> {C.Addr(far, 0, Links(two), i) == Gr.U(Number(two, far, i)) : U32}:
  match far:
    case True{}:
      +z = {Sl.Slice.links(two) : Nat}
      %Equal.sym(U32, Gr.U(Nat.add(z, U32.to_nat(i))), U32.add(Gr.U(z), Gr.U(U32.to_nat(i))), Gr.nat(z, U32.to_nat(i))) : {U32.add(0, U32.add(Gr.U(z), i)) == _ : U32}
      %Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : {U32.add(0, U32.add(Gr.U(z), i)) == U32.add(Gr.U(z), _) : U32}
      Gr.zero.l(U32.add(Gr.U(z), i))
    case False{}:
      %Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : {U32.add(0, i) == _ : U32}
      Gr.zero.l(i)

def low(+i: U32, +h: {U32.is_lt(i, 128) == True{} : Bool}) -> Gc.Le(1n+U32.to_nat(i), 128n):
  K.lt.le(U32.to_nat(i), 128n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 128n), U32.is_lt(i, 128), True{}, Equal.sym(Bool, U32.is_lt(i, 128), Nat.is_lt(U32.to_nat(i), 128n), Nt.lt.to(i, 128)), h))

def in.slice(+two: Nat, far: Bool, +i: U32, +h: {U32.is_lt(i, 128) == True{} : Bool}) -> Gc.Le(1n+Number(two, far, i), Sl.Slice.size(two)):
  match far:
    case True{}:
      Sl.link.word(two, U32.to_nat(i), low(i, h))
    case False{}:
      K.le.trans(1n+U32.to_nat(i), 128n, Sl.Slice.size(two), low(i, h), {==})

# the word of the list is the word p of the slice i
def here(+i: Nat, +two: Nat, +f: Bool, +q: U32, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +fa: Ew.All.fits(two), +hq: {U32.is_lt(q, 128) == True{} : Bool}, e: {U32.add(Sw.At(i, two), Gr.U(p)) == C.Addr(f, 0, Links(two), q) : U32}) -> Ew.Placed(0n, i, Number(two, f, q), p):
  +z = {Sl.Slice.size(two) : Nat}
  +a = {Number(two, f, q) : Nat}
  +j = {U32.add(Sw.At(i, two), Gr.U(p)) : U32}
  +ha = {in.slice(two, f, q, hq) : Gc.Le(1n+a, z)}
  +ja = {Ew.number(0n, two, a, {==}, ha, fa) : {U32.to_nat(U32.add(Sw.At(0n, two), Gr.U(a))) == a : Nat}}
  +e1 = {Equal.trans(U32, j, C.Addr(f, 0, Links(two), q), U32.add(Sw.At(0n, two), Gr.U(a)), e, Equal.trans(U32, C.Addr(f, 0, Links(two), q), Gr.U(a), U32.add(0, Gr.U(a)), number(two, f, q), Equal.sym(U32, U32.add(0, Gr.U(a)), Gr.U(a), Gr.zero.l(Gr.U(a))))) : {j == U32.add(Sw.At(0n, two), Gr.U(a)) : U32}}
  Ew.place(0n, i, z, a, p, ha, hp, Equal.trans(Nat, a, U32.to_nat(j), Nat.add(Nat.mul(i, z), p), Equal.sym(Nat, U32.to_nat(j), a, Equal.trans(Nat, U32.to_nat(j), U32.to_nat(U32.add(Sw.At(0n, two), Gr.U(a))), a, Equal.cong(U32, Nat, x => U32.to_nat(x), j, U32.add(Sw.At(0n, two), Gr.U(a)), e1), ja)), Ew.number(i, two, p, hi, hp, fa)))

def loose.at(+two: Nat, +b: Bool, f: Bool, +q: U32, h: S.Yes(Loose(b, f, q))) -> S.Yes(Is.own(b, Sl.Slice.links(two), Number(two, f, q))):
  match f:
    case True{}:
      +z = {Sl.Slice.links(two) : Nat}
      +n = {U32.to_nat(q) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(z, n), z), n, K.sub.add(z, n)) : S.Yes(Q.Is.host(Nat.add(z, n)) || Q.Has(Own.xs(b), _))
      %Equal.sym(Bool, Q.Has(Own.xs(b), n), True{}, h) : S.Yes(Q.Is.host(Nat.add(z, n)) || _)
      K.or.t(Q.Is.host(Nat.add(z, n)))
    case False{}:
      %Equal.sym(Bool, Q.Is.host(U32.to_nat(q)), True{}, h) : S.Yes(_ || Q.Has(Own.xs(b), Nat.sub(U32.to_nat(q), Sl.Slice.links(two))))
      {==}

def May(+i: Nat, +two: Nat, +b: Bool, +p: Nat) -> Bool:
  Nat.is_eq(i, 0n) && Is.own(b, Sl.Slice.links(two), p)

def may(+i: Nat, +two: Nat, +b: Bool, +f: Bool, +q: U32, +p: Nat, h: S.Yes(Loose(b, f, q)), a: Ew.Placed(0n, i, Number(two, f, q), p)) -> S.Yes(May(i, two, b, p)):
  match a:
    case Tuple{e, g}:
      %e : S.Yes(Nat.is_eq(_, 0n) && Is.own(b, Sl.Slice.links(two), p))
      %g : S.Yes(Is.own(b, Sl.Slice.links(two), _))
      loose.at(two, b, f, q, h)

def Settled(+ps: C.Cells(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32) -> Data:
  Gc.Alt(C.Miss(ps, 0, Links(two), 0, j), {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>})

def head(+f: Bool, +q: U32, +x: U32, +more: C.Cells(), +two: Nat, +cs: Mm.Buffers, h: C.All(Con{C.Cell{f, q, x}, more}, 0, Links(two), cs)) -> {Me.Read(cs, 0, C.Addr(f, 0, Links(two), q)) == Some{x} : Maybe<&2, U32>}:
  match h:
    case ((a, _), _):
      a

def settled.if(z: Bool, +i: Nat, +two: Nat, +b: Bool, +f: Bool, +q: U32, +x: U32, +p: Nat, +rest: C.Cells(), +c: C.Cell, +more: C.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +fa: Ew.All.fits(two), +nl: {May(i, two, b, p) == False{} : Bool},
  +hz: {U32.is_eq(U32.add(Sw.At(i, two), Gr.U(p)), C.Addr(f, 0, Links(two), q)) == z : Bool}, +a: C.Holds(f, q, x, 0, Links(two), bs), h: C.All(Con{c, more}, 0, Links(two), cs), e: Gc.Alt({c == C.Cell{f, q, x} : C.Cell}, S.Yes(Loose(b, f, q))), ih: Settled(rest, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p)))) ->
    Settled(Con{C.Cell{f, q, x}, rest}, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p))):
  match z e ih:
    case False{} _ Inl{m}:
      Inl{((%Equal.sym(Bool, U32.is_eq(U32.add(Sw.At(i, two), Gr.U(p)), C.Addr(f, 0, Links(two), q)), False{}, hz) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==}), m)}
    case False{} _ Inr{k}:
      Inr{k}
    case True{} Inr{l} _:
      K.ft(Settled(Con{C.Cell{f, q, x}, rest}, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p))), Equal.trans(Bool, True{}, May(i, two, b, p), False{}, Equal.sym(Bool, May(i, two, b, p), True{}, may(i, two, b, f, q, p, l, here(i, two, f, q, p, hi, hp, fa, K.p2.snd({Me.Read(bs, 0, C.Addr(f, 0, Links(two), q)) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(q, 128) == True{} : Bool}, a), No.eq.of(U32.add(Sw.At(i, two), Gr.U(p)), C.Addr(f, 0, Links(two), q), hz)))), nl))
    case True{} Inl{+g} _:
      +ad = {C.Addr(f, 0, Links(two), q) : U32}
      +k = {(%g : C.All(Con{_, more}, 0, Links(two), cs); h) : C.All(Con{C.Cell{f, q, x}, more}, 0, Links(two), cs)}
      Inr{(%Equal.sym(U32, U32.add(Sw.At(i, two), Gr.U(p)), ad, No.eq.of(U32.add(Sw.At(i, two), Gr.U(p)), ad, hz)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, ad), Some{x}, Me.Read(bs, 0, ad), head(f, q, x, more, two, cs, k), Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, ad), Some{x},
        K.p2.fst({Me.Read(bs, 0, ad) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(q, 128) == True{} : Bool}, a))))}

def rests(c: C.Cell, +more: C.Cells(), +two: Nat, +cs: Mm.Buffers, h: C.All(Con{c, more}, 0, Links(two), cs)) -> C.All(more, 0, Links(two), cs):
  match c h:
    case C.Cell{_, _, _} Tuple{_, d}:
      d

def settled(ps: C.Cells(), qs: C.Cells(), +i: Nat, +two: Nat, +b: Bool, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +fa: Ew.All.fits(two), +nl: {May(i, two, b, p) == False{} : Bool}, a: C.All(ps, 0, Links(two), bs), +h: C.All(qs, 0, Links(two), cs), e: Same.cells(ps, qs, b)) ->
    Settled(ps, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p))):
  match ps qs a e:
    case Nil{} Nil{} _ _:
      Inl{Unit{}}
    case Con{C.Cell{+f, +q, +x}, +rest} Con{+c, +more} Tuple{+a1, a2} Tuple{e1, e2}:
      settled.if(U32.is_eq(U32.add(Sw.At(i, two), Gr.U(p)), C.Addr(f, 0, Links(two), q)), i, two, b, f, q, x, p, rest, c, more, bs, cs, hi, hp, fa, nl, {==}, a1, h, e1, settled(rest, more, i, two, b, p, bs, cs, hi, hp, fa, nl, a2, rests(c, more, two, cs, h), e2))
    case Nil{} Con{_, _} _ e:
      Empty.absurd(Settled(Nil{}, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p))), e)
    case Con{C.Cell{+f, +q, +x}, +rest} Nil{} _ e:
      Empty.absurd(Settled(Con{C.Cell{f, q, x}, rest}, two, bs, cs, U32.add(Sw.At(i, two), Gr.U(p))), e)

# the other words, by the law
def kept(w: Words, v: Vals, +two: Nat, +b: Bool, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: U32, +i: U32, h: Ended(w, v, two, b, c, bs, cs, u, i)) -> C.Kept(bs, cs, u, i):
  match w v h:
    case Words{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} Vals{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}}:
      k

def kept.run(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +e: {Run(vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, x: Over(w, v, two, b, c, vs, bs, 0, j)) -> {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}:
  match x:
    case (+ds, (+f, +h)):
      +ws = L.Puts(Tx.Told(b), vs)
      %Ru.same.bufs(Run(vs, bs), ws, ds, ws, cs, f, e) : {Me.Read(_, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}
      K.p2.fst({Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, kept(w, v, two, b, c, bs, ds, 0, j, h))

def Sim.word(+i: Nat, +two: Nat, +b: Bool, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt(S.Yes(May(i, two, b, p)), {Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Maybe<&2, U32>})

def word.of(+w: Words, +v: Vals, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +e: {Run(vs, bs) == Some{Me.St{L.Puts(Tx.Told(b), vs), cs}} : Maybe<&2, Me.St>}, x: Settled(Cells(w), two, bs, cs, j)) ->
    {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}:
  match x:
    case Inl{+m}:
      kept.run(w, v, two, b, c, vs, bs, cs, j, e, speaks(w, v, two, b, c, vs, bs, 0, j, hc, sm, rm, ha, al, m))
    case Inr{k}:
      k

def word.if(q: Bool, +w: Words, +v: Vals, +i: Nat, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +fa: Ew.All.fits(two), +r: Ran(w, v, two, b, c, vs, bs, cs), +e: {May(i, two, b, p) == q : Bool}) -> Sim.word(i, two, b, p, bs, cs):
  match q r:
    case True{} _:
      Inl{e}
    case False{} Tuple{+run, Tuple{+af, _}}:
      Inr{word.of(w, v, two, b, c, vs, bs, cs, U32.add(Sw.At(i, two), Gr.U(p)), hc, sm, rm, ha, al, run, settled(Cells(w), After(w, v, two, b, c), i, two, b, p, bs, cs, hi, hp, fa, e, al, af, same.cells(w, v, two, b, c)))}

def Mine(m: Nat, +i: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match m:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Sim.word(i, two, b, p, bs, cs), Mine(p, i, two, b, bs, cs))

def slice(m: Nat, +w: Words, +v: Vals, +i: Nat, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hc: Gc.Le(c, 6n), +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +hi: Gc.Le(1n+i, 64n), +hm: Gc.Le(m, Sl.Slice.size(two)), +fa: Ew.All.fits(two), +r: Ran(w, v, two, b, c, vs, bs, cs)) ->
    Mine(m, i, two, b, bs, cs):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (word.if(May(i, two, b, p), w, v, i, two, b, c, vs, bs, cs, p, hc, sm, rm, ha, al, hi, hm, fa, r, {==}), slice(p, w, v, i, two, b, c, vs, bs, cs, hc, sm, rm, ha, al, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hm), fa, r))

def All.links(xs: Ew.Nats(), +r: Bool) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Q.Is.link(r, x) && All.links(rest, r)

def link.if(q: Bool, +n: Nat, +x: Nat, +rest: Ew.Nats(), +r: Bool, +e: {Nat.is_eq(n, x) == q : Bool}, h: S.Yes(q || Q.Has(rest, n)), +a: S.Yes(Q.Is.link(r, x) && All.links(rest, r)), next: S.Yes(Q.Has(rest, n)) -> S.Yes(Q.Is.link(r, n))) -> S.Yes(Q.Is.link(r, n)):
  match q:
    case True{}:
      %Equal.sym(Nat, n, x, K.eq.nat(n, x, e)) : S.Yes(Q.Is.link(r, _))
      K.and.l(Q.Is.link(r, x), All.links(rest, r), a)
    case False{}:
      next(h)

def links.if(xs: Ew.Nats(), +n: Nat, +r: Bool, h: S.Yes(Q.Has(xs, n)), +a: S.Yes(All.links(xs, r))) -> S.Yes(Q.Is.link(r, n)):
  match xs:
    case Nil{}:
      K.ff(S.Yes(Q.Is.link(r, n)), h)
    case Con{+x, +rest}:
      link.if(Nat.is_eq(n, x), n, x, rest, r, {==}, h, a, g => links.if(rest, n, r, g, K.and.r(Q.Is.link(r, x), All.links(rest, r), a)))

def in.links(b: Bool, +n: Nat, h: S.Yes(Q.Has(Own.xs(b), n))) -> S.Yes(Q.Is.link(Bool.not(b), n)):
  match b:
    case True{}:
      links.if([50n, 52n, 82n, 107n, 89n, 90n, 91n, 92n, 93n, 94n, 95n], n, False{}, h, {==})
    case False{}:
      links.if([51n, 53n, 83n, 108n, 89n, 90n, 91n, 92n, 93n, 94n, 95n], n, True{}, h, {==})

def loose.of(z: Bool, +y: Bool, +x: Bool, h: S.Yes(z || y), next: S.Yes(y) -> S.Yes(x)) -> S.Yes(z || x):
  match z:
    case True{}:
      {==}
    case False{}:
      next(h)

def loose(q: Bool, +b: Bool, +links: Nat, +p: Nat, h: S.Yes(q && Is.own(b, links, p))) -> S.Yes(q && Q.Is.loose(Bool.not(b), links, p)):
  match q:
    case True{}:
      loose.of(Q.Is.host(p), Q.Has(Own.xs(b), Nat.sub(p, links)), Q.Is.link(Bool.not(b), Nat.sub(p, links)), h, g => in.links(b, Nat.sub(p, links), g))
    case False{}:
      h

def sim(m: Nat, +i: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Mine(m, i, two, b, bs, cs)) -> Q.Raw.sim(m, Nat.is_eq(i, 0n), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), bs, cs):
  match m h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, more}:
      (Inl{loose(Nat.is_eq(i, 0n), b, Sl.Slice.links(two), p, e)}, sim(p, i, two, b, bs, cs, more))
    case 1n++p Tuple{Inr{e}, more}:
      (Inr{e}, sim(p, i, two, b, bs, cs, more))

# THE FIRST LANE WRITES ONLY THESE WORDS, in its own slice
def mine(+w: Words, +v: Vals, +i: Nat, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hc: Gc.Le(c, 6n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +hi: Gc.Le(1n+i, 64n), +r: Ran(w, v, two, b, c, vs, bs, cs)) ->
    Mine(Sl.Slice.size(two), i, two, b, bs, cs):
  slice(Sl.Slice.size(two), w, v, i, two, b, c, vs, bs, cs, hc, Et.small(two, bs, g), rm, ha, al, hi, K.le.refl(Sl.Slice.size(two)), Et.all.fits(two, bs, g), r)

# so only words that may change
def but(+w: Words, +v: Vals, +i: Nat, +two: Nat, +b: Bool, +c: Nat, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hc: Gc.Le(c, 6n), +rm: L.Room(vs), +g: Et.Longs(two, bs), +ha: L.Has.all(Facts(v, two, b, c), vs), +al: C.All(Cells(w), 0, Links(two), bs), +hi: Gc.Le(1n+i, 64n), +r: Ran(w, v, two, b, c, vs, bs, cs)) ->
    Q.Raw.sim(Sl.Slice.size(two), Nat.is_eq(i, 0n), Bool.not(b), Sl.Slice.links(two), Sw.At(i, two), bs, cs):
  sim(Sl.Slice.size(two), i, two, b, bs, cs, mine(w, v, i, two, b, c, vs, bs, cs, hc, rm, g, ha, al, hi, r))

# One word of the slice of the first lane
# ---------------------------------------

def mine.if(q: Bool, +n: Nat, +p: Nat, +i: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: Sim.word(i, two, b, n, bs, cs), next: {Nat.is_lt(p, n) == True{} : Bool} -> Sim.word(i, two, b, p, bs, cs)) -> Sim.word(i, two, b, p, bs, cs):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Sim.word(i, two, b, _, bs, cs)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def mine.at(n: Nat, +p: Nat, +i: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, m: Mine(n, i, two, b, bs, cs)) -> Sim.word(i, two, b, p, bs, cs):
  match n m:
    case 0n _:
      K.lt.zero((Sim.word(i, two, b, p, bs, cs)), p, h)
    case 1n++n Tuple{+x, +rest}:
      mine.if(Nat.is_eq(p, n), n, p, i, two, b, bs, cs, {==}, h, x, g => mine.at(n, p, i, two, b, bs, cs, g, rest))

def mine.same(+p: Nat, +i: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +nl: {May(i, two, b, p) == False{} : Bool}, h: Sim.word(i, two, b, p, bs, cs)) -> {Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      K.ff(({Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Maybe<&2, U32>}), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e
