# The board that a lane writes at its end, and all other words
# ============================================================
#
# Report of ../../Machine/group.bend writes five words, and ../../Machine/proofs/report_text.bend says which. Here all that it reads is one value (Rep), and all other words of the 64 slices stay (./lanes_end_words.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/report.bend as Re
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_end_words.bend as Ew

# The text
# --------

# what Report reads, as in report_text.bend
type Rep is Data:
  Rep{b: Bool, me: U32, as: U32, rp: U32, k: Nat, sp: U32, lo: U32, w: Y.Recs, wk: U32, fl: U32, ep: U32, old: U32, o0: U32, o1: U32, o2: U32, o3: U32, o4: U32, p: U32}

def Rep.bank(r: Rep) -> Bool:
  match r:
    case Rep{b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      b

def Rep.vars(r: Rep, +s: U32) -> V.Facts():
  match r:
    case Rep{+b, +me, +as, +rp, +k, +sp, +lo, _, _, _, _, _, _, _, _, _, _, _}:
      Y.Facts(s, b, me, as, rp, k, sp, lo)

def Rep.cells(r: Rep) -> V.Cells():
  match r:
    case Rep{+b, _, _, _, _, _, _, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, _}:
      Y.Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4)

def Rep.after(r: Rep) -> R.State:
  match r:
    case Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      Y.After(b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p)

def Rep.most(r: Rep) -> Data:
  match r:
    case Rep{_, _, _, _, +k, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      L.Yes(Nat.is_le(k, 8n))

def Rep.pieces(r: Rep, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  match r:
    case Rep{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, +p}:
      {V.Num(Y.Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>}

# the lane l has these values
def Has(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Gc.And(Rep.most(r), Gc.And(Rep.pieces(r, n, vs, bs), Gc.And(L.Has.all(V.Un(Rep.vars(r, Ln.Start(l, two)), Ln.Areas(half)), vs), V.All(Rep.cells(r), Ln.Areas(half), Ln.Start(l, two), bs))))

# the numbers of the words of the board that the next dispatch reads
def Board(b: Bool) -> Ew.Nats():
  match b:
    case True{}:
      [109n, 110n, 111n, 112n, 113n]
    case False{}:
      [114n, 115n, 116n, 117n, 118n]

# The run
# -------

def Run(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  T.Code(G.Report(), n, vs, bs)

def ends(r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +i: U32, +j: U32, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), h: Has(r, l, two, half, n, vs, bs), mi: R.Miss(Rep.cells(r), Ln.Areas(half), Ln.Start(l, two), i, j)) ->
    R.Ends(Run(n, vs, bs), Rep.after(r), vs, Rep.vars(r, Ln.Start(l, two)), bs, Ln.Areas(half), Ln.Start(l, two), i, j):
  match r h mi:
    case Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+hk, Tuple{+hp, Tuple{+ha, +al}}} +mi:
      Re.reports()(vs)(bs)(half)(Ln.Start(l, two))(n)(b)(me)(as)(rp)(k)(sp)(lo)(w)(wk)(fl)(ep)(old)(o0)(o1)(o2)(o3)(o4)(p)(i)(j)(hk)(hp)(fi)(rm)(ha)(al)(mi)

# the variables that it leaves
def Vars(r: Rep, +half: Nat, vs: List<&2, U32>) -> List<&2, U32>:
  L.Puts(V.Un(R.State.us(Rep.after(r)), Ln.Areas(half)), vs)

# the run ends in cs
def Ran(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Run(n, vs, bs) == Some{Me.St{Vars(r, half, vs), cs}} : Maybe<&2, Me.St>}, V.All(R.State.ps(Rep.after(r)), Ln.Areas(half), Ln.Start(l, two), cs))

def ran.of(z: R.State, +l: Nat, +two: Nat, +half: Nat, +fs: V.Facts(), +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +bs: Mm.Buffers, x: R.Ends(m, z, vs, fs, bs, Ln.Areas(half), Ln.Start(l, two), 2, 0)) ->
    Sigma<&2, &2, Mm.Buffers, cs => Gc.And({m == Some{Me.St{L.Puts(V.Un(R.State.us(z), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, V.All(R.State.ps(z), Ln.Areas(half), Ln.Start(l, two), cs))>:
  match z x:
    case R.State{_, _} Tuple{+cs, Tuple{e, Tuple{Tuple{_, Tuple{_, Tuple{_, al}}}, _}}}:
      (cs, (e, al))

# REPORT HAS A MEANING, and the slice has the new board
def ran(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs)) -> Sigma<&2, &2, Mm.Buffers, cs => Ran(r, l, two, half, n, vs, bs, cs)>:
  ran.of(Rep.after(r), l, two, half, Rep.vars(r, Ln.Start(l, two)), Run(n, vs, bs), vs, bs, ends(r, l, two, half, n, vs, bs, 2, 0, fi, rm, h, Sp.misses(Rep.cells(r), Ln.Areas(half), Ln.Start(l, two))))

# All other words
# ---------------

def kept.of(z: R.State, +half: Nat, +s: U32, +fs: V.Facts(), +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, +e: {m == Some{Me.St{L.Puts(V.Un(R.State.us(z), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, x: R.Ends(m, z, vs, fs, bs, Ln.Areas(half), s, b, j)) -> C.Kept(bs, cs, b, j):
  match z e x:
    case R.State{+us, +ps} +e x:
      On.stays.of(m, us, ps, vs, fs, bs, cs, Ln.Areas(half), s, b, j, e, x)

# but for the five words the list says the same before and after
def same.cells(r: Rep) -> On.Same.but(Rep.cells(r), R.State.ps(Rep.after(r)), Ew.Marks(Board(Rep.bank(r)))):
  match r:
    case Rep{True{}, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))))))))))))))))))))
    case Rep{False{}, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))))))))))))))))))))

def word.of(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs), +e: {Run(n, vs, bs) == Some{Me.St{Vars(r, half, vs), cs}} : Maybe<&2, Me.St>}, x: On.Settled(Rep.cells(r), Ln.Areas(half), Ln.Start(l, two), bs, cs, 0, j)) -> On.Kept.word(bs, cs, 0, j):
  match x:
    case Inl{+m}:
      K.p2.fst(On.Kept.word(bs, cs, 0, j), {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, kept.of(Rep.after(r), half, Ln.Start(l, two), Rep.vars(r, Ln.Start(l, two)), Run(n, vs, bs), vs, bs, cs, 0, j, e, ends(r, l, two, half, n, vs, bs, 0, j, fi, rm, h, m)))
    case Inr{k}:
      k

def cells(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, h: Has(r, l, two, half, n, vs, bs)) -> V.All(Rep.cells(r), Ln.Areas(half), Ln.Start(l, two), bs):
  match h:
    case (_, (_, (_, al))):
      al

def word(+r: Rep, +l: Nat, +i: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs), +g: Ran(r, l, two, half, n, vs, bs, cs), x: Ew.Hit(Nat.is_eq(i, l), Board(Rep.bank(r)), Sl.Slice.links(two), Ln.Areas(half), Ln.Start(l, two), U32.add(Sw.At(i, two), Gr.U(p)), p)) ->
    Ew.Word.but(Nat.is_eq(i, l), Board(Rep.bank(r)), Sl.Slice.links(two), Sw.At(i, two), bs, cs, p):
  match g x:
    case _ Inl{e}:
      Inl{e}
    case Tuple{+e, +al} Inr{+m}:
      +j = {U32.add(Sw.At(i, two), Gr.U(p)) : U32}
      Inr{word.of(r, l, two, half, n, vs, bs, cs, j, fi, rm, h, e, On.settle(Rep.cells(r), R.State.ps(Rep.after(r)), Ew.Marks(Board(Rep.bank(r))), Ln.Areas(half), Ln.Start(l, two), bs, cs, 0, j, m, same.cells(r), cells(r, l, two, half, n, vs, bs, h), al))}

def low(b: Bool) -> S.Yes(Ew.Low(Board(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def slice(m: Nat, +r: Rep, +l: Nat, +i: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 64n), +hm: Gc.Le(m, Sl.Slice.size(two)), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs), +g: Ran(r, l, two, half, n, vs, bs, cs)) ->
    Ew.Slice.but(m, Nat.is_eq(i, l), Board(Rep.bank(r)), Sl.Slice.links(two), Sw.At(i, two), bs, cs):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (word(r, l, i, two, half, n, vs, bs, cs, p, fi, rm, h, g, Ew.hit(Board(Rep.bank(r)), l, i, two, half, p, eh, hl, hi, hm, f, low(Rep.bank(r)))),
        slice(p, r, l, i, two, half, n, vs, bs, cs, eh, f, hl, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hm), fi, rm, h, g))

def slices(k: Nat, +r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +hk: Gc.Le(k, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs), +g: Ran(r, l, two, half, n, vs, bs, cs)) ->
    Ew.Slices.but(k, l, Board(Rep.bank(r)), two, bs, cs):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (slice(Sl.Slice.size(two), r, l, i, two, half, n, vs, bs, cs, eh, f, hl, hk, K.le.refl(Sl.Slice.size(two)), fi, rm, h, g), slices(i, r, l, two, half, n, vs, bs, cs, eh, f, hl, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), fi, rm, h, g))

# REPORT WRITES ONLY THE FIVE WORDS
def but(+r: Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +h: Has(r, l, two, half, n, vs, bs), +g: Ran(r, l, two, half, n, vs, bs, cs)) ->
    Ew.But(l, Board(Rep.bank(r)), two, bs, cs):
  slices(64n, r, l, two, half, n, vs, bs, cs, eh, f, hl, {==}, fi, rm, h, g)
