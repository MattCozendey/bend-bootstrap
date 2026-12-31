# A step of the end of a lane that only computes
# ==============================================
#
# Some steps are short enough for ../../Machine/proofs/areas_run.bend: Go says what the slice has after them. Here such a step has a meaning, the slice has its new words, and all other words of the 64 slices stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_end_words.bend as Ew

# Any such step
# -------------

# from the words ps to the words p1, and to the variables us. fs: what the variables have before
type Step is Data:
  Step{c: Sh.Code, us: V.Facts(), fs: V.Facts(), ps: V.Cells(), p1: V.Cells(), xs: List<&2, Nat>}

def Goes(q: Step, +half: Nat) -> Data:
  match q:
    case Step{+c, +us, +fs, +ps, +p1, +xs}:
      Gc.And({R.Go(c, Nil{}, fs, ps, Ln.Areas(half)) == Some{R.State{us, p1}} : Maybe<&2, R.State>}, Gc.And(On.Same.but(ps, p1, Ew.Marks(xs)), S.Yes(Ew.Low(xs))))

def Has(q: Step, +l: Nat, +two: Nat, +half: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  match q:
    case Step{_, _, +fs, +ps, _, _}:
      R.Sure(Nil{}, vs, fs, ps, bs, Ln.Areas(half), Ln.Start(l, two))

def Vars(q: Step, +half: Nat, vs: List<&2, U32>) -> List<&2, U32>:
  match q:
    case Step{_, us, _, _, _, _}:
      L.Puts(V.Un(us, Ln.Areas(half)), vs)

def Ran(q: Step, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match q:
    case Step{+c, +us, _, _, +p1, _}:
      Gc.And({T.Code(c, n, vs, bs) == Some{Me.St{L.Puts(V.Un(us, Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, V.All(p1, Ln.Areas(half), Ln.Start(l, two), cs))

def ran.of(+c: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +xs: List<&2, Nat>, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, x: R.Ends(T.Code(c, n, vs, bs), R.State{us, p1}, vs, fs, bs, Ln.Areas(half), Ln.Start(l, two), 2, 0)) ->
    Sigma<&2, &2, Mm.Buffers, cs => Ran(Step{c, us, fs, ps, p1, xs}, l, two, half, n, vs, bs, cs)>:
  match x:
    case (+cs, (e, ((_, (_, (_, al))), _))):
      (cs, (e, al))

# THE STEP HAS A MEANING
def ran(q: Step, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), g: Goes(q, half), h: Has(q, l, two, half, vs, bs)) -> Sigma<&2, &2, Mm.Buffers, cs => Ran(q, l, two, half, n, vs, bs, cs)>:
  match q g h:
    case Step{+c, +us, +fs, +ps, +p1, +xs} Tuple{+go, _} +su:
      ran.of(c, us, fs, ps, p1, xs, l, two, half, n, vs, bs, R.go(c, n, Nil{}, vs, fs, ps, bs, R.State{us, p1}, Ln.Areas(half), Ln.Start(l, two), 2, 0, rm, fi, su, Sp.misses(ps, Ln.Areas(half), Ln.Start(l, two)), go))

def Step.xs(q: Step) -> List<&2, Nat>:
  match q:
    case Step{_, _, _, _, _, xs}:
      xs

def word(q: Step, +l: Nat, +i: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), g: Goes(q, half), h: Has(q, l, two, half, vs, bs), r: Ran(q, l, two, half, n, vs, bs, cs), x: Ew.Hit(Nat.is_eq(i, l), Step.xs(q), Sl.Slice.links(two), Ln.Areas(half), Ln.Start(l, two), U32.add(Sw.At(i, two), Gr.U(p)), p)) ->
    Ew.Word.but(Nat.is_eq(i, l), Step.xs(q), Sl.Slice.links(two), Sw.At(i, two), bs, cs, p):
  match q g h r x:
    case Step{+c, +us, +fs, +ps, +p1, +xs} _ _ _ Inl{e}:
      Inl{e}
    case Step{+c, +us, +fs, +ps, +p1, +xs} Tuple{+go, Tuple{+sb, _}} +su Tuple{+e, +al} Inr{+m}:
      Inr{On.stays.but(c, n, Nil{}, us, vs, fs, ps, p1, bs, Ln.Areas(half), Ln.Start(l, two), Ew.Marks(xs), cs, 0, U32.add(Sw.At(i, two), Gr.U(p)), rm, fi, su, go, e, sb, m, al)}

def low(q: Step, +half: Nat, g: Goes(q, half)) -> S.Yes(Ew.Low(Step.xs(q))):
  match q g:
    case Step{_, _, _, _, _, _} Tuple{_, Tuple{_, a}}:
      a

def slice(m: Nat, +q: Step, +l: Nat, +i: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 64n), +hm: Gc.Le(m, Sl.Slice.size(two)), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Goes(q, half), +h: Has(q, l, two, half, vs, bs), +r: Ran(q, l, two, half, n, vs, bs, cs)) ->
    Ew.Slice.but(m, Nat.is_eq(i, l), Step.xs(q), Sl.Slice.links(two), Sw.At(i, two), bs, cs):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (word(q, l, i, two, half, n, vs, bs, cs, p, fi, rm, g, h, r, Ew.hit(Step.xs(q), l, i, two, half, p, eh, hl, hi, hm, f, low(q, half, g))),
        slice(p, q, l, i, two, half, n, vs, bs, cs, eh, f, hl, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hm), fi, rm, g, h, r))

def slices(k: Nat, +q: Step, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +hk: Gc.Le(k, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Goes(q, half), +h: Has(q, l, two, half, vs, bs), +r: Ran(q, l, two, half, n, vs, bs, cs)) ->
    Ew.Slices.but(k, l, Step.xs(q), two, bs, cs):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (slice(Sl.Slice.size(two), q, l, i, two, half, n, vs, bs, cs, eh, f, hl, hk, K.le.refl(Sl.Slice.size(two)), fi, rm, g, h, r), slices(i, q, l, two, half, n, vs, bs, cs, eh, f, hl, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), fi, rm, g, h, r))

# IT WRITES ONLY THE WORDS xs
def but(+q: Step, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +f: Ew.All.fits(two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Goes(q, half), +h: Has(q, l, two, half, vs, bs), +r: Ran(q, l, two, half, n, vs, bs, cs)) ->
    Ew.But(l, Step.xs(q), two, bs, cs):
  slices(64n, q, l, two, half, n, vs, bs, cs, eh, f, hl, {==}, fi, rm, g, h, r)

# The words that the lane keeps
# -----------------------------

# Kept.code of ./lanes_lane.bend, and with the bank after it
def Six() -> Sh.Code:
  G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End()))))))

def Seven() -> Sh.Code:
  G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), G.Hold(G.K(G.At.parity()), Ma.Xor(G.M(G.K(G.At.parity())), G.K(1)), Ma.End())))))))

# six numbers: Ripe, Ent, Join, Spec, Fc, Ready
type Own is Data:
  Own{rp: U32, en: U32, jo: U32, sp: U32, fc: U32, rd: U32}

def Own.fc(o: Own) -> U32:
  match o:
    case Own{_, _, _, _, fc, _}:
      fc

def Own.vars(o: Own, +s: U32) -> V.Facts():
  match o:
    case Own{+rp, +en, +jo, +sp, +fc, +rd}:
      [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}, V.Fact{G.Ripe(), Ar.Num{rp}}, V.Fact{G.Ent(), Ar.Num{en}}, V.Fact{G.Join(), Ar.Num{jo}}, V.Fact{G.Spec(), Ar.Num{sp}}, V.Fact{G.Fc(), Ar.Num{fc}}, V.Fact{G.Ready(), Ar.Num{rd}}]

def Own.cells(o: Own, more: V.Cells()) -> V.Cells():
  match o:
    case Own{+rp, +en, +jo, +sp, +fc, +rd}:
      Con{V.Cell{1n, 45, Ar.Num{rp}}, Con{V.Cell{1n, 20, Ar.Num{en}}, Con{V.Cell{1n, 21, Ar.Num{jo}}, Con{V.Cell{1n, 22, Ar.Num{sp}}, Con{V.Cell{1n, 44, Ar.Num{fc}}, Con{V.Cell{1n, G.At.ready(), Ar.Num{rd}}, more}}}}}}

def Six.xs() -> List<&2, Nat>:
  [45n, 20n, 21n, 22n, 44n, 103n]

def Seven.xs() -> List<&2, Nat>:
  [45n, 20n, 21n, 22n, 44n, 103n, 48n]

# o: what the variables have. a: what the slice has before, and q its bank
def Six.step(+o: Own, +a: Own, +s: U32) -> Step:
  Step{Six(), Nil{}, Own.vars(o, s), Own.cells(a, Nil{}), Own.cells(o, Nil{}), Six.xs()}

def Seven.step(+o: Own, +a: Own, +q: U32, +s: U32) -> Step:
  Step{Seven(), Nil{}, Own.vars(o, s), Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), Own.cells(o, [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}]), Seven.xs()}

def six(o: Own, a: Own, +s: U32, +half: Nat) -> Goes(Six.step(o, a, s), half):
  match o a:
    case Own{+rp, +en, +jo, +sp, +fc, +rd} Own{+b1, +b2, +b3, +b4, +b5, +b6}:
      ({==}, ((Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))))), {==}))

def seven(o: Own, a: Own, +q: U32, +s: U32, +half: Nat) -> Goes(Seven.step(o, a, q, s), half):
  match o a:
    case Own{+rp, +en, +jo, +sp, +fc, +rd} Own{+b1, +b2, +b3, +b4, +b5, +b6}:
      ({==}, ((Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{}))))))), {==}))

# Each word is there
# ------------------

def Big(+two: Nat, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, n => Gc.And({W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And(S.Yes(Nu.fits(Nm.n30(), U32.to_nat(n))), Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(n))))>

