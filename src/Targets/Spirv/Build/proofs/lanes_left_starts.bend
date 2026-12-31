import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# From the state of Decides to the memory that the lane reads
# ===========================================================
#
# Decides of ./lanes_lane.bend says the state of the memory after Kept.code. A lane that has loaded its links writes nothing new there: so each word is the same in both, and a link of the one is one of the other. The lane is 1 + k.

def Xs() -> Data:
  List<&2, U32>

# The six links
# -------------

def Many(+v: Mm.Buffers, +two: Nat) -> Nat:
  U32.to_nat(Tk.Val(v, two, 20))

# they are held, whatever they are. v: what the lane sees
def cells(+k: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v)) -> V.All(Ls.Cells(Many(v, two), Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 44), Tk.Val(v, two, 45)), Y.Areas(two), Ls.At(1n+k, two), bs):
  ((%Equal.sym(U32, U32.from_nat(U32.to_nat(Tk.Val(v, two, 20))), Tk.Val(v, two, 20), Na.from.to(Tk.Val(v, two, 20))) : V.Holds(1n, 20, _, Y.Areas(two), Ls.At(1n+k, two), bs); Tk.read(bs, two, 1n+k, v, 20n, 20, sm, vw, {==}, {==}, {==})), (Tk.read(bs, two, 1n+k, v, 21n, 21, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, 1n+k, v, 22n, 22, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, 1n+k, v, 103n, G.At.ready(), sm, vw, {==}, {==}, {==}),
    (Tk.read(bs, two, 1n+k, v, 44n, 44, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, 1n+k, v, 45n, 45, sm, vw, {==}, {==}, {==}), Unit{}))))))

def holds(+m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +s: U32, +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(two)), +ha: L.Has.all(V.Un(Ls.Own(s), Y.Areas(two)), vs), +al: V.All(Ls.Cells(m, jo, se, rd, fc, rp), Y.Areas(two), s, bs), h: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs)) -> Ks.Holds(Ks.Six(U32.from_nat(m), jo, se, rd, fc, rp), n, vs, bs):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, Tuple{+e, Tuple{+f, _}}}}}}:
      +ps = Ls.Cells(m, jo, se, rd, fc, rp)
      ((Ls.link(45, rp, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), f), ((Ls.link(20, U32.from_nat(m), n, vs, bs, two, s, ps, r, fi, ha, al, {==}), a), ((Ls.link(21, jo, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), b), ((Ls.link(22, se, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), c),
        ((Ls.link(44, fc, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), e), ((Ls.link(G.At.ready(), rd, n, vs, bs, two, s, ps, r, fi, ha, al, {==}), d), Unit{}))))))

# LEMMA. y: the state after Kept.code
def same(+k: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +y: Me.St, +sl: Se.Small(1n+k), +r: L.Room(vs), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
    +hf: Ag.Still(La.Fixed.code(), Gr.U(1n+k), vs, bs), +hl: Ag.Still(G.Group.slice(La.Loads.code()), Gr.U(1n+k), vs, bs), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Ks.Same(bs, C.St.bs(y)):
  +n = Gr.U(1n+k)
  +m = Many(v, two)
  +fi = Ln.fine(two, sm)
  +w = Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, hf)
  +ha = Ls.near(k, two, tn, vs, w)
  +al = cells(k, two, bs, v, sm, vw)
  Ks.saved(U32.from_nat(m), Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 44), Tk.Val(v, two, 45), n, vs, bs, y,
    holds(m, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 44), Tk.Val(v, two, 45), n, vs, bs, two, Ls.At(1n+k, two), r, fi, ha, al, Ls.loads(m, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 44), Tk.Val(v, two, 45), n, vs, bs, two, Ls.At(1n+k, two), r, fi, ha, al, hl)), run)

# Links of the one and the other
# ------------------------------

# v: what the lane l sees in bs; u: what it sees in cs
def link(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +x: U32, sm: Sw.Small(two), +ks: Ks.Same(cs, bs), +hi: Li.Le(1n+i, 128n), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(cs, l, two, u), +h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  match sm:
    case Tuple{+f, _}:
      Sw.slot.link(cs, l, two, u, i, x, f, hi, uw, Ks.read(cs, bs, 0, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), x, ks, Sw.link.slot(bs, l, two, v, i, x, f, vw, h)))

# LEMMA. q: the number of the link, written out
def of.lane(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +ks: Ks.Same(cs, bs), +hi: Li.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, +uw: S.View.of(cs, l, two, u), h: N.Lane.link(bs, two, l, q, x)) -> S.Link.is(u, two, q, x):
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      %e : S.Link.is(u, two, _, x)
      link(bs, cs, two, l, v, u, i, x, sm, ks, hi, vw, uw, (%Equal.sym(U32, Gr.U(i), q, e) : S.Link.is(v, two, _, x); a))
