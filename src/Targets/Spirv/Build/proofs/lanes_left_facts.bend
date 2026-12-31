import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_decide_left.bend as Dl
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_moves.bend as Lm
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# What the runs of a lane that leaves ask of its variables, and of the first lane
# ===============================================================================
#
# The premises that ./lanes_left_found.bend and ./lanes_left_owned.bend have in common, from the parts of Decides (./lanes_lane.bend) and the words of the state. The lane is 1 + k. bs: the memory that it reads; cs: the one of which the
# state speaks (Same of ./lanes_kept_same.bend).

def Xs() -> Data:
  List<&2, U32>

# WHAT DECIDES SAYS OF THE LANE. b: the bank that it reads
def Decided(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(1n+k), Sw.Small(two))), Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), Bt.Vars.has(vs, G.Bank(), Me.Bit(b)))), Gc.And(Gc.And(L.Has.all(Ls.Zeros(), vs), Gc.And(Bt.Vars.has(vs, G.Goes(), 0), Bt.Vars.has(vs, G.Again(), 0))),
    Gc.And(Gc.And({Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), Gc.And(Ag.Still(La.Fixed.code(), Gr.U(1n+k), vs, bs), Gc.And(Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs), Ag.Still(G.Group.slice(La.Loads.code()), Gr.U(1n+k), vs, bs)))))))

# WHAT THE FIRST LANE SAID, in cs. p: the pieces, f: how many lanes are free, w: how many lanes there were
def First(+two: Nat, +b: Bool, +cs: Mm.Buffers, +p: U32, +f: U32, +w: U32) -> Data:
  Gc.And(S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), Gc.And(S.Link.is(cs, two, U32.add(G.At.free.said(), Me.Bit(b)), f), S.Link.is(cs, two, U32.add(G.At.width(), Me.Bit(b)), w)))

def said(+two: Nat, +b: Bool, +cs: Mm.Buffers, +i: U32, +x: U32, h: S.Link.is(cs, two, U32.add(i, Me.Bit(b)), x)) -> {Me.Read(cs, 0, Dt.Said(Y.Halves(two), i, b)) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Nat, Nat.double(Y.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : {Me.Read(cs, 0, U32.add(Gr.U(_), U32.add(i, Me.Bit(b)))) == Some{x} : Maybe<&2, U32>}
  h

# The links of the entries
# ------------------------

def cells(+k: Nat, +j: Nat, +two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +a20: S.Link.is(v, two, 20, Gr.U(1n+j)), +a44: S.Link.is(v, two, 44, Gr.U(1n+j))) -> V.All(Ls.Cells(1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), Y.Areas(two), Ls.At(1n+k, two), cs):
  ((%Equal.sym(U32, U32.from_nat(1n+j), Gr.U(1n+j), Nu.u32.from(1n+j)) : V.Holds(1n, 20, _, Y.Areas(two), Ls.At(1n+k, two), cs); Tk.at(cs, two, 1n+k, v, 20n, 20, Gr.U(1n+j), sm, vw, {==}, a20, {==})), (Tk.read(cs, two, 1n+k, v, 21n, 21, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 1n+k, v, 22n, 22, sm, vw, {==}, {==}, {==}), (Tk.read(cs, two, 1n+k, v, 103n, G.At.ready(), sm, vw, {==}, {==}, {==}),
    (Tk.at(cs, two, 1n+k, v, 44n, 44, Gr.U(1n+j), sm, vw, {==}, a44, {==}), (Tk.read(cs, two, 1n+k, v, 45n, 45, sm, vw, {==}, {==}, {==}), Unit{}))))))

def told(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), w: L.Has.all(Lv.Where(1n+k, two, tn), vs)) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(1n+k, two), b), Ln.Areas(Ln.Halves(two))), vs):
  match w:
    case Tuple{_, Tuple{+w2, Tuple{_, Tuple{_, Tuple{+w5, _}}}}}:
      ((%Equal.sym(U32, A.Real(A.Wrd{1n, 0}, Y.Areas(two)), Gr.U(Sl.Slice.links(two)), Fs.rel(two)) : Bt.Vars.has(vs, G.Rel(), _); w5), (w2, (bk, Unit{})))

# LEMMA. THE VARIABLES. v: what the lane sees in cs, with 1 + j entries
def sets(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ks: Ks.Same(bs, cs), +hp: S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +vw: S.View.of(cs, 1n+k, two, v), +a20: S.Link.is(v, two, 20, Gr.U(1n+j)), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), d: Decided(k, two, tn, b, vs, bs)) ->
    L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs):
  match d:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{Tuple{+st, Tuple{+ru, +bk}}, Tuple{Tuple{+z, _}, Tuple{Tuple{+c2, +c4}, Tuple{+hf, Tuple{+hw, +hl}}}}}}:
      +r = Le.room(vs, en)
      +fi = Ln.fine(two, sm)
      +wh = Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, hf)
      +hb = {Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.pieces(), Me.Bit(b))), p, ks, hp) : S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p)}
      +pv = Ln.told(G.At.pieces(), vs, bs, two, Ln.Halves(two), Ln.Start(1n+k, two), Gr.U(1n+k), b, p, Ln.halves(two), fi, r, told(k, two, tn, b, vs, bk, wh), hb)
      +ps = Ls.Cells(1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45))
      Ls.sets(k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45), vs, bs, sl, r, fi, c2, c4, pv, st, ru, bk, z, hf, hw, hl, Lm.all(ps, Y.Areas(two), Ls.At(1n+k, two), bs, cs, ks, cells(k, j, two, cs, v, sm, vw, a20, a44)))

# The start of the room
# ---------------------

def First.word(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => {Me.Read(v, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>})

def word.of(+two: Nat, +l: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +g: {Me.Read(v, 0, Gr.U(40n)) == Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(40n))) : Maybe<&2, U32>}, h: Sigma<&2, &2, U32, x => {Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(40n))) == Some{x} : Maybe<&2, U32>}>) -> First.word(v):
  match h:
    case Tuple{+x, +e}:
      (x, Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 40), Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(40n))), Some{x}, g, e))

# LEMMA
def word(+two: Nat, +l: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, sm: Sw.Small(two), vw: S.View.of(cs, l, two, v)) -> First.word(v):
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, Tuple{+s, +o}}:
      +lt = {K.le.lt(40n, Sl.Slice.size(two), {==}) : {Nat.is_lt(40n, Sl.Slice.size(two)) == True{} : Bool}}
      word.of(two, l, cs, v, Sc.words.at(Sl.Slice.size(two), v, cs, Ln.Start(l, two), 40n, lt, w), Sw.there.word(v, cs, cs, Ln.Start(l, two), Sl.Slice.size(two), 40n, f, g, lt, w, s, {==}))
