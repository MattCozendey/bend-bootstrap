# The cells of a lane that gave its work up
# =========================================
#
# The lane 1 + k wrote one word of the record id (Gt.First, the memory ds), and then only words of its own slice. In the cells (Told) the word is new. LEMMA step: the step of ./lanes_rest.bend, from u before to w after the save. LEMMA told: what
# is new is told. LEMMA room: the space of the lane rests, as it did before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_alike.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as As2
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_two.bend as Gt
import ./lanes_holds.bend as H
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_idle.bend as Id
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_told_only.bend as To
import ./lanes_rest_walk.bend as Wk
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

# the cells after the turn
def Told(+id: Nat, +b: Bool, +cl: S.Cells) -> S.Cells:
  To.With(Gt.Rc(id, b), cl)

# WHAT IS KNOWN of the cells before, and of the record
def Has(+g: N.Prog, +cl: S.Cells, +u: Mm.Buffers, +id: Nat, +b: Bool, +t: U32) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cl), N.Cells.real(N.Prog.layout(g), u, cl)), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cl), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cl))), Gc.And(Re.Memory.fits(u), Gc.And(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), S.Note.is(u, id, Gp.Later(b), t)))))

# a memory with the shared words of ds
def Rest(+ds: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Mm.Buffers.at(w, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}

def later(b: Bool) -> Gc.Le(1n+U32.to_nat(Gp.Later(b)), Nat.double(S.Record.words())):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def size(+id: Nat, +b: Bool, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, tw: Sv.Twin(u, bs), +a: Gt.First(id, b, bs, ds), +r: Rest(ds, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  match tw:
    case Tuple{+ks, _}:
      Equal.trans(Mu(), W.Size(w, 1), W.Size(ds, 1), W.Size(u, 1), Ak.size.same(w, ds, 1, r), Equal.trans(Mu(), W.Size(ds, 1), W.Size(bs, 1), W.Size(u, 1), W.size(bs, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, ds, 1, a), Ks.size(u, bs, 1, ks)))

def note(+id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +a: Gt.First(id, b, bs, ds), +r: Rest(ds, w)) -> S.Note.is(w, id, Gp.Later(b), 1):
  +j = U32.add(Ls.At(id), Gp.Later(b))
  Equal.trans(Mu(), Me.Read(w, 1, j), Me.Read(ds, 1, j), Some{1}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), c => W.Read.at(c, j), Mm.Buffers.at(w, 1), Mm.Buffers.at(ds, 1), r), W.there(bs, 1, j, 1, ds, a))

def recs(+g: N.Prog, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +a: Gt.First(id, b, bs, ds), +r: Rest(ds, w), h: Has(g, cl, u, id, b, t)) -> Re.Recs.now(Gt.Rc(id, b), cl, u, w):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+nt, +wt}}}}:
      ((nt, later(b)), (((t, wt), note(id, b, bs, ds, w, a, r)), Unit{}))

def fits.at(+u: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Re.Memory.fits(u)) -> Re.Memory.fits(w):
  match h:
    case Tuple{+n, Tuple{+a, +c}}:
      (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, e, a), c))

def ends(l: Nat, +g: N.Prog, +cs2: S.Cells, +w: Mm.Buffers, +h: Gc.Le(1n, l)) -> Re.Ends.right(l, g, cs2, w):
  match l h:
    case 0n h:
      K.ff(Re.Ends.right(0n, g, cs2, w), h)
    case 1n+_ _:
      Unit{}

# LEMMA. l: a lane from 1 on
def step(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +l1: Gc.Le(1n, l), +ro: Re.Room(N.Prog.two(g)), +lf: Re.Links.fine(ls), +tw: Sv.Twin(u, bs), +a: Gt.First(id, b, bs, ds), +r: Rest(ds, w), k: Sa.Keeps(Re.Zones(g, l, cl, Gt.Rc(id, b), ls, Nil{}), u, w), +h: Has(g, cl, u, id, b, t)) ->
  Re.Step(g, l, Gt.Rc(id, b), ls, Nil{}, cl, Told(id, b, cl), u, w):
  ((+fi, _), ((od, fw), (+mf, _))) = h
  To.step(g, l, Gt.Rc(id, b), ls, cl, u, w, hl, ro, k, fi, od, fw, recs(g, id, b, t, cl, u, bs, ds, w, a, r, h), lf, ends(l, g, Told(id, b, cl), w, l1), fits.at(u, w, size(id, b, u, bs, ds, w, tw, a, r), mf))

# LEMMA
def told(+g: N.Prog, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +tw: Sv.Twin(u, bs), +a: Gt.First(id, b, bs, ds), +r: Rest(ds, w), +h: Has(g, cl, u, id, b, t)) -> Al.Told.new(g, Gt.Rc(id, b), cl, Told(id, b, cl), w):
  ((_, +re), (_, (+mf, _))) = h
  +sz = {size(id, b, u, bs, ds, w, tw, a, r) : {W.Size(w, 1) == W.Size(u, 1) : Mu()}}
  To.new(g, Gt.Rc(id, b), cl, u, w, sz, re, recs(g, id, b, t, cl, u, bs, ds, w, a, r, h), fits.at(u, w, sz, mf))

# Its own space
# -------------

# another lane, which could have written the record as well
def Else(k: Nat) -> Nat:
  match k:
    case 0n:
      2n
    case 1n+_:
      1n

def else.not(k: Nat) -> {Nat.is_eq(Else(k), 1n+k) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def else.fit(k: Nat) -> Gc.Le(1n+Else(k), 64n):
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def else.one(k: Nat) -> Gc.Le(1n, Else(k)):
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def watched(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +s: S.Space, +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +a: Gt.First(id, b, bs, ds), +ei: Ap.Of(ss, 1n+k, s), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, ds, 1), +h: Has(g, S.Cells{m, shown, ns, ss}, u, id, b, t)) ->
  Id.Watched(m, S.Puts.on(To.Puts(Gt.Rc(id, b)), m), v, x, As2.Watch(s)):
  ((_, +re), _) = h
  +l = Else(k)
  +rs = Gt.Rc(id, b)
  +cl = {S.Cells{m, shown, ns, ss} : S.Cells}
  +m2 = S.Puts.on(To.Puts(rs), m)
  +st = {step(g, l, Nil{}, id, b, t, cl, u, bs, ds, ds, else.fit(k), else.one(k), ro, Unit{}, tw, a, {==}, Gt.told.keeps(g, l, cl, id, b, u, bs, ds, tw, a), h) : Re.Step(g, l, rs, Nil{}, Nil{}, cl, S.Cells{m2, shown, ns, ss}, u, ds)}
  Id.watched(g, l, rs, Nil{}, Nil{}, m, shown, ns, ss, m2, shown, ns, ss, u, ds, 1n+k, s, v, x, else.not(k), ei, Ta.world(g, l, rs, Nil{}, Nil{}, m, shown, ns, ss, m2, shown, ns, ss, u, ds, Wk.setting(g, l, rs, Nil{}, Nil{}, m, shown, ns, ss, m2, shown, ns, ss, u, ds, st, re)), ev, ex)

# LEMMA
def room(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +s: S.Space, +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +a: Gt.First(id, b, bs, ds), +ei: Ap.Of(N.Cells.lanes(cl), 1n+k, s), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, ds, 1), +lo: Id.Low(v, x), +h: Has(g, cl, u, id, b, t), r: N.Room.rests(N.Prog.nums(g), cl, v, s)) ->
  N.Room.rests(N.Prog.nums(g), Told(id, b, cl), x, s):
  match cl ei h r:
    case S.Cells{+m, +shown, +ns, +ss} +ei +h r:
      Id.rests(N.Prog.nums(g), m, shown, ns, ss, S.Puts.on(To.Puts(Gt.Rc(id, b)), m), shown, ns, ss, v, x, s, lo, watched(g, k, id, b, t, m, shown, ns, ss, u, bs, ds, v, x, s, ro, tw, a, ei, ev, ex, h), r)

# The slice
# ---------

# the word p of its slice is the same in each view, and after the write of the record
def word(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), +w: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}) -> {Me.Read(v1, 0, Gr.U(p)) == Me.Read(a, 0, Gr.U(p)) : Mu()}:
  +m = {Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Mu()}
  Equal.trans(Mu(), Me.Read(v1, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), W.other(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, v1, 0, Gr.U(p), w, {==}),
    Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), m, Me.Read(a, 0, Gr.U(p)), Kb.in.view(v, u, l, two, p, lt, vv), Equal.sym(Mu(), Me.Read(a, 0, Gr.U(p)), m, Kb.in.view(a, u, l, two, p, lt, va))))

def low(n: Nat, +two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), +w: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}) -> S.Words.both(n, a, 0, 0n, v1, 0, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.sym(Mu(), Me.Read(v1, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), word(two, l, id, b, u, a, v, v1, p, K.le.lt(p, Sl.Slice.size(two), hn), va, vv, w)), low(p, two, l, id, b, u, a, v, v1, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), va, vv, w))
