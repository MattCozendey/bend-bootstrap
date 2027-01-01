# The words of the state and the words that the first lane finds
# ==============================================================
#
# The state speaks of N.Started(two, ds), ds the buffers after Kept.code of ./lanes_lane.bend, and the pass of the first lane begins on bs, before it. Only eight words of control may differ. LEMMAS link, low and whole: all others are the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_marks_shown.bend as Mr
import ./lanes_now.bend as N
import ./lanes_open_now.bend as On
import ./lanes_owner_writes.bend as Lw
import ./lanes_first_back.bend as Fb
import ./lanes_first_kept.bend as Fk
import ./lanes_first_words.bend as Fw

def Xs() -> Data:
  List<&2, U32>

def Two() -> Kw.Places():
  [Kw.Place{0, Nil{}, [34, 38]}]

def Pl() -> Kw.Places():
  [Kw.Place{0, [0], [20, 21, 22, 44, 45, 103]}, Kw.Place{0, Nil{}, [34, 38]}]

def Ss(+two: Nat) -> Xs():
  Lw.Symbols(Lw.Rel(two), 0)

def Wrote(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Kw.Wrote(Pl(), Ss(two), bs, us)

def ours(+j: U32, +two: Nat, h: On.Ours(j)) -> Kw.At(Two(), 0, j, Ss(two)):
  match h:
    case Inl{+e}:
      Inl{({==}, Inl{e})}
    case Inr{+e}:
      Inl{({==}, Inr{Inl{e}})}

def start.of(+two: Nat, +ds: Mm.Buffers, +us: Mm.Buffers, h: On.Wrote(ds, us)) -> Kw.Wrote(Two(), Ss(two), ds, us):
  match h:
    case Inl{+e}:
      (%Equal.sym(Mm.Buffers, us, ds, e) : Kw.Wrote(Two(), Ss(two), ds, _) ; Kw.wrote.none(Two(), Ss(two), ds))
    case Inr{Tuple{+j, Tuple{+q, Tuple{o, +e}}}}:
      Kw.wrote.put(Two(), Ss(two), ds, 0, j, q, us, us, e, ours(j, two, o), Kw.wrote.none(Two(), Ss(two), us))

def kept.of(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, h: Fk.Wrote(two, bs, ds)) -> Wrote(two, bs, ds):
  Kw.wrote.left(Fk.Six(), Two(), Ss(two), bs, ds, h)

def start(+two: Nat, +ds: Mm.Buffers) -> Wrote(two, ds, N.Started(two, ds)):
  Kw.wrote.right(Fk.Six(), Two(), Ss(two), ds, N.Started(two, ds), start.of(two, ds, N.Started(two, ds), On.wrote(two, ds)))

# LEMMA
def wrote(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), Lw.Rel(two)), +h2: Bt.Vars.has(vs, G.Base(), 0), +run: {T.Code(L.Kept.code(), 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> Wrote(two, bs, N.Started(two, ds)):
  Kw.wrote.then(Pl(), Ss(two), bs, ds, N.Started(two, ds), kept.of(two, bs, ds, Fk.kept(two, vs, bs, ws, ds, h0, h1, h2, run)), start(two, ds))

def same(+w: Fw.Spot, +two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +m: {Fw.Misses(Pl(), w) == True{} : Bool}, +h: Wrote(two, bs, us)) -> {Me.Read(bs, 0, Fw.Addr(w, two)) == Me.Read(us, 0, Fw.Addr(w, two)) : Maybe<&2, U32>}:
  Equal.sym(Maybe<&2, U32>, Me.Read(us, 0, Fw.Addr(w, two)), Me.Read(bs, 0, Fw.Addr(w, two)), Fw.same(Pl(), w, two, 0, bs, us, sm, m, h))

# LEMMA
def link(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Pl(), Fw.Spot.link{q}) == True{} : Bool}, +h: Wrote(two, bs, us), e: S.Link.is(us, two, q, x)) -> S.Link.is(bs, two, q, x):
  Equal.trans(Maybe<&2, U32>, S.Link(bs, two, q), S.Link(us, two, q), Some{x}, same(Fw.Spot.link{q}, two, bs, us, sm, m, h), e)

def link.on(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Pl(), Fw.Spot.link{q}) == True{} : Bool}, +h: Wrote(two, bs, us), e: S.Link.is(bs, two, q, x)) -> S.Link.is(us, two, q, x):
  Equal.trans(Maybe<&2, U32>, S.Link(us, two, q), S.Link(bs, two, q), Some{x}, Fw.same(Pl(), Fw.Spot.link{q}, two, 0, bs, us, sm, m, h), e)

# LEMMA
def low(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +j: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Pl(), Fw.Spot.low{j}) == True{} : Bool}, +h: Wrote(two, bs, us), e: S.Control.is(us, j, x)) -> S.Control.is(bs, j, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, j), Me.Read(us, 0, j), Some{x}, same(Fw.Spot.low{j}, two, bs, us, sm, m, h), e)

# LEMMA. A whole buffer: the memory, the arrays or the program
def whole(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +c: U32, +k: {Fw.No.buffer(Pl(), c) == True{} : Bool}, +h: Wrote(two, bs, us)) -> Sc.Buffer.same(us, bs, c):
  Fw.whole(Pl(), Ss(two), bs, us, c, k, h)

def read(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +c: U32, +j: U32, +x: U32, +k: {Fw.No.buffer(Pl(), c) == True{} : Bool}, +h: Wrote(two, bs, us), e: {Me.Read(us, c, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, c, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, c, j), Me.Read(us, c, j), Some{x}, Fk.read.same(bs, us, c, j, whole(two, bs, us, c, k, h)), e)

# What the lane sees
# ------------------

# LEMMA. A link that the state has in the view of the first lane
def seen(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), +e: {Gr.U(i) == q : U32}, h: S.Link.is(v, two, q, x)) -> S.Link.is(us, two, q, x):
  Fb.from.slot(us, two, i, q, x, e, Mr.link.of(us, 0n, two, v, i, q, x, sm, vw, Equal.sym(U32, Gr.U(i), q, e), h))

def back(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), +e: {Gr.U(i) == q : U32}, +m: {Fw.Misses(Pl(), Fw.Spot.link{q}) == True{} : Bool}, +w: Wrote(two, bs, us), h: S.Link.is(v, two, q, x)) -> S.Link.is(bs, two, q, x):
  link(two, bs, us, q, x, sm, m, w, seen(two, us, v, i, q, x, sm, vw, e, h))
