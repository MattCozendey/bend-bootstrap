import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/takes_run.bend as Tr
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start.bend as Ws
import ./lanes_lane_reads.bend as Rd

# A lane that shows no offer and is not free gives nothing and takes nothing
# ==========================================================================
#
# The first part of Work.start (../../Machine/proofs/takes_text.bend) for a lane that left. It did not read the boards, or it did, and they say of it neither that it is free nor that it has an offer: its board may be an
# old one, which does not count. Then the part ends, and only some variables of its own are new.

def Xs() -> Data:
  List<&2, U32>

# at the end of the part, in ws. kn: what the lane still knows
def Ends(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +f: U32) -> Data:
  Hp.Ex(Xs(), ws => Gc.And({T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, Gc.And(Rd.Len(vs, ws), Gc.And(Bt.Vars.has(ws, G.Fc(), f), L.Has.all(kn, ws)))))

# it did not read them: nothing changes. w: its own board
def silent(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +f: U32, +w: U32, +hw: {V.Num(G.Board(G.V(G.Me()), G.K(0)), n, vs, bs) == Some{w} : Maybe<&2, U32>}, +e: {U32.and(w, 29) == 0 : U32}, +hf: Bt.Vars.has(vs, G.Fc(), f), +h: L.Has.all(kn, vs)) -> Ends(n, vs, bs, kn, f):
  (vs, (Ws.skips.of(vs, bs, n, w, hw, e), ({==}, (hf, h))))

# It read them
# ------------

# what the boards say of the lane l
def Quiet(+xs: Xs(), +l: Nat) -> Data:
  Gc.And({As.Free(Gr.Nth(l, xs)) == False{} : Bool}, {As.Open(Gr.Nth(l, xs)) == 0n : Nat})

# all that ../../Machine/proofs/takes_text.bend asks. p: the parked place
def Read(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32) -> Data:
  Gc.And(Gc.And(As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), As.Yes(Nat.is_lt(l, 64n))), Gc.And(Gc.And(Bt.Knows(vs, bs, two, l, b, e), Bt.Board.read(vs, xs)), Gc.And(Gc.And(Bt.Vars.has(vs, G.Fc(), Gr.U(f)), Bt.Vars.has(vs, G.Aside(), p)),
    Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)))))

def none(+xs: Xs(), +l: Nat, +o: {As.Open(Gr.Nth(l, xs)) == 0n : Nat}) -> {As.Gives(xs, l) == 0n : Nat}:
  %Equal.sym(Nat, As.Open(Gr.Nth(l, xs)), 0n, o) : {Nat.min(_, Nat.sub(As.Frees(xs), As.Opens(As.First(l, xs)))) == 0n : Nat}
  {==}

def stays(+xs: Xs(), +l: Nat, +p: U32, +o: {As.Free(Gr.Nth(l, xs)) == False{} : Bool}) -> {X.Goes(xs, l, p) == False{} : Bool}:
  %Equal.sym(Bool, As.Free(Gr.Nth(l, xs)), False{}, o) : {U32.is_ne(U32.or(Gr.U(l), p), 0) && (_ && Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs))) == False{} : Bool}
  K.and.f(U32.is_ne(U32.or(Gr.U(l), p), 0))

def Stays(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +f: Nat) -> Type:
  Sigma<Xs(), ws => {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, 0n))) & Bt.Vars.but(X.First.vars(), vs, ws)>

def few(+xs: Xs(), +l: Nat, +o: {As.Open(Gr.Nth(l, xs)) == 0n : Nat}) -> As.Yes(Nat.is_le(As.Open(Gr.Nth(l, xs)), 4n)):
  %Equal.sym(Nat, As.Open(Gr.Nth(l, xs)), 0n, o) : As.Yes(Nat.is_le(_, 4n))
  {==}

def taken(+xs: Xs(), +l: Nat, +o: {As.Free(Gr.Nth(l, xs)) == False{} : Bool}) -> {As.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}:
  %Equal.sym(Bool, As.Free(Gr.Nth(l, xs)), False{}, o) : {_ && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}
  {==}

def works(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, q: Quiet(xs, l), h: Read(vs, bs, two, l, b, e, xs, f, p, w)) -> Stays(vs, bs, l, f):
  match q h:
    case Tuple{+q0, +q1} Tuple{Tuple{+h64, +hl}, Tuple{Tuple{+hk, +hb}, Tuple{Tuple{+hf, +hp}, Tuple{+hs, +hw}}}}:
      +g0 = none(xs, l, q1)
      %g0 : Sigma<Xs(), ws => {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, _))) & Bt.Vars.but(X.First.vars(), vs, ws)>
      %stays(xs, l, p, q0) : X.Outcome(_, vs, bs, bs, two, l, b, f, xs)
      Tr.works()(vs)(bs)(bs)(two)(l)(b)(e)(xs)(f)(p)(w)(h64)(hl)(few(xs, l, q1))(taken(xs, l, q0))(hk)(hb)(hf)(hp)(hs)(hw)(%Equal.sym(Nat, As.Gives(xs, l), 0n, g0) : {Bt.Marked(_, f, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}; {==})

def one(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +f: Nat, +ws: Xs(), +i: U32, +x: U32, +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, +h: Bt.Vars.has(vs, i, x), +no: {Bt.Numbers.has(X.First.vars(), i) == False{} : Bool}, p: Stays(vs, bs, l, f)) -> Bt.Vars.has(ws, i, x):
  match p:
    case (+us, (go, (_, but))):
      %Rd.same(T.Code(X.First(), Gr.U(l), vs, bs), us, ws, bs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(X.First.vars(), vs, us, i, x, but, h, no)

def keeps(kn: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +ws: Xs(), +q: Quiet(xs, l), +g: Read(vs, bs, two, l, b, e, xs, f, p, w), +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>},
    h: L.Has.all(kn, vs), n: L.Sets.not(kn, X.First.vars())) -> L.Has.all(kn, ws):
  match kn h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h0, h1} Tuple{n0, n1}:
      (one(vs, bs, l, f, ws, i, x, run, h0, n0, works(vs, bs, two, l, b, e, xs, f, p, w, q, g)), keeps(rest, vs, bs, two, l, b, e, xs, f, p, w, ws, q, g, run, h1, n1))

def zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, zero(p))

def ends(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +kn: L.Sets(), +q: Quiet(xs, l), +g: Read(vs, bs, two, l, b, e, xs, f, p, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars()), s: Stays(vs, bs, l, f)) -> Ends(Gr.U(l), vs, bs, kn, Gr.U(f)):
  match s:
    case (+ws, (+run, (+hf, _))):
      (ws, (run, (Le.lens(X.First(), {==})(Gr.U(l))(vs)(bs)(ws)(bs)(run), ((%zero(f) : Bt.Vars.has(ws, G.Fc(), Gr.U(_)); hf), keeps(kn, vs, bs, two, l, b, e, xs, f, p, w, ws, q, g, run, h, n)))))

# LEMMA. kn speaks of no variable of this part
def reads(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +kn: L.Sets(), +q: Quiet(xs, l), +g: Read(vs, bs, two, l, b, e, xs, f, p, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars())) -> Ends(Gr.U(l), vs, bs, kn, Gr.U(f)):
  ends(vs, bs, two, l, b, e, xs, f, p, w, kn, q, g, h, n, works(vs, bs, two, l, b, e, xs, f, p, w, q, g))
