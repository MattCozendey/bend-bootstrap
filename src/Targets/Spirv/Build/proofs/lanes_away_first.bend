# The first part of Work.start for a lane that parked its place and takes nothing
# ==============================================================================
#
# As the first part of ./lanes_ended_pass.bend, for any parked place p.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/takes_run.bend as Tr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_lane_reads.bend as Rd
import ./lanes_left_quiet.bend as Lq

def Xs() -> Data:
  List<&2, U32>

def Ends(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +kn: L.Sets(), +f: U32) -> Data:
  Hp.Ex(Xs(), ws => Gc.And({T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Gc.And(Rd.Len(vs, ws), Gc.And(Bt.Vars.has(ws, G.Fc(), f), L.Has.all(kn, ws)))))

# how many it gives, and that it takes none
def Gives(+xs: Xs(), +l: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +p: U32) -> Data:
  Gc.And(Gc.And(As.Yes(Nat.is_le(As.Open(Gr.Nth(l, xs)), 4n)), {As.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}), Gc.And({X.Goes(xs, l, p) == False{} : Bool}, {Bt.Marked(As.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}))

def works(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, g: Gives(xs, l, f, bs, two, cs, p), h: Lq.Read(vs, bs, two, l, b, e, xs, f, p, w)) -> X.Stays(vs, bs, cs, l, f, xs):
  match g h:
    case Tuple{Tuple{+o4, +fr}, Tuple{+q0, +mk}} Tuple{Tuple{+h64, +hl}, Tuple{Tuple{+hk, +hb}, Tuple{Tuple{+hf, +hp}, Tuple{+hs, +hw}}}}:
      %q0 : X.Outcome(_, vs, bs, cs, two, l, b, f, xs)
      Tr.works()(vs)(bs)(cs)(two)(l)(b)(e)(xs)(f)(p)(w)(h64)(hl)(o4)(fr)(hk)(hb)(hf)(hp)(hs)(hw)(mk)

def one(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Xs(), +l: Nat, +f: Nat, +ws: Xs(), +i: U32, +x: U32, +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Bt.Vars.has(vs, i, x), +no: {Bt.Numbers.has(X.First.vars(), i) == False{} : Bool}, p: X.Stays(vs, bs, cs, l, f, xs)) -> Bt.Vars.has(ws, i, x):
  match p:
    case (+us, (go, (_, but))):
      %Rd.same(T.Code(X.First(), Gr.U(l), vs, bs), us, ws, cs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(X.First.vars(), vs, us, i, x, but, h, no)

def keeps(kn: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +ws: Xs(), +q: Gives(xs, l, f, bs, two, cs, p), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, p, w), +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    h: L.Has.all(kn, vs), n: L.Sets.not(kn, X.First.vars())) -> L.Has.all(kn, ws):
  match kn h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h0, h1} Tuple{n0, n1}:
      (one(vs, bs, cs, xs, l, f, ws, i, x, run, h0, n0, works(vs, bs, cs, two, l, b, e, xs, f, p, w, q, g)), keeps(rest, vs, bs, cs, two, l, b, e, xs, f, p, w, ws, q, g, run, h1, n1))

def ends(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +kn: L.Sets(), +q: Gives(xs, l, f, bs, two, cs, p), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, p, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars()), s: X.Stays(vs, bs, cs, l, f, xs)) -> Ends(Gr.U(l), vs, bs, cs, kn, Gr.U(Nat.add(f, As.Gives(xs, l)))):
  match s:
    case (+ws, (+run, (+hf, _))):
      (ws, (run, (Le.lens(X.First(), {==})(Gr.U(l))(vs)(bs)(ws)(cs)(run), (hf, keeps(kn, vs, bs, cs, two, l, b, e, xs, f, p, w, ws, q, g, run, h, n)))))

# LEMMA. kn speaks of no variable of this part
def reads(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +kn: L.Sets(), +q: Gives(xs, l, f, bs, two, cs, p), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, p, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars())) -> Ends(Gr.U(l), vs, bs, cs, kn, Gr.U(Nat.add(f, As.Gives(xs, l)))):
  ends(vs, bs, cs, two, l, b, e, xs, f, p, w, kn, q, g, h, n, works(vs, bs, cs, two, l, b, e, xs, f, p, w, q, g))

# it did not read the boards
def silent(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +kn: L.Sets(), +f: Nat, +gv: Nat, e1: {bs == cs : Mm.Buffers}, e2: {0n == gv : Nat}, h: Lq.Ends(n, vs, bs, kn, Gr.U(f))) -> Ends(n, vs, bs, cs, kn, Gr.U(Nat.add(f, gv))):
  %e1 : Ends(n, vs, bs, _, kn, Gr.U(Nat.add(f, gv)))
  %e2 : Ends(n, vs, bs, bs, kn, Gr.U(Nat.add(f, _)))
  %Equal.sym(Nat, Nat.add(f, 0n), f, Lq.zero(f)) : Ends(n, vs, bs, bs, kn, Gr.U(_))
  h

