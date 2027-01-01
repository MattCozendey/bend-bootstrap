# Two runs of Halt
# ================
#
# The first lane stops the others from two memories v and u, with the same words where Halt reads (Hr.Vals of ./lanes_halt_run.bend).
#
#   LEMMA one    a run that is there says what it leaves
#   LEMMA word   what is the same before is the same behind, and what Halt writes is the same
#   LEMMA ctl    so for the registers of the lane

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/writes.bend as Wr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Sa
import ./lanes_halts_near.bend as Ne
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# a run of Halt by the first lane, from v to c
def One(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs()) -> Data:
  Gc.And(Hr.Ready(q, vs, v, two, n, 0, m, pc, wi), Gc.And(Hr.Done(q, vs, v, two, n, 0, m, pc, wi, c), V.All(R.State.ps(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, c)))

def same.ends(+n: U32, +ws: List<&2, U32>, +a: Bs(), +b: Bs(), +h: {Some{Me.St{ws, a}} == Some{Me.St{ws, b}} : Maybe<&2, Me.St>}) -> {a == b : Bs()}:
  Equal.cong(Maybe<&2, Me.St>, Bs(), x => C.St.bs(Maybe.default(&2, Me.St, x, Me.St{Nil{}, a})), Some{Me.St{ws, a}}, Some{Me.St{ws, b}}, h)

def one.pair(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +r: Hr.Ready(q, vs, v, two, n, 0, m, pc, wi), +d: Hr.Done(q, vs, v, two, n, 0, m, pc, wi, c),
  g: Sigma<&2, &2, Bs(), c2 => K.P2(Hr.Done(q, vs, v, two, n, 0, m, pc, wi, c2), V.All(R.State.ps(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, c2))>) -> One(q, vs, two, n, m, pc, wi, v, c):
  (+c2, (+d2, +al)) = g
  +ws = Le.Puts(V.Un(R.State.us(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs)
  +e = {same.ends(n, ws, c2, c, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, c2}}, T.Code(Hr.Part(), n, vs, v), Some{Me.St{ws, c}}, Equal.sym(Maybe<&2, Me.St>, T.Code(Hr.Part(), n, vs, v), Some{Me.St{ws, c2}}, d2), d)) : {c2 == c : Bs()}}
  (r, (d, (%e : V.All(R.State.ps(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, _); al)))

# LEMMA: a run that is there says what it leaves
def one(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +sm: Sw.Small(two), +r: Hr.Ready(q, vs, v, two, n, 0, m, pc, wi), +d: Hr.Done(q, vs, v, two, n, 0, m, pc, wi, c)) -> One(q, vs, two, n, m, pc, wi, v, c):
  match q r d:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +r +d:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      one.pair(q0, vs, two, n, m, pc, wi, v, c, r, d, Hr.got(q0, vs, v, two, n, 0, m, pc, wi, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 17), r, Mw.misses(Hr.Before(q0), 0n, 17, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), {==}, {==}, {==})))

# the word is one that Halt writes, or none that it names
def Sure(f: Maybe<&2, Ar.Val>, +b: Bool) -> Bool:
  match f:
    case Some{_}:
      True{}
    case None{}:
      b

def free.stays(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +k: Nat, +j: U32, +sm: Sw.Small(two), +b: {Ar.Buf(Ln.Areas(Ln.Halves(two)), k) == 0 : U32}, +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), k, j) == True{} : Bool}, +fr: {Mw.Free(Hr.Before(q), k, j, Ln.Areas(Ln.Halves(two))) == True{} : Bool}, h: One(q, vs, two, n, m, pc, wi, v, c)) -> {Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}:
  (r, (d, _)) = h
  K.p2.fst({Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}, {Wr.Size(c, 0) == Wr.Size(v, 0) : Mu()}, Hr.kept(q, vs, v, two, n, 0, m, pc, wi, c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j), r, d, Mw.misses(Hr.Before(q), k, j, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), g, b, fr)))

def put.says(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +k: Nat, +j: U32, +x: Ar.Val, +b: {Ar.Buf(Ln.Areas(Ln.Halves(two)), k) == 0 : U32}, +f: {V.Find(R.State.ps(Hr.After(q, 0, m, pc, wi)), k, j) == Some{x} : Maybe<&2, Ar.Val>}, h: One(q, vs, two, n, m, pc, wi, v, c)) -> {Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Some{Ar.Real(x, Ln.Areas(Ln.Halves(two)))} : Mu()}:
  (_, (_, al)) = h
  %b : {Me.Read(c, _, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Some{Ar.Real(x, Ln.Areas(Ln.Halves(two)))} : Mu()}
  K.p2.fst({Me.Read(c, Ar.Buf(Ln.Areas(Ln.Halves(two)), k), Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Some{Ar.Real(x, Ln.Areas(Ln.Halves(two)))} : Mu()}, {Ar.Has(Ln.Areas(Ln.Halves(two)), k, j) == True{} : Bool}, V.find(R.State.ps(Hr.After(q, 0, m, pc, wi)), k, j, x, Ln.Areas(Ln.Halves(two)), 0, c, al, f))

def word.if(f: Maybe<&2, Ar.Val>, +q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +k: Nat, +j: U32, +sm: Sw.Small(two), +b: {Ar.Buf(Ln.Areas(Ln.Halves(two)), k) == 0 : U32}, +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), k, j) == True{} : Bool}, +e: {V.Find(R.State.ps(Hr.After(q, 0, m, pc, wi)), k, j) == f : Maybe<&2, Ar.Val>}, +fr: {Sure(f, Mw.Free(Hr.Before(q), k, j, Ln.Areas(Ln.Halves(two)))) == True{} : Bool}, +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: {Me.Read(u, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}) -> {Me.Read(d, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}:
  match f:
    case Some{+x}:
      Equal.trans(Mu(), Me.Read(d, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Some{Ar.Real(x, Ln.Areas(Ln.Halves(two)))}, Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), put.says(q, vs, two, n, m, pc, wi, u, d, k, j, x, b, e, i), Equal.sym(Mu(), Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Some{Ar.Real(x, Ln.Areas(Ln.Halves(two)))}, put.says(q, vs, two, n, m, pc, wi, v, c, k, j, x, b, e, h)))
    case None{}:
      Equal.trans(Mu(), Me.Read(d, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Me.Read(u, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), free.stays(q, vs, two, n, m, pc, wi, u, d, k, j, sm, b, g, fr, i),
        Equal.trans(Mu(), Me.Read(u, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), o, Equal.sym(Mu(), Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)), free.stays(q, vs, two, n, m, pc, wi, v, c, k, j, sm, b, g, fr, h))))

# LEMMA: a word that is as in v before, is as in c behind
def word(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +k: Nat, +j: U32, +sm: Sw.Small(two), +b: {Ar.Buf(Ln.Areas(Ln.Halves(two)), k) == 0 : U32}, +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), k, j) == True{} : Bool}, +fr: {Sure(V.Find(R.State.ps(Hr.After(q, 0, m, pc, wi)), k, j), Mw.Free(Hr.Before(q), k, j, Ln.Areas(Ln.Halves(two)))) == True{} : Bool}, +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: {Me.Read(u, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(v, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}) -> {Me.Read(d, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) == Me.Read(c, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, k, j)) : Mu()}:
  word.if(V.Find(R.State.ps(Hr.After(q, 0, m, pc, wi)), k, j), q, vs, two, n, m, pc, wi, v, c, u, d, k, j, sm, b, g, {==}, fr, h, i, o)

def link(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +k: Nat, +sm: Sw.Small(two), +g: {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(k)) == True{} : Bool}, +fr: {Sure(V.Find(R.State.ps(Hr.After(q, 0, m, pc, wi)), 1n, Gr.U(k)), Mw.Free(Hr.Before(q), 1n, Gr.U(k), Ln.Areas(Ln.Halves(two)))) == True{} : Bool}, +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: {S.Link(u, two, Gr.U(k)) == S.Link(v, two, Gr.U(k)) : Mu()}) -> {S.Link(d, two, Gr.U(k)) == S.Link(c, two, Gr.U(k)) : Mu()}:
  %Sa.addr(two, k) : {Me.Read(d, 0, _) == Me.Read(c, 0, _) : Mu()}
  word(q, vs, two, n, m, pc, wi, v, c, u, d, 1n, Gr.U(k), sm, {==}, g, fr, h, i, (%Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(k)), U32.add(Gr.U(Gp.Slice.links(two)), Gr.U(k)), Sa.addr(two, k)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}; o))

# LEMMA: the registers
def ctl(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +sm: Sw.Small(two), +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: Ne.Ctl(v, u)) -> Ne.Ctl(c, d):
  match q h i:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h +i:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 63, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 47n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 62, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 46n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 61, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 45n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 60, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 44n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 59, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 43n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 58, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 42n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 57, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 41n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 56, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 40n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 55, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 39n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 54, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 38n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 53, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 37n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 52, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 36n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 51, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 35n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 50, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 34n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 49, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 33n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 48, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 32n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 47, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 31n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 46, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 30n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 45, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 29n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 44, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 28n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 43, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 27n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 42, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 26n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 41, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 25n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 40, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 24n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 39, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 23n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 38, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 22n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 37, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 21n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 36, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 20n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 35, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 19n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 34, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 18n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 33, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 17n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 32, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 16n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 31, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 15n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 30, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 14n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 29, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 13n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 28, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 12n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 27, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 11n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 26, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 10n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 25, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 9n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 24, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 8n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 23, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 7n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 22, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 6n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 21, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 5n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 20, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 4n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 19, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 3n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 18, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 2n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 17, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 1n, {==}, o)), (word(q0, vs, two, n, m, pc, wi, v, c, u, d, 0n, 16, sm, {==}, {==}, {==}, h, i, Ne.ctl(v, u, 0n, {==}, o)), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def other(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +k: U32, +e: {Sp.Spares(Hr.Part(), k) == True{} : Bool}, +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: Sc.Buffer.same(u, v, k)) -> Sc.Buffer.same(d, c, k):
  (_, (d1, _)) = h
  (_, (d2, _)) = i
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(d, k), Mm.Buffers.at(u, k), Mm.Buffers.at(c, k), Sa.others(q, vs, u, two, n, 0, m, pc, wi, d, k, d2, e),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, k), Mm.Buffers.at(v, k), Mm.Buffers.at(c, k), o, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c, k), Mm.Buffers.at(v, k), Sa.others(q, vs, v, two, n, 0, m, pc, wi, c, k, d1, e))))

def size(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), +o: {Wr.Size(u, 1) == Wr.Size(v, 1) : Mu()}) -> {Wr.Size(d, 1) == Wr.Size(c, 1) : Mu()}:
  (_, (d1, _)) = h
  (_, (d2, _)) = i
  Equal.trans(Mu(), Wr.Size(d, 1), Wr.Size(u, 1), Wr.Size(c, 1), Sa.size.same(u, d, 1, Sa.others(q, vs, u, two, n, 0, m, pc, wi, d, 1, d2, {==})),
    Equal.trans(Mu(), Wr.Size(u, 1), Wr.Size(v, 1), Wr.Size(c, 1), o, Equal.sym(Mu(), Wr.Size(c, 1), Wr.Size(v, 1), Sa.size.same(v, c, 1, Sa.others(q, vs, v, two, n, 0, m, pc, wi, c, 1, d1, {==})))))

def marks(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +sm: Sw.Small(two), +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), l: E.Links.same(Gt.Marks(), v, u, two)) -> E.Links.same(Gt.Marks(), c, d, two):
  match q h i:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h +i:
      (+o0, (+o1, (+o2, (+o3, (+o4, (+o5, (+o6, (+o7, (+o8, (+o9, _)))))))))) = l
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 100n, sm, {==}, {==}, h, i, o0), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 125n, sm, {==}, {==}, h, i, o1), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 127n, sm, {==}, {==}, h, i, o2), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 124n, sm, {==}, {==}, h, i, o3), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 58n, sm, {==}, {==}, h, i, o4), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 59n, sm, {==}, {==}, h, i, o5), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 60n, sm, {==}, {==}, h, i, o6), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 61n, sm, {==}, {==}, h, i, o7), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 62n, sm, {==}, {==}, h, i, o8), (link(q0, vs, two, n, m, pc, wi, v, c, u, d, 63n, sm, {==}, {==}, h, i, o9), Unit{}))))))))))

# LEMMA: so what comes before near memories is near
def near(+q: Hr.Vals, +vs: List<&2, U32>, +two: Nat, +n: U32, +m: U32, +pc: U32, +wi: U32, +v: Mm.Buffers, +c: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffers, +sm: Sw.Small(two), +h: One(q, vs, two, n, m, pc, wi, v, c), +i: One(q, vs, two, n, m, pc, wi, u, d), o: Ne.Near(v, u, two)) -> Ne.Near(c, d, two):
  (a, (l, (b2, (b3, sz)))) = o
  (ctl(q, vs, two, n, m, pc, wi, v, c, u, d, sm, h, i, a), (marks(q, vs, two, n, m, pc, wi, v, c, u, d, sm, h, i, l), (other(q, vs, two, n, m, pc, wi, v, c, u, d, 2, {==}, h, i, b2), (other(q, vs, two, n, m, pc, wi, v, c, u, d, 3, {==}, h, i, b3), size(q, vs, two, n, m, pc, wi, v, c, u, d, h, i, sz)))))
