import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start_text.bend as W
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/enter_ends.bend as Ee
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln

# A lane that took an offer, from Enter to its turns
# ==================================================
#
# Enter.law and Enter.top.law (./lanes_enter.bend) speak of what the lane sees. Here is the code between them, on the slice of the lane.

# The words that are only read
# ----------------------------

def Val(+u: Mm.Buffers, +two: Nat, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), i)), 0)

def val.of(+m: Maybe<&2, U32>, h: Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>) -> {m == Some{Maybe.default(&2, U32, m, 0)} : Maybe<&2, U32>}:
  (+x, +e) = h
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, e) : {_ == Some{Maybe.default(&2, U32, _, 0)} : Maybe<&2, U32>}
  {==}

def val(+bs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +i: Nat, +hi: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, u)) -> S.Link.is(u, two, Gr.U(i), Val(u, two, Gr.U(i))):
  val.of(Me.Read(u, 0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i))), Ln.there(bs, two, l, u, i, hi, sm, vw))

# The end of the decision
# -----------------------


def Known.vars(+s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32) -> V.Facts():
  Con{V.Fact{G.Stage(), Ar.Num{0}}, Con{V.Fact{Ma.Run(), Ar.Num{1}}, Con{V.Fact{G.Me(), Ar.Num{me}}, Con{V.Fact{G.Flat(), Ar.Num{fl}}, Con{V.Fact{G.Mode(), Ar.Num{md}}, D.Facts(s, b, 1, 0, lt)}}}}}

def first(+half: Nat, +s: U32, +q: U32) -> {Ar.Addr(D.Areas(half), s, 0n, q) == U32.add(s, U32.add(0, q)) : U32}:
  {==}

# a word of the registers
def reg(+cs: Mm.Buffers, +half: Nat, +s: U32, +sa: U32, h: {Me.Read(cs, 0, U32.add(s, 40)) == Some{sa} : Maybe<&2, U32>}) -> V.Holds(0n, 40, sa, D.Areas(half), s, cs):
  ((%Equal.sym(U32, Ar.Addr(D.Areas(half), s, 0n, 40), U32.add(s, 40), first(half, s, 40)) : {Me.Read(cs, 0, _) == Some{sa} : Maybe<&2, U32>}; h), {==})

# a link, with its number written out
def at(+cs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), +e: {Gr.U(i) == q : U32}, h: S.Link.is(u, two, q, x), g: {Ar.Has(D.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}) -> V.Holds(1n, q, x, D.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  %e : V.Holds(1n, _, x, D.Areas(Ln.Halves(two)), Ln.Start(l, two), cs)
  Ln.holds(cs, two, l, Ln.Halves(two), u, i, x, Ln.halves(two), sm, vw, (%Equal.sym(U32, Gr.U(i), q, e) : S.Link.is(u, two, _, x); h), (%Equal.sym(U32, Gr.U(i), q, e) : {Ar.Has(D.Areas(Ln.Halves(two)), 1n, _) == True{} : Bool}; g))

def read(+cs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +i: Nat, +q: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), +hi: Li.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, g: {Ar.Has(D.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}) -> V.Holds(1n, q, Val(u, two, q), D.Areas(Ln.Halves(two)), Ln.Start(l, two), cs):
  at(cs, two, l, u, i, q, Val(u, two, q), sm, vw, e, (%e : S.Link.is(u, two, _, Val(u, two, _)); val(cs, two, l, u, i, hi, sm, vw)), g)

# THE END OF THE DECISION, for a lane whose only entry is its own work: Top. u: what the lane sees. sa: the start of its room
def last(+l: Nat, +two: Nat, +n: U32, +vs: List<&2, U32>, +cs: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(sa, 0) == True{} : Bool},
    +h40: {Me.Read(u, 0, 40) == Some{sa} : Maybe<&2, U32>}, +h65: S.Link.is(u, two, 65, 3), +r: L.Room(vs), +ha: L.Has.all(V.Un(Known.vars(Ln.Start(l, two), b, me, md, lt, fl), D.Areas(Ln.Halves(two))), vs)) ->
      {T.Code(Y.Last(), n, vs, cs) == T.Code(G.Top(), n, Y.Known(vs, fl, lt), cs) : Maybe<&2, Me.St>}:
  +h = Ln.Halves(two)
  +s = Ln.Start(l, two)
  +H40 = {reg(cs, h, s, sa, Sc.read.zero(u, cs, s, Sl.Slice.size(two), 40, sa, Ln.fits(two, sm), vw, h40)) : V.Holds(0n, 40, sa, D.Areas(h), s, cs)}
  +al = {(H40, (read(cs, two, l, u, 64n, 64, sm, vw, {==}, {==}, {==}), (at(cs, two, l, u, 65n, 65, 3, sm, vw, {==}, h65, {==}), (read(cs, two, l, u, 66n, 66, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 67n, 67, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 68n, 68, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 69n, 69, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 70n, 70, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 71n, 71, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 72n, 72, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 73n, 73, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 74n, 74, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 75n, 75, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 76n, 76, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 77n, 77, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 78n, 78, sm, vw, {==}, {==}, {==}), (read(cs, two, l, u, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))))))))))))))) : V.All(Con{V.Cell{0n, G.Reg.start(), Ar.Num{sa}}, D.Words(Val(u, two, 64), 3, Val(u, two, 66), Val(u, two, 67), Val(u, two, 68), Val(u, two, 69), Val(u, two, 70), Val(u, two, 71), Val(u, two, 72), Val(u, two, 73), Val(u, two, 74), Val(u, two, 75), Val(u, two, 76), Val(u, two, 77), Val(u, two, 78), Val(u, two, 79))}, D.Areas(h), s, cs)}
  +w = Ds.turn()(vs, cs, h, s, n, b, 1, 0, lt, Val(u, two, 64), 3, Val(u, two, 66), Val(u, two, 67), Val(u, two, 68), Val(u, two, 69), Val(u, two, 70), Val(u, two, 71), Val(u, two, 72), Val(u, two, 73), Val(u, two, 74), Val(u, two, 75), Val(u, two, 76), Val(u, two, 77), Val(u, two, 78), Val(u, two, 79), 0, 0, 0, 0, 0, 0, 0, 0, 0, True{}, me, sa, fl, 0, md, hs, Inl{nz}, Ln.fine(two, sm), r, ha, al)
  %nz : {T.Code(Y.Last(), n, vs, cs) == T.Code(G.Top(), n, Y.Known(vs, Bool.pick(U32, _, Me.Bit(U32.is_ne(0, 0)), fl), D.Lates(8n, 0n, [D.Seen{Val(u, two, 64), 3, 0}, D.Seen{Val(u, two, 66), Val(u, two, 67), 0}, D.Seen{Val(u, two, 68), Val(u, two, 69), 0}, D.Seen{Val(u, two, 70), Val(u, two, 71), 0}, D.Seen{Val(u, two, 72), Val(u, two, 73), 0}, D.Seen{Val(u, two, 74), Val(u, two, 75), 0}, D.Seen{Val(u, two, 76), Val(u, two, 77), 0}, D.Seen{Val(u, two, 78), Val(u, two, 79), 0}], 1, 0, Bool.pick(U32, _ && U32.is_eq(md, G.Mode.new()), 2, lt))), cs) : Maybe<&2, Me.St>}
  w


# A run on the slice, for all other words
# ---------------------------------------

# the run m of the lane l on its slice ends with ws, and then the lane sees u. No word of another lane changes
def Ran(+m: Maybe<&2, Me.St>, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, cs => {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & S.View.of(cs, l, two, u) & Sc.Based(ws, Ln.Start(l, two)) & (@+q: U32 -> Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, q))>

def end.bs(x: Me.St) -> Mm.Buffers:
  match x:
    case Me.St{_, bs}:
      bs

def end.at(+d: Mm.Buffers, m: Maybe<&2, Me.St>) -> Mm.Buffers:
  match m:
    case None{}:
      d
    case Some{x}:
      end.bs(x)

def one.end(+m: Maybe<&2, Me.St>, +ws: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, a: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, b: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, x => end.at(cs, x), Some{Me.St{ws, ds}}, Some{Me.St{ws, cs}}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, b), a))

def kept.one(+m: Maybe<&2, Me.St>, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +cs: Mm.Buffers, +a: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +q: U32, h: Sc.Ends(m, Ln.Start(l, two), Sl.Slice.size(two), bs, ws, u, q)) -> Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, q):
  (+ds, h1) = h
  (b, h2) = h1
  (_, h3) = h2
  (_, k) = h3
  %one.end(m, ws, cs, ds, a, b) : Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, _, q)
  k

def ran.of(+m: Maybe<&2, Me.St>, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: Sc.Ends(m, Ln.Start(l, two), Sl.Slice.size(two), bs, ws, u, 0), all: @+q: U32 -> Sc.Ends(m, Ln.Start(l, two), Sl.Slice.size(two), bs, ws, u, q)) -> Ran(m, l, two, bs, ws, u):
  (+cs, h1) = h
  (+a, h2) = h1
  (vw, h3) = h2
  (b, _) = h3
  (cs, (a, (vw, (b, +q => kept.one(m, l, two, bs, ws, u, cs, a, q, all(q))))))

# what a code does on the view, it does on the slice
def ran(+c: Sh.Code, +l: Nat, +n: U32, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +sm: Sw.Small(two), +ok: Sc.Yes(Sc.Code.is_local(c)), +ba: Sc.Based(vs, Ln.Start(l, two)), +vw: S.View.of(bs, l, two, v), +h: J.Runs(c, vs, v, ws, u)) -> Ran(T.Code(c, n, vs, bs), l, two, bs, ws, u):
  ran.of(T.Code(c, n, vs, bs), l, two, bs, ws, u, Sc.slice(c, n, 0, 0, 0, vs, v, bs, Ln.Start(l, two), Sl.Slice.size(two), ws, u, 0, Ln.fits(two, sm), ok, ba, vw, h),
    +q => Sc.slice(c, n, 0, 0, 0, vs, v, bs, Ln.Start(l, two), Sl.Slice.size(two), ws, u, q, Ln.fits(two, sm), ok, ba, vw, h))
