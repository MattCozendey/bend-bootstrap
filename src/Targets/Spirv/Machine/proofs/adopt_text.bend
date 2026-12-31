import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# A lane goes on in place of the one that left
# ============================================
#
# The work of this lane has its value, and the lane that offered it has left: it wrote the frame below its call, and all its entries, to a place that the record of the offer names. Adopt takes them.
#
# The areas: 0 the machine; 1 the links; 2 the record of the own work; 3 the place of the lane that left; 4 the frames that the collector watches, before the cells of this lane; 5 the frame of the
# machine that the next call reads; 6 the frame G below the call, whose first word says its function.

# an entry: the two words of its frame, its record, and its phase
type Ent is Data:
  Ent{l: A.Val, h: A.Val, rec: A.Val, ph: A.Val}

def Ents() -> Data:
  List<&2, Ent>

def Count(es: Ents()) -> A.Val:
  A.Num{U32.from_nat(List.length(&2, Ent, es))}

# the entries from the number i on: in the links, 2 words each; among the frames; in the place that was left, 4 words each
def Links(es: Ents(), +i: U32) -> V.Cells():
  match es:
    case Nil{}:
      Nil{}
    case Con{Ent{_, _, rec, ph}, rest}:
      Con{V.Cell{1n, U32.add(64, U32.shln(i, 1n)), rec}, Con{V.Cell{1n, U32.add(65, U32.shln(i, 1n)), ph}, Links(rest, U32.inc(i))}}

def Frames(es: Ents(), +i: U32) -> V.Cells():
  match es:
    case Nil{}:
      Nil{}
    case Con{Ent{l, h, _, _}, rest}:
      Con{V.Cell{4n, U32.add(2, U32.shln(i, 1n)), l}, Con{V.Cell{4n, U32.add(3, U32.shln(i, 1n)), h}, Frames(rest, U32.inc(i))}}

def Lefts(es: Ents(), +i: U32) -> V.Cells():
  match es:
    case Nil{}:
      Nil{}
    case Con{Ent{l, h, rec, ph}, rest}:
      +j = U32.shln(i, 2n)
      Con{V.Cell{3n, U32.add(4, j), l}, Con{V.Cell{3n, U32.add(5, j), h}, Con{V.Cell{3n, U32.add(6, j), rec}, Con{V.Cell{3n, U32.add(7, j), ph}, Lefts(rest, U32.inc(i))}}}}

def Join(a: V.Cells(), b: V.Cells()) -> V.Cells():
  List.append(&2, V.Cell, a, b)

# own: the record of the own work; es: the entries in the place that was left, the first one is the work of the lane that left; os: 8 entries of this lane; gh, hd: the second word of G, and
# what its cell says; f0 to f3: the frame of the machine
def Words(+own: A.Val, +es: Ents(), +os: Ents(), +gh: A.Val, +hd: U32, +f0: A.Val, +f1: A.Val, +f2: A.Val, +f3: A.Val) -> V.Cells():
  Con{V.Cell{0n, G.Reg.base(), A.Ptr{4n, 1920}}, Con{V.Cell{1n, G.At.own(), own}, Con{V.Cell{2n, 8, A.Ptr{3n, 0}}, Con{V.Cell{3n, 0, Count(es)}, Con{V.Cell{3n, 2, A.Ptr{6n, 0}}, Con{V.Cell{3n, 3, gh},
    Con{V.Cell{5n, 0, f0}, Con{V.Cell{5n, 1, f1}, Con{V.Cell{5n, 2, f2}, Con{V.Cell{5n, 3, f3}, Con{V.Cell{6n, 0, A.Num{hd}}, Join(Links(os, 0), Join(Frames(os, 0), Lefts(es, 0)))}}}}}}}}}}}

# the areas. ow, a, bs, fp, g: where they are, in words of 64 bits. An entry has 4 words in the place that was left
def Areas(+links: Nat, +ow: Nat, +a: Nat, +bs: Nat, +fp: Nat, +g: Nat, +es: Ents()) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, ow, 12}, A.Area{False{}, a, U32.from_nat(Nat.add(4n, Nat.mul(List.length(&2, Ent, es), 4n)))}, A.Area{False{}, bs, 1920}, A.Area{True{}, fp, 4}, A.Area{False{}, g, 2}]

# kl, kh: the value of the own work
def Facts(+s: U32, +kl: A.Val, +kh: A.Val) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Fp(), A.Hlf{5n}}, V.Fact{G.KL(), kl}, V.Fact{G.KH(), kh}]

# the entries es are now the first ones
def Over(es: Ents(), os: Ents()) -> Ents():
  match es os:
    case Con{e, es} Con{_, os}:
      Con{e, Over(es, os)}
    case _ os:
      os

def Rec(es: Ents(), +own: A.Val) -> A.Val:
  match es:
    case Nil{}:
      own
    case Con{Ent{_, _, rec, _}, _}:
      rec

# where the code last put a frame of an entry: one set for each
def Puts(es: Ents(), +i: U32, us: V.Facts()) -> V.Facts():
  match es:
    case Nil{}:
      us
    case Con{_, rest}:
      Puts(rest, U32.inc(i), Con{V.Fact{G.U0(), A.Wrd{4n, U32.add(2, U32.shln(i, 1n))}}, us})

# the next call goes to G: hd + 1 is where its code starts. All entries are offered, and none has a result yet
def Sets(+es: Ents(), +gh: A.Val, +hd: U32) -> V.Facts():
  Con{V.Fact{G.Taken(), A.Num{1}}, Con{V.Fact{Ma.Many.var(), A.Num{0}}, Con{V.Fact{Ma.Next(), A.Num{U32.add(hd, 1)}}, Con{V.Fact{G.T2(), A.Wrd{5n, 0}}, Con{V.Fact{G.Again(), A.Num{1}}, Con{V.Fact{G.Ready(), A.Num{0}}, Con{V.Fact{G.Ripe(), Count(es)}, Con{V.Fact{G.Fc(), Count(es)},
    Puts(es, 0, [V.Fact{G.CL(), A.Ptr{3n, 0}}, V.Fact{G.Ent(), Count(es)}, V.Fact{G.GH(), gh}, V.Fact{G.GL(), A.Ptr{6n, 0}}, V.Fact{G.U0(), A.Ptr{3n, 0}}])}}}}}}}}

# STATEMENT. The lane has the entries es, works for the first of them, and goes to G with the value. No other word of the buffers changes: b and j are any other one
def Adopts() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+rs: A.Areas() -> @+s: U32 -> @+n: U32 -> @+links: Nat -> @+ow: Nat -> @+a: Nat -> @+ba: Nat -> @+fp: Nat -> @+g: Nat -> @+es: Ents() -> @+os: Ents() -> @+gh: A.Val -> @+hd: U32 -> @+kl: A.Val -> @+kh: A.Val ->
    @+f0: A.Val -> @+f1: A.Val -> @+f2: A.Val -> @+f3: A.Val -> @+b: U32 -> @+j: U32 ->
      L.Yes(Nat.is_le(1n, List.length(&2, Ent, es))) -> L.Yes(Nat.is_le(List.length(&2, Ent, es), 8n)) -> L.Yes(Nat.is_eq(List.length(&2, Ent, os), 8n)) -> {rs == Areas(links, ow, a, ba, fp, g, es) : A.Areas()} -> A.Areas.fine(rs) -> L.Room(vs) ->
        L.Has.all(V.Un(Facts(s, kl, kh), rs), vs) -> V.All(Words(A.Ptr{2n, 0}, es, os, gh, hd, f0, f1, f2, f3), rs, s, bs) -> R.Miss(Words(A.Ptr{2n, 0}, es, os, gh, hd, f0, f1, f2, f3), rs, s, b, j) ->
          R.Ends(Me.Code.run(G.Group.slice(G.Adopt()), n, 0, 0, vs, bs), R.State{Sets(es, gh, hd), Words(Rec(es, A.Ptr{2n, 0}), es, Over(es, os), gh, hd, kl, kh, A.Ptr{6n, 0}, gh)}, vs, Facts(s, kl, kh), bs, rs, s, b, j)
