import Base
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# The first lane runs a call beside its offer, and the offer has its result sooner
# ==================================================================================
#
# Late, in the first lane. It takes the first entry that is late: the lane runs its call itself (phase 2), and it has a result. Then the lane drops this entry and all later ones, and goes to the frame that
# waits for the result, with the value from the record. Without a late entry nothing changes.
#
# The areas: 0 the machine; 1 the links; 2 the record of the late entry; 3 the frames that the collector watches, before the cells of this lane; 4 the frame of the machine that the next call reads; 5 the
# frame G that waits, whose first word says its function.

# an entry: the two words of its frame, its record, and its phase
type Ent is Data:
  Ent{l: A.Val, h: A.Val, rec: A.Val, ph: U32}

def Ents() -> Data:
  List<&2, Ent>

# whether the entry i has a result, as a number
def Done(+ready: U32, +i: U32) -> U32:
  U32.and(O.Right(ready, U32.to_nat(i)), 1)

# fc: how many entries there are
def Is.late(+e: Ent, +fc: U32, +ready: U32, +i: U32) -> Bool:
  match e:
    case Ent{_, _, _, ph}:
      U32.is_lt(i, fc) && (U32.is_eq(ph, 2) && U32.is_ne(Done(ready, i), 0))

# the entries from the number i on: in the links, and among the frames
def Links(es: Ents(), +i: U32) -> V.Cells():
  match es:
    case Nil{}:
      Nil{}
    case Con{Ent{_, _, rec, ph}, rest}:
      Con{V.Cell{1n, U32.add(64, U32.shln(i, 1n)), rec}, Con{V.Cell{1n, U32.add(65, U32.shln(i, 1n)), A.Num{ph}}, Links(rest, U32.inc(i))}}

def Frames(es: Ents(), +i: U32) -> V.Cells():
  match es:
    case Nil{}:
      Nil{}
    case Con{Ent{l, h, _, _}, rest}:
      Con{V.Cell{3n, U32.add(2, U32.shln(i, 1n)), l}, Con{V.Cell{3n, U32.add(3, U32.shln(i, 1n)), h}, Frames(rest, U32.inc(i))}}

# kl, kh: the value in the record; hd: what the first word of G says; f0 to f3: the frame of the machine
def Words(+es: Ents(), +kl: A.Val, +kh: A.Val, +hd: U32, +f0: A.Val, +f1: A.Val, +f2: A.Val, +f3: A.Val) -> V.Cells():
  Con{V.Cell{0n, G.Reg.base(), A.Ptr{3n, 1920}}, Con{V.Cell{2n, 4, kl}, Con{V.Cell{2n, 5, kh}, Con{V.Cell{4n, 0, f0}, Con{V.Cell{4n, 1, f1}, Con{V.Cell{4n, 2, f2}, Con{V.Cell{4n, 3, f3}, Con{V.Cell{5n, 0, A.Num{hd}}, List.append(&2, V.Cell, Links(es, 0), Frames(es, 0))}}}}}}}}

# where the areas are, in words of 64 bits
def Areas(+links: Nat, +rec: Nat, +ba: Nat, +fp: Nat, +g: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, rec, 12}, A.Area{False{}, ba, 1920}, A.Area{True{}, fp, 4}, A.Area{False{}, g, 2}]

# own: the phase of the last entry
def Facts(+s: U32, +fc: U32, +ready: U32, +own: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Fp(), A.Hlf{4n}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{ready}}, V.Fact{G.Phase(), A.Num{own}}]

def At(es: Ents(), n: Nat) -> Maybe<&2, Ent>:
  match es n:
    case Nil{} _:
      None{}
    case Con{e, _} 0n:
      Some{e}
    case Con{_, rest} 1n+p:
      At(rest, p)

# none of the first n entries is late; i: the number of the first one of es
def None.late(es: Ents(), n: Nat, +fc: U32, +ready: U32, +i: U32) -> Data:
  match es n:
    case Con{e, rest} 1n+p:
      Gc.And({Is.late(e, fc, ready, i) == False{} : Bool}, None.late(rest, p, fc, ready, U32.inc(i)))
    case _ _:
      Unit

def Start() -> V.Facts():
  [V.Fact{G.KF(), A.Num{8}}, V.Fact{G.Late.var(), A.Num{0}}]

# the lane has f entries now, and the next call goes to G with the value: hd + 1 is where its code starts
def Sets(+f: U32, +kl: A.Val, +kh: A.Val, +gh: A.Val, +hd: U32) -> V.Facts():
  Con{V.Fact{G.Taken(), A.Num{1}}, Con{V.Fact{Ma.Many.var(), A.Num{0}}, Con{V.Fact{Ma.Next(), A.Num{U32.add(hd, 1)}}, Con{V.Fact{G.T2(), A.Wrd{4n, 0}}, Con{V.Fact{G.Again(), A.Num{1}}, Con{V.Fact{G.Ent(), A.Num{f}}, Con{V.Fact{G.KH(), kh}, Con{V.Fact{G.KL(), kl}, Con{V.Fact{G.T(), A.Ptr{2n, 0}},
    Con{V.Fact{G.GH(), gh}, Con{V.Fact{G.GL(), A.Ptr{5n, 0}}, Con{V.Fact{G.T2(), A.Wrd{3n, U32.add(2, U32.shln(f, 1n))}}, Con{V.Fact{G.Join(), A.Num{0}}, Con{V.Fact{G.Ent(), A.Num{U32.add(f, 1)}}, Con{V.Fact{G.KF(), A.Num{f}}, Start()}}}}}}}}}}}}}}}

# STATEMENT. The entry f is the first late one. No other word of the buffers changes: b and j are any other one
def Lates() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+rs: A.Areas() -> @+s: U32 -> @+n: U32 -> @+links: Nat -> @+rec: Nat -> @+ba: Nat -> @+fp: Nat -> @+g: Nat -> @+es: Ents() -> @+f: Nat -> @+fc: U32 -> @+ready: U32 -> @+own: U32 -> @+gh: A.Val -> @+hd: U32 -> @+kl: A.Val -> @+kh: A.Val ->
    @+f0: A.Val -> @+f1: A.Val -> @+f2: A.Val -> @+f3: A.Val -> @+b: U32 -> @+j: U32 ->
      L.Yes(Nat.is_eq(List.length(&2, Ent, es), 8n)) -> {At(es, f) == Some{Ent{A.Ptr{5n, 0}, gh, A.Ptr{2n, 0}, 2}} : Maybe<&2, Ent>} -> None.late(es, f, fc, ready, 0) -> {Is.late(Ent{A.Ptr{5n, 0}, gh, A.Ptr{2n, 0}, 2}, fc, ready, U32.from_nat(f)) == True{} : Bool} ->
        {rs == Areas(links, rec, ba, fp, g) : A.Areas()} -> A.Areas.fine(rs) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, fc, ready, own), rs), vs) -> V.All(Words(es, kl, kh, hd, f0, f1, f2, f3), rs, s, bs) -> R.Miss(Words(es, kl, kh, hd, f0, f1, f2, f3), rs, s, b, j) ->
          R.Ends(Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs), R.State{Sets(U32.from_nat(f), kl, kh, gh, hd), Words(es, kl, kh, hd, kl, kh, A.Ptr{5n, 0}, gh)}, vs, Facts(s, fc, ready, own), bs, rs, s, b, j)

# Without a late entry
# --------------------

def Areas.none(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

def Facts.none(+s: U32, +fc: U32, +ready: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{ready}}]

# STATEMENT. It writes no word of the buffers
def Nones() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+es: Ents() -> @+fc: U32 -> @+ready: U32 -> @+b: U32 -> @+j: U32 ->
    L.Yes(Nat.is_eq(List.length(&2, Ent, es), 8n)) -> None.late(es, 8n, fc, ready, 0) -> A.Areas.fine(Areas.none(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts.none(s, fc, ready), Areas.none(links)), vs) -> V.All(Links(es, 0), Areas.none(links), s, bs) -> R.Miss(Links(es, 0), Areas.none(links), s, b, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs), R.State{Start(), Links(es, 0)}, vs, Facts.none(s, fc, ready), bs, Areas.none(links), s, b, j)
