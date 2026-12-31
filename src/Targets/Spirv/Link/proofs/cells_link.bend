# The link of the slots is the link of the functions with their gaps
# ==================================================================
#
# Placed gives the functions of a row, each with zeros up to the next one. The slots of the row
# have the same words, and each call goes to the same place: where the first piece of a function
# is in the slots, the function is among the placed ones.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./edit.bend as J
import ./pieces.bend as P
import ./cells_row.bend as R
import ./first_slots.bend as S

def Pad(n: Nat) -> P.Ws():
  Rl.Changes.pad(n)

# The words of the slots
# ----------------------

# a word of a function, as the slots have it
def Via.word(w: Cd.Word32, names: R.Names()) -> Cd.Word32:
  match w:
    case Cd.Word32.fn{f}:
      Rl.Fragment.target(Nm.Trie.get(Nat, Lk.Fn.key(f), names))
    case v:
      v

def Via(ws: P.Ws(), +names: R.Names()) -> P.Ws():
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Via.word(w, names), Via(rest, names)}

def Link(xs: P.Fs(), +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, r: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      r
    case Con{Rl.Fragment{_, _, _, ws}, rest}:
      Lk.Words.link(Rl.Fragment.words(ws, names), ps, ls, Link(rest, names, ps, ls, r))

def link.slots(xs: P.Fs(), +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels) -> {Lk.Bodies.link(S.Slots.of(xs, names), ps, ls) == Link(xs, names, ps, ls, Nil{}) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{+i, +w, +k, +ws}, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Lk.Words.link(Rl.Fragment.words(ws, names), ps, ls, r), Lk.Bodies.link(S.Slots.of(rest, names), ps, ls), Link(rest, names, ps, ls, Nil{}),
        link.slots(rest, names, ps, ls))

def link.app(xs: P.Fs(), +ys: P.Fs(), +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) ->
  {Link(K.app(Rl.Fragment, xs, ys), names, ps, ls, r) == Link(xs, names, ps, ls, Link(ys, names, ps, ls, r)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{+i, +w, +k, +ws}, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, q => Lk.Words.link(Rl.Fragment.words(ws, names), ps, ls, q), Link(K.app(Rl.Fragment, rest, ys), names, ps, ls, r),
        Link(rest, names, ps, ls, Link(ys, names, ps, ls, r)), link.app(rest, ys, names, ps, ls, r))

def words.app(ws: P.Ws(), +vs: P.Ws(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) ->
  {Lk.Words.link(K.app(Cd.Word32, ws, vs), ps, ls, r) == Lk.Words.link(ws, ps, ls, Lk.Words.link(vs, ps, ls, r)) : List<&2, U32>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, q => Con{Lk.Word32.number(w, ps, ls), q}, Lk.Words.link(K.app(Cd.Word32, rest, vs), ps, ls, r),
        Lk.Words.link(rest, ps, ls, Lk.Words.link(vs, ps, ls, r)), words.app(rest, vs, ps, ls, r))

# a run between two calls has no call
def Plain(ws: P.Ws()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.fn{_}, _}:
      {False{} == True{} : Bool}
    case Con{_, rest}:
      Plain(rest)

def plain.words(ws: P.Ws(), +names: R.Names(), h: Plain(ws)) -> {Rl.Fragment.words(ws, names) == ws : P.Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      K.ff({Rl.Fragment.words(Con{Cd.Word32.fn{f}, rest}, names) == Con{Cd.Word32.fn{f}, rest} : P.Ws()}, h)
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

def plain.rev(ws: P.Ws(), +vs: P.Ws(), h: Plain(ws), +g: Plain(vs)) -> Plain(K.rev(Cd.Word32, ws, vs)):
  match ws:
    case Nil{}:
      g
    case Con{Cd.Word32.fn{+f}, +rest}:
      K.ff(Plain(K.rev(Cd.Word32, rest, Con{Cd.Word32.fn{f}, vs})), h)
    case Con{Cd.Word32.k{+x}, +rest}:
      plain.rev(rest, Con{Cd.Word32.k{x}, vs}, h, g)
    case Con{Cd.Word32.label{+x}, +rest}:
      plain.rev(rest, Con{Cd.Word32.label{x}, vs}, h, g)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      plain.rev(rest, Con{Cd.Word32.high{x, a}, vs}, h, g)

def plain.pad(n: Nat) -> Plain(Pad(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      plain.pad(p)

def empties.link(n: Nat, +i: Nat, +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) -> {Link(P.Empties(n, i), names, ps, ls, r) == r : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      empties.link(p, 1n+i, names, ps, ls, r)

# the pieces of a function link to its words, with the names of the slots
def split.link(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +k: Nat, +pad: Nat, +u: Nat, +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>, +h: Plain(rev)) ->
  {Link(P.Split(ws, rev, j, w, k, pad, u), names, ps, ls, r) == Lk.Words.link(K.rev(Cd.Word32, rev, K.app(Cd.Word32, Via(ws, names), Pad(pad))), ps, ls, r) : List<&2, U32>}:
  match ws:
    case Nil{}:
      +last = K.rev(Cd.Word32, rev, Pad(pad))
      %Equal.sym(P.Ws(), Rl.Fragment.words(last, names), last, plain.words(last, names, plain.rev(rev, Pad(pad), h, plain.pad(pad)))) :
        {Lk.Words.link(_, ps, ls, Link(P.Empties(u, 1n+j), names, ps, ls, r)) == Lk.Words.link(last, ps, ls, r) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, q => Lk.Words.link(last, ps, ls, q), Link(P.Empties(u, 1n+j), names, ps, ls, r), r, empties.link(u, 1n+j, names, ps, ls, r))
    case Con{Cd.Word32.fn{+f}, +rest}:
      +run = K.rev(Cd.Word32, rev, Nil{})
      +site = Rl.Fragment.target(Nm.Trie.get(Nat, Lk.Fn.key(f), names))
      +more = K.app(Cd.Word32, Via(rest, names), Pad(pad))
      %Equal.sym(P.Ws(), Rl.Fragment.words(run, names), run, plain.words(run, names, plain.rev(rev, Nil{}, h, Unit{}))) :
        {Lk.Words.link(_, ps, ls, Con{Lk.Word32.number(site, ps, ls), Link(P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u), names, ps, ls, r)}) ==
          Lk.Words.link(K.rev(Cd.Word32, rev, Con{site, more}), ps, ls, r) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Link(P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u), names, ps, ls, r), Lk.Words.link(more, ps, ls, r),
        split.link(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u, names, ps, ls, r, Unit{})) :
        {Lk.Words.link(run, ps, ls, Con{Lk.Word32.number(site, ps, ls), _}) == Lk.Words.link(K.rev(Cd.Word32, rev, Con{site, more}), ps, ls, r) : List<&2, U32>}
      %K.rev.app(Cd.Word32, rev, Nil{}, Con{site, more}) : {Lk.Words.link(run, ps, ls, Lk.Words.link(Con{site, more}, ps, ls, r)) == Lk.Words.link(_, ps, ls, r) : List<&2, U32>}
      Equal.sym(List<&2, U32>, Lk.Words.link(K.app(Cd.Word32, run, Con{site, more}), ps, ls, r), Lk.Words.link(run, ps, ls, Lk.Words.link(Con{site, more}, ps, ls, r)), words.app(run, Con{site, more}, ps, ls, r))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.link(rest, Con{Cd.Word32.k{x}, rev}, j, w, k, pad, u, names, ps, ls, r, h)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.link(rest, Con{Cd.Word32.label{x}, rev}, j, w, k, pad, u, names, ps, ls, r, h)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.link(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, k, pad, u, names, ps, ls, r, h)

# The placed functions
# --------------------

# the words of the free cells at the front
def Hole(cs: R.Cells()) -> Nat:
  match cs:
    case Con{Rl.Cell{_, w, _, None{}}, rest}:
      Nat.add(w, Hole(rest))
    case _:
      0n

def Placed(cs: R.Cells()) -> List<&2, Cd.Body>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Rl.Cell{_, w, _, Some{+b}}, +rest}:
      Con{Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), Hole(rest))), Placed(rest)}
    case Con{Rl.Cell{_, _, _, None{}}, rest}:
      Placed(rest)

# a function has as many words as it says, and its cell has room for them
def Real(c: Rl.Cell) -> Data:
  match c:
    case Rl.Cell{_, w, _, Some{Cd.Body{_, _, +m, ws}}}:
      K.P2({Cd.Words.count(ws) == m : U32}, {Nat.is_le(U32.to_nat(m), w) == True{} : Bool})
    case Rl.Cell{_, _, _, None{}}:
      Unit

def Reals(cs: R.Cells()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      K.P2(Real(c), Reals(rest))

# The parts of a cell
# -------------------

def Zeros(xs: P.Fs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Rl.Fragment{_, w, _, _}, rest}:
      K.P2({w == 0n : Nat}, Zeros(rest))

# only the first piece has a size
def Shape(xs: P.Fs(), w: Nat) -> Data:
  match xs:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{Rl.Fragment{_, v, _, _}, rest}:
      K.P2({v == w : Nat}, Zeros(rest))

def shape.zeros(xs: P.Fs(), h: Shape(xs, 0n)) -> Zeros(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, _}:
      h

def empties.zeros(n: Nat, +i: Nat) -> Zeros(P.Empties(n, i)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, empties.zeros(p, 1n+i))

def split.shape(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +k: Nat, +pad: Nat, +u: Nat) -> Shape(P.Split(ws, rev, j, w, k, pad, u), w):
  match ws:
    case Nil{}:
      ({==}, empties.zeros(u, 1n+j))
    case Con{Cd.Word32.fn{+f}, +rest}:
      ({==}, ({==}, shape.zeros(P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u), split.shape(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u))))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.shape(rest, Con{Cd.Word32.k{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.shape(rest, Con{Cd.Word32.label{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.shape(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, k, pad, u)

def Width(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{_, w, _, _}:
      w

def cell.shape(c: Rl.Cell) -> Shape(R.Frags.cell(c), Width(c)):
  match c:
    case Rl.Cell{+j, +w, +p, Some{Cd.Body{_, +k, +n, +ws}}}:
      split.shape(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, Rl.Pieces.count(ws, 1n)))
    case Rl.Cell{+j, +w, +p, None{}}:
      ({==}, empties.zeros(Nat.sub(p, 1n), 1n+j))
