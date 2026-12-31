# The places of a row stay
# ========================
#
# The place of a piece is its index and the words that it reserves. Both depend on the cells only, not on their functions. So a
# turn adds places at the end, and changes none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../relocate.bend as Rl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S
import ./pieces.bend as P
import ./trace.bend as Tc

def Ps() -> Data:
  List<&2, Pl.Part>

def Cat(a: Ps(), b: Ps()) -> Ps():
  K.app(Pl.Part, a, b)

def Zeros(n: Nat, +i: Nat) -> Ps():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Pl.Part{S.Key(i), U32.from_nat(0n)}, Zeros(m, 1n+i)}

def empties.parts(n: Nat, +i: Nat) -> {S.Parts(P.Empties(n, i)) == Zeros(n, i) : Ps()}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(Ps(), Ps(), l => Con{Pl.Part{S.Key(i), U32.from_nat(0n)}, l}, S.Parts(P.Empties(m, 1n+i)), Zeros(m, 1n+i), empties.parts(m, 1n+i))

def split.parts(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +k: Nat, +pad: Nat, +u: Nat) -> {S.Parts(P.Split(ws, rev, j, w, k, pad, u)) == Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Zeros(Rl.Pieces.count(ws, u), 1n+j)} : Ps()}:
  match ws:
    case Nil{}:
      Equal.cong(Ps(), Ps(), l => Con{Pl.Part{S.Key(j), U32.from_nat(w)}, l}, S.Parts(P.Empties(u, 1n+j)), Zeros(u, 1n+j), empties.parts(u, 1n+j))
    case Con{Cd.Word32.fn{+f}, +rest}:
      %Equal.sym(Nat, Rl.Pieces.count(rest, 1n+1n+u), 1n+Rl.Pieces.count(rest, 1n+u), P.count.more(rest, 1n+u)) :
        {S.Parts(P.Split(Con{Cd.Word32.fn{f}, rest}, rev, j, w, k, pad, u)) == Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Zeros(_, 1n+j)} : Ps()}
      %Equal.sym(Nat, Rl.Pieces.count(rest, 1n+u), 1n+Rl.Pieces.count(rest, u), P.count.more(rest, u)) :
        {S.Parts(P.Split(Con{Cd.Word32.fn{f}, rest}, rev, j, w, k, pad, u)) == Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Zeros(1n+_, 1n+j)} : Ps()}
      Equal.cong(Ps(), Ps(), l => Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Con{Pl.Part{S.Key(1n+j), U32.from_nat(0n)}, l}}, S.Parts(P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u)),
        Con{Pl.Part{S.Key(1n+1n+j), U32.from_nat(0n)}, Zeros(Rl.Pieces.count(rest, u), 1n+1n+1n+j)}, split.parts(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.parts(rest, Con{Cd.Word32.k{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.parts(rest, Con{Cd.Word32.label{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.parts(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, k, pad, u)

def Wide(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{_, w, _, _}:
      w

# the places of a cell
def Zone(+j: Nat, w: Nat, p: Nat) -> Ps():
  Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Zeros(Nat.sub(p, 1n), 1n+j)}

def count.sub(+ws: P.Ws(), +p: Nat, +le: {Nat.is_le(Rl.Pieces.count(ws, 1n), p) == True{} : Bool}) -> {Rl.Pieces.count(ws, Nat.sub(p, Rl.Pieces.count(ws, 1n))) == Nat.sub(p, 1n) : Nat}:
  +u = Nat.sub(p, Rl.Pieces.count(ws, 1n))
  +c = Rl.Pieces.count(ws, u)
  %Equal.trans(Nat, 1n+c, Rl.Pieces.count(ws, 1n+u), p, Equal.sym(Nat, Rl.Pieces.count(ws, 1n+u), 1n+c, P.count.more(ws, u)),
    Equal.trans(Nat, Rl.Pieces.count(ws, 1n+u), Nat.add(u, Rl.Pieces.count(ws, 1n)), p, R.count.add(u, ws), R.sub.add(Rl.Pieces.count(ws, 1n), p, le))) : {c == Nat.sub(_, 1n) : Nat}
  Equal.sym(Nat, Nat.sub(c, 0n), c, K.sub.zero(c))

def cell.parts(c: Rl.Cell, +le: {Nat.is_le(R.Least(c), R.Pieces(c)) == True{} : Bool}) -> {S.Parts(R.Frags.cell(c)) == Zone(R.Index(c), Wide(c), R.Pieces(c)) : Ps()}:
  match c:
    case Rl.Cell{+j, +w, +p, Some{Cd.Body{_, +k, +n, +ws}}}:
      +u = Nat.sub(p, Rl.Pieces.count(ws, 1n))
      %count.sub(ws, p, le) : {S.Parts(P.Split(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), u)) == Con{Pl.Part{S.Key(j), U32.from_nat(w)}, Zeros(_, 1n+j)} : Ps()}
      split.parts(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), u)
    case Rl.Cell{+j, +w, +p, None{}}:
      Equal.cong(Ps(), Ps(), l => Con{Pl.Part{S.Key(j), U32.from_nat(w)}, l}, S.Parts(P.Empties(Nat.sub(p, 1n), 1n+j)), Zeros(Nat.sub(p, 1n), 1n+j), empties.parts(Nat.sub(p, 1n), 1n+j))

def All(cs: R.Cells()) -> Ps():
  S.Parts(R.Frags(cs))

def all.app(+as: R.Cells(), +bs: R.Cells()) -> {All(K.app(Rl.Cell, as, bs)) == Cat(All(as), All(bs)) : Ps()}:
  %Equal.sym(P.Fs(), R.Frags(K.app(Rl.Cell, as, bs)), K.app(Rl.Fragment, R.Frags(as), R.Frags(bs)), R.frags.app(as, bs)) : {S.Parts(_) == Cat(All(as), All(bs)) : Ps()}
  Sa.parts.app(R.Frags(as), R.Frags(bs))

def all.mid(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells()) -> {All(Ce.Mid(as, c, bs)) == Cat(All(as), Cat(S.Parts(R.Frags.cell(c)), All(bs))) : Ps()}:
  %Sa.parts.app(R.Frags.cell(c), R.Frags(bs)) : {All(Ce.Mid(as, c, bs)) == Cat(All(as), _) : Ps()}
  all.app(as, Con{c, bs})

# the places are those of xs, and some more
def Grown(-xs: P.Fs(), +cs: R.Cells()) -> Data:
  Sigma<&2, &2, Ps(), more => {All(cs) == Cat(S.Parts(xs), more) : Ps()}>

def grown.self(+cs: R.Cells()) -> Grown(R.Frags(cs), cs):
  (Nil{}, Equal.sym(Ps(), Cat(All(cs), Nil{}), All(cs), K.app.nil(Pl.Part, All(cs))))

def grown.with(-xs: P.Fs(), +as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +u: Maybe<&2, Cd.Body>, +v: Maybe<&2, Cd.Body>, +bs: R.Cells(),
  +lu: {Nat.is_le(R.Least(Rl.Cell{j, w, p, u}), p) == True{} : Bool}, +lv: {Nat.is_le(R.Least(Rl.Cell{j, w, p, v}), p) == True{} : Bool}, h: Grown(xs, Ce.Mid(as, Rl.Cell{j, w, p, u}, bs))) -> Grown(xs, Ce.Mid(as, Rl.Cell{j, w, p, v}, bs)):
  match h:
    case Tuple{+more, e}:
      +c : Rl.Cell = Rl.Cell{j, w, p, u}
      +d : Rl.Cell = Rl.Cell{j, w, p, v}
      (more, (%e : {All(Ce.Mid(as, d, bs)) == _ : Ps()};
        (%Equal.sym(Ps(), All(Ce.Mid(as, c, bs)), Cat(All(as), Cat(S.Parts(R.Frags.cell(c)), All(bs))), all.mid(as, c, bs)) : {All(Ce.Mid(as, d, bs)) == _ : Ps()};
          (%Equal.sym(Ps(), S.Parts(R.Frags.cell(c)), Zone(j, w, p), cell.parts(c, lu)) : {All(Ce.Mid(as, d, bs)) == Cat(All(as), Cat(_, All(bs))) : Ps()};
            (%cell.parts(d, lv) : {All(Ce.Mid(as, d, bs)) == Cat(All(as), Cat(_, All(bs))) : Ps()}; all.mid(as, d, bs))))))

def grown.end(+xs: P.Fs(), +cs: R.Cells(), +c: Rl.Cell, h: Grown(xs, cs)) -> Grown(xs, Ce.Mid(cs, c, Nil{})):
  match h:
    case Tuple{+more, e}:
      +new = All([c])
      (Cat(more, new), (%K.app.assoc(Pl.Part, S.Parts(xs), more, new) : {All(Ce.Mid(cs, c, Nil{})) == _ : Ps()};
        (%e : {All(Ce.Mid(cs, c, Nil{})) == Cat(_, new) : Ps()}; all.app(cs, [c]))))
