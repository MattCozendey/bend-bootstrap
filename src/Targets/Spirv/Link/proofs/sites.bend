# The callers of a trace
# ======================
#
# The linker keeps the pieces that call a name. They are the pieces of the row that call it: no more, and no less.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./edit.bend as J
import ./first_slots.bend as S
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./trace.bend as Tc

def Piece() -> Data:
  Maybe<&2, Rl.Fragment>

# the last of two that is there
def Else(a: Piece(), b: Piece()) -> Piece():
  match a:
    case None{}:
      b
    case Some{x}:
      Some{x}

# b without what a has
def But(a: Piece(), b: Piece()) -> Piece():
  match a:
    case None{}:
      b
    case Some{_}:
      None{}

def Hits(b: Bool, x: Rl.Fragment) -> Piece():
  match b:
    case True{}:
      Some{x}
    case False{}:
      None{}

# the piece x, when it has the index i and calls k
def Own(x: Rl.Fragment, +k: S.Name(), +i: Nat) -> Piece():
  match x:
    case Rl.Fragment{+j, w, top, Con{Cd.Word32.fn{+f}, Nil{}}}:
      Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)) && Nat.is_eq(i, j), Rl.Fragment{j, w, top, [Cd.Word32.fn{f}]})
    case _:
      None{}

def Site(xs: P.Fs(), +k: S.Name(), +i: Nat) -> Piece():
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      Else(Site(rest, k, i), Own(x, k, i))

def Call(+f: Nt.Fn, +j: Nat) -> Rl.Fragment:
  Rl.Fragment{j, 0n, 0n, [Cd.Word32.fn{f}]}

# the same for the words of a function that starts at j
def Calls(ws: P.Ws(), +j: Nat, +k: S.Name(), +i: Nat) -> Piece():
  match ws:
    case Nil{}:
      None{}
    case Con{Cd.Word32.fn{f}, rest}:
      Else(Calls(rest, 1n+1n+j, k, i), Own(Call(f, 1n+j), k, i))
    case Con{_, rest}:
      Calls(rest, j, k, i)

def or.assoc(a: Piece(), b: Piece(), +c: Piece()) -> {Else(a, Else(b, c)) == Else(Else(a, b), c) : Piece()}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} _:
      {==}

def or.none(a: Piece()) -> {Else(a, None{}) == a : Piece()}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def cut.or(a: Piece(), b: Piece(), +c: Piece()) -> {But(a, But(b, c)) == But(Else(a, b), c) : Piece()}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} _:
      {==}

def site.app(xs: P.Fs(), +ys: P.Fs(), +k: S.Name(), +i: Nat) -> {Site(K.app(Rl.Fragment, xs, ys), k, i) == Else(Site(ys, k, i), Site(xs, k, i)) : Piece()}:
  match xs:
    case Nil{}:
      Equal.sym(Piece(), Else(Site(ys, k, i), None{}), Site(ys, k, i), or.none(Site(ys, k, i)))
    case Con{+x, +rest}:
      %Equal.sym(Piece(), Site(K.app(Rl.Fragment, rest, ys), k, i), Else(Site(ys, k, i), Site(rest, k, i)), site.app(rest, ys, k, i)) : {Else(_, Own(x, k, i)) == Else(Site(ys, k, i), Else(Site(rest, k, i), Own(x, k, i))) : Piece()}
      Equal.sym(Piece(), Else(Site(ys, k, i), Else(Site(rest, k, i), Own(x, k, i))), Else(Else(Site(ys, k, i), Site(rest, k, i)), Own(x, k, i)), or.assoc(Site(ys, k, i), Site(rest, k, i), Own(x, k, i)))

# The pieces of a function
# ------------------------

def own.plain(+j: Nat, +w: Nat, +t: Nat, ws: P.Ws(), +k: S.Name(), +i: Nat, h: L.Plain(ws)) -> {Own(Rl.Fragment{j, w, t, ws}, k, i) == None{} : Piece()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      K.ff({Own(Rl.Fragment{j, w, t, Con{Cd.Word32.fn{f}, rest}}, k, i) == None{} : Piece()}, h)
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

def empties.site(n: Nat, +j: Nat, +k: S.Name(), +i: Nat) -> {Site(P.Empties(n, j), k, i) == None{} : Piece()}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(Piece(), Site(P.Empties(m, 1n+j), k, i), None{}, empties.site(m, 1n+j, k, i)) : {Else(_, None{}) == None{} : Piece()}
      {==}

def split.site(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +top: Nat, +pad: Nat, +u: Nat, +k: S.Name(), +i: Nat, +h: L.Plain(rev)) ->
  {Site(P.Split(ws, rev, j, w, top, pad, u), k, i) == Calls(ws, j, k, i) : Piece()}:
  match ws:
    case Nil{}:
      %Equal.sym(Piece(), Site(P.Empties(u, 1n+j), k, i), None{}, empties.site(u, 1n+j, k, i)) : {Else(_, Own(Rl.Fragment{j, w, top, K.rev(Cd.Word32, rev, L.Pad(pad))}, k, i)) == None{} : Piece()}
      own.plain(j, w, top, K.rev(Cd.Word32, rev, L.Pad(pad)), k, i, L.plain.rev(rev, L.Pad(pad), h, L.plain.pad(pad)))
    case Con{Cd.Word32.fn{+f}, +rest}:
      +more = P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u)
      +c = Own(Call(f, 1n+j), k, i)
      %Equal.sym(Piece(), Own(Rl.Fragment{j, w, top, K.rev(Cd.Word32, rev, Nil{})}, k, i), None{}, own.plain(j, w, top, K.rev(Cd.Word32, rev, Nil{}), k, i, L.plain.rev(rev, Nil{}, h, Unit{}))) :
        {Else(Else(Site(more, k, i), c), _) == Else(Calls(rest, 1n+1n+j, k, i), c) : Piece()}
      %Equal.sym(Piece(), Else(Else(Site(more, k, i), c), None{}), Else(Site(more, k, i), c), or.none(Else(Site(more, k, i), c))) : {_ == Else(Calls(rest, 1n+1n+j, k, i), c) : Piece()}
      Equal.cong(Piece(), Piece(), a => Else(a, c), Site(more, k, i), Calls(rest, 1n+1n+j, k, i), split.site(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u, k, i, Unit{}))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.site(rest, Con{Cd.Word32.k{x}, rev}, j, w, top, pad, u, k, i, h)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.site(rest, Con{Cd.Word32.label{x}, rev}, j, w, top, pad, u, k, i, h)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.site(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, top, pad, u, k, i, h)

def held.site(+j: Nat, +w: Nat, +p: Nat, b: Cd.Body, +k: S.Name(), +i: Nat) -> {Site(R.Frags.cell(Tc.Held(j, w, p, b)), k, i) == Calls(Tc.Bw(b), j, k, i) : Piece()}:
  match b:
    case Cd.Body{+f, +top, +m, +ws}:
      split.site(ws, Nil{}, j, w, top, Nat.sub(w, U32.to_nat(m)), Nat.sub(p, Rl.Pieces.count(ws, 1n)), k, i, Unit{})

def hollow.site(+j: Nat, +w: Nat, +p: Nat, +k: S.Name(), +i: Nat) -> {Site(R.Frags.cell(Tc.Hollow(j, w, p)), k, i) == None{} : Piece()}:
  %Equal.sym(Piece(), Site(P.Empties(Nat.sub(p, 1n), 1n+j), k, i), None{}, empties.site(Nat.sub(p, 1n), 1n+j, k, i)) : {Else(_, Own(Rl.Fragment{j, w, 0n, L.Pad(w)}, k, i)) == None{} : Piece()}
  own.plain(j, w, 0n, L.Pad(w), k, i, L.plain.pad(w))

# Where a function has no piece
# -----------------------------

def ne.own(+f: Nt.Fn, +j: Nat, +k: S.Name(), +i: Nat, e: {Nat.is_eq(i, j) == False{} : Bool}) -> {Own(Call(f, j), k, i) == None{} : Piece()}:
  %Equal.sym(Bool, Nat.is_eq(i, j), False{}, e) : {Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)) && _, Call(f, j)) == None{} : Piece()}
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Lk.Fn.key(f)), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Lk.Fn.key(f)))) : {Hits(_, Call(f, j)) == None{} : Piece()}
  {==}

def none.two(a: Piece(), b: Piece(), ea: {a == None{} : Piece()}, eb: {b == None{} : Piece()}) -> {Else(a, b) == None{} : Piece()}:
  match a:
    case None{}:
      eb
    case Some{+x}:
      ea

# no call before the function
def calls.low(ws: P.Ws(), +j: Nat, +k: S.Name(), +i: Nat, +lt: {Nat.is_lt(i, j) == True{} : Bool}) -> {Calls(ws, j, k, i) == None{} : Piece()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +lt1 = K.lt.succ(i, j, lt)
      none.two(Calls(rest, 1n+1n+j, k, i), Own(Call(f, 1n+j), k, i), calls.low(rest, 1n+1n+j, k, i, K.lt.succ(i, 1n+j, lt1)), ne.own(f, 1n+j, k, i, K.lt.ne(i, 1n+j, lt1)))
    case Con{Cd.Word32.k{_}, +rest}:
      calls.low(rest, j, k, i, lt)
    case Con{Cd.Word32.label{_}, +rest}:
      calls.low(rest, j, k, i, lt)
    case Con{Cd.Word32.high{_, _}, +rest}:
      calls.low(rest, j, k, i, lt)

def eq.turn(i: Nat, j: Nat) -> {Nat.is_eq(i, j) == Nat.is_eq(j, i) : Bool}:
  match i j:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.turn(p, q)

def ne.gt(+i: Nat, +j: Nat, lt: {Nat.is_lt(j, i) == True{} : Bool}) -> {Nat.is_eq(i, j) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(i, j), Nat.is_eq(j, i), False{}, eq.turn(i, j), K.lt.ne(j, i, lt))

def two.more(+c: Nat, +j: Nat) -> {Nat.add(1n+1n+c, j) == Nat.add(c, 1n+1n+j) : Nat}:
  %Equal.sym(Nat, Nat.add(c, 1n+1n+j), 1n+Nat.add(c, 1n+j), K.add.succ(c, 1n+j)) : {1n+1n+Nat.add(c, j) == _ : Nat}
  %Equal.sym(Nat, Nat.add(c, 1n+j), 1n+Nat.add(c, j), K.add.succ(c, j)) : {1n+1n+Nat.add(c, j) == 1n+_ : Nat}
  {==}

# and none after it
def calls.high(ws: P.Ws(), +j: Nat, +k: S.Name(), +i: Nat, +le: {Nat.is_le(Nat.add(Rl.Pieces.count(ws, 1n), j), i) == True{} : Bool}) -> {Calls(ws, j, k, i) == None{} : Piece()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +c = Rl.Pieces.count(rest, 1n)
      +le1 : {Nat.is_le(Nat.add(c, 1n+1n+j), i) == True{} : Bool} = (%two.more(c, j) : {Nat.is_le(_, i) == True{} : Bool}; (%R.count.add(2n, rest) : {Nat.is_le(Nat.add(_, j), i) == True{} : Bool}; le))
      none.two(Calls(rest, 1n+1n+j, k, i), Own(Call(f, 1n+j), k, i), calls.high(rest, 1n+1n+j, k, i, le1),
        ne.own(f, 1n+j, k, i, ne.gt(i, 1n+j, K.lt.le.lt(1n+j, 1n+1n+j, i, K.lt.next(1n+j), K.le.trans(1n+1n+j, Nat.add(c, 1n+1n+j), i, K.le.right(c, 1n+1n+j), le1)))))
    case Con{Cd.Word32.k{_}, +rest}:
      calls.high(rest, j, k, i, le)
    case Con{Cd.Word32.label{_}, +rest}:
      calls.high(rest, j, k, i, le)
    case Con{Cd.Word32.high{_, _}, +rest}:
      calls.high(rest, j, k, i, le)

# the pieces of a cell
def cell.low(c: Rl.Cell, +k: S.Name(), +i: Nat, lt: {Nat.is_lt(i, R.Index(c)) == True{} : Bool}) -> {Site(R.Frags.cell(c), k, i) == None{} : Piece()}:
  match c:
    case Rl.Cell{+j, +w, +p, Some{+b}}:
      Equal.trans(Piece(), Site(R.Frags.cell(Tc.Held(j, w, p, b)), k, i), Calls(Tc.Bw(b), j, k, i), None{}, held.site(j, w, p, b, k, i), calls.low(Tc.Bw(b), j, k, i, lt))
    case Rl.Cell{+j, +w, +p, None{}}:
      hollow.site(j, w, p, k, i)

def body.high(b: Cd.Body, +j: Nat, +p: Nat, +k: S.Name(), +i: Nat, +least: {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool}, +le: {Nat.is_le(Nat.add(p, j), i) == True{} : Bool}) -> {Calls(Tc.Bw(b), j, k, i) == None{} : Piece()}:
  match b:
    case Cd.Body{_, _, _, +ws}:
      +c = Rl.Pieces.count(ws, 1n)
      calls.high(ws, j, k, i, K.le.trans(Nat.add(c, j), Nat.add(p, j), i, (%K.add.comm(j, c) : {Nat.is_le(_, Nat.add(p, j)) == True{} : Bool}; %K.add.comm(j, p) : {Nat.is_le(Nat.add(j, c), _) == True{} : Bool}; K.le.mono(j, c, p, least)), le))

def cell.high(c: Rl.Cell, +k: S.Name(), +i: Nat, +least: {Nat.is_le(R.Least(c), R.Pieces(c)) == True{} : Bool}, +le: {Nat.is_le(Nat.add(R.Pieces(c), R.Index(c)), i) == True{} : Bool}) -> {Site(R.Frags.cell(c), k, i) == None{} : Piece()}:
  match c:
    case Rl.Cell{+j, +w, +p, Some{+b}}:
      Equal.trans(Piece(), Site(R.Frags.cell(Tc.Held(j, w, p, b)), k, i), Calls(Tc.Bw(b), j, k, i), None{}, held.site(j, w, p, b, k, i), body.high(b, j, p, k, i, least, le))
    case Rl.Cell{+j, +w, +p, None{}}:
      hollow.site(j, w, p, k, i)

def Sites(+cs: R.Cells(), +k: S.Name(), +i: Nat) -> Piece():
  Site(R.Frags(cs), k, i)

def sites.con(+c: Rl.Cell, +rest: R.Cells(), +k: S.Name(), +i: Nat) -> {Sites(Con{c, rest}, k, i) == Else(Sites(rest, k, i), Site(R.Frags.cell(c), k, i)) : Piece()}:
  site.app(R.Frags.cell(c), R.Frags(rest), k, i)

def row.low(cs: R.Cells(), +a: Nat, +n: Nat, +r: R.Row(cs, a, n), +k: S.Name(), +i: Nat, +lt: {Nat.is_lt(i, a) == True{} : Bool}) -> {Sites(cs, k, i) == None{} : Piece()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Piece(), Sites(Con{c, rest}, k, i), Else(Sites(rest, k, i), Site(R.Frags.cell(c), k, i)), sites.con(c, rest, k, i)) : {_ == None{} : Piece()}
      none.two(Sites(rest, k, i), Site(R.Frags.cell(c), k, i), row.low(rest, Nat.add(R.Pieces(c), a), n, R.row.rest(c, rest, a, n, r), k, i, K.lt.le.lt(i, a, Nat.add(R.Pieces(c), a), lt, K.le.right(R.Pieces(c), a))),
        cell.low(c, k, i, (%Equal.sym(Nat, R.Index(c), a, R.row.index(c, rest, a, n, r)) : {Nat.is_lt(i, _) == True{} : Bool}; lt)))

def row.high(cs: R.Cells(), +a: Nat, +n: Nat, +r: R.Row(cs, a, n), +k: S.Name(), +i: Nat, +le: {Nat.is_le(n, i) == True{} : Bool}) -> {Sites(cs, k, i) == None{} : Piece()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +more = R.row.rest(c, rest, a, n, r)
      %Equal.sym(Piece(), Sites(Con{c, rest}, k, i), Else(Sites(rest, k, i), Site(R.Frags.cell(c), k, i)), sites.con(c, rest, k, i)) : {_ == None{} : Piece()}
      none.two(Sites(rest, k, i), Site(R.Frags.cell(c), k, i), row.high(rest, Nat.add(R.Pieces(c), a), n, more, k, i, le),
        cell.high(c, k, i, R.row.least(c, rest, a, n, r), (%Equal.sym(Nat, R.Index(c), a, R.row.index(c, rest, a, n, r)) : {Nat.is_le(Nat.add(R.Pieces(c), _), i) == True{} : Bool};
          K.le.trans(Nat.add(R.Pieces(c), a), n, i, Sa.row.le(rest, Nat.add(R.Pieces(c), a), n, more), le))))
