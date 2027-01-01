# The slots of a row and its placed functions are one program
# ===========================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./pieces.bend as P
import ./cells_row.bend as R
import ./first_slots.bend as S
import ./cells_link.bend as L
import ./cells_place.bend as C

# Sizes
# -----

def pad.len(n: Nat) -> {List.length(&2, Cd.Word32, L.Pad(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Cd.Word32, L.Pad(p)), p, pad.len(p))

def pad.add(a: Nat, +b: Nat) -> {L.Pad(Nat.add(a, b)) == K.app(Cd.Word32, L.Pad(a), L.Pad(b)) : P.Ws()}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(P.Ws(), P.Ws(), l => Con{Cd.Word32.k{0}, l}, L.Pad(Nat.add(p, b)), K.app(Cd.Word32, L.Pad(p), L.Pad(b)), pad.add(p, b))

# a function of m words with its gap and h more zeros is as large as its cell and h
def pad.count(+ws: P.Ws(), +m: U32, +w: Nat, +h: Nat, +em: {Cd.Words.count(ws) == m : U32}, +le: {Nat.is_le(U32.to_nat(m), w) == True{} : Bool}) ->
  {Cd.Words.count(K.app(Cd.Word32, ws, L.Pad(Nat.add(Nat.sub(w, U32.to_nat(m)), h)))) == U32.from_nat(Nat.add(w, h)) : U32}:
  +s = U32.to_nat(m)
  +gap = Nat.sub(w, s)
  +z = Nat.add(gap, h)
  +l = List.length(&2, Cd.Word32, ws)
  %Equal.sym(Nat, K.len(Cd.Word32, K.app(Cd.Word32, ws, L.Pad(z))), Nat.add(l, K.len(Cd.Word32, L.Pad(z))), K.len.app(Cd.Word32, ws, L.Pad(z))) : {U32.from_nat(_) == U32.from_nat(Nat.add(w, h)) : U32}
  %Equal.sym(Nat, K.len(Cd.Word32, L.Pad(z)), z, pad.len(z)) : {U32.from_nat(Nat.add(l, _)) == U32.from_nat(Nat.add(w, h)) : U32}
  %C.add.nat(l, z) : {_ == U32.from_nat(Nat.add(w, h)) : U32}
  %Equal.sym(U32, U32.from_nat(l), m, em) : {U32.add(_, U32.from_nat(z)) == U32.from_nat(Nat.add(w, h)) : U32}
  %Na.from.to(m) : {U32.add(_, U32.from_nat(z)) == U32.from_nat(Nat.add(w, h)) : U32}
  %Equal.sym(U32, U32.add(U32.from_nat(s), U32.from_nat(z)), U32.from_nat(Nat.add(s, z)), C.add.nat(s, z)) : {_ == U32.from_nat(Nat.add(w, h)) : U32}
  %K.add.assoc(s, gap, h) : {U32.from_nat(_) == U32.from_nat(Nat.add(w, h)) : U32}
  %Equal.sym(Nat, Nat.add(s, gap), w, K.le.sub(s, w, le)) : {U32.from_nat(Nat.add(_, h)) == U32.from_nat(Nat.add(w, h)) : U32}
  {==}

# The walk
# --------

def count.pos(ws: P.Ws(), +n: Nat) -> {Nat.is_lt(0n, Rl.Pieces.count(ws, 1n+n)) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{_}, +rest}:
      count.pos(rest, 1n+1n+n)
    case Con{Cd.Word32.k{_}, +rest}:
      count.pos(rest, n)
    case Con{Cd.Word32.label{_}, +rest}:
      count.pos(rest, n)
    case Con{Cd.Word32.high{_, _}, +rest}:
      count.pos(rest, n)

def least.pos(c: Rl.Cell) -> {Nat.is_lt(0n, R.Least(c)) == True{} : Bool}:
  match c:
    case Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, +ws}}}:
      count.pos(ws, 0n)
    case Rl.Cell{_, _, _, None{}}:
      {==}

def lt.add.if(p: Nat, +i: Nat, h: {Nat.is_lt(0n, p) == True{} : Bool}) -> {Nat.is_lt(i, Nat.add(p, i)) == True{} : Bool}:
  match p:
    case 0n:
      K.ff({Nat.is_lt(i, i) == True{} : Bool}, h)
    case 1n++m:
      K.le.lt(i, 1n+Nat.add(m, i), K.le.right(m, i))

def row.le(+cs: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(cs, i, n)) -> {Nat.is_le(i, n) == True{} : Bool}:
  %R.row.len(cs, i, n, r) : {Nat.is_le(i, _) == True{} : Bool}
  K.le.right(R.Len(R.Frags(cs)), i)

def row.fit(+c: Rl.Cell, +rest: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(Con{c, rest}, i, n)) -> P.Fit(R.Frags.cell(c), i, n):
  +xs = R.Frags.cell(c)
  P.fit.of(xs, i, n, (%R.row.index(c, rest, i, n, r) : P.Numbered(xs, _); R.cell.numbered(c)),
    (%Equal.sym(Nat, R.Len(xs), R.Pieces(c), R.cell.len(c, R.row.least(c, rest, i, n, r))) : {Nat.is_le(Nat.add(_, i), n) == True{} : Bool};
      row.le(rest, Nat.add(R.Pieces(c), i), n, R.row.rest(c, rest, i, n, r))))

def parts.app(xs: P.Fs(), +ys: P.Fs()) -> {S.Parts(K.app(Rl.Fragment, xs, ys)) == K.app(Pl.Part, S.Parts(xs), S.Parts(ys)) : List<&2, Pl.Part>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{+i, +w, _, _}, +rest}:
      Equal.cong(List<&2, Pl.Part>, List<&2, Pl.Part>, l => Con{Pl.Part{S.Key(i), U32.from_nat(w)}, l}, S.Parts(K.app(Rl.Fragment, rest, ys)), K.app(Pl.Part, S.Parts(rest), S.Parts(ys)), parts.app(rest, ys))

# the slot of the name q has the place of its function
def End.at(m: Maybe<&2, Nat>, +q: S.Name(), +a: C.Marks(), +b: C.Marks()) -> Data:
  match m:
    case None{}:
      {Nm.Trie.get(U32, q, b) == None{} : Maybe<&2, U32>}
    case Some{j}:
      {Nm.Trie.get(U32, S.Key(j), a) == Nm.Trie.get(U32, q, b) : Maybe<&2, U32>}

def same.end(m: Maybe<&2, Nat>, +q: S.Name(), +a: C.Marks(), +b: C.Marks(), +i: Nat, h: C.Same.at(m, q, a, b, i)) -> End.at(m, q, a, b):
  match m h:
    case None{} g:
      g
    case Some{_} Tuple{g, _}:
      g

def next.at(+at: U32, +w: Nat, +h: Nat) -> {U32.add(at, U32.from_nat(Nat.add(w, h))) == U32.add(U32.add(at, U32.from_nat(w)), U32.from_nat(h)) : U32}:
  %C.add.nat(w, h) : {U32.add(at, _) == U32.add(U32.add(at, U32.from_nat(w)), U32.from_nat(h)) : U32}
  Equal.sym(U32, U32.add(U32.add(at, U32.from_nat(w)), U32.from_nat(h)), U32.add(at, U32.add(U32.from_nat(w), U32.from_nat(h))), Gr.assoc(at, U32.from_nat(w), U32.from_nat(h)))

def Done(+cs: R.Cells(), +names: R.Names(), +a: C.Marks(), +b: C.Marks(), +at: U32, +to: U32, +q: S.Name()) -> Data:
  End.at(Nm.Trie.get(Nat, q, R.Named(cs, names)), q, Pn.Run(S.Parts(R.Frags(cs)), at, a), Pn.Run(Lk.Bodies.parts(L.Placed(cs)), to, b))

def walk(cs: R.Cells(), +i: Nat, +n: Nat, +small: P.Small(n), +names: R.Names(), +a: C.Marks(), +b: C.Marks(), +at: U32, +to: U32, +q: S.Name(),
  +r: R.Row(cs, i, n), +real: L.Reals(cs), +e: {to == U32.add(at, U32.from_nat(L.Hole(cs))) : U32}, +h: C.Same(q, names, a, b, i)) -> Done(cs, names, a, b, at, to, q):
  match cs:
    case Nil{}:
      same.end(Nm.Trie.get(Nat, q, names), q, a, b, i, h)
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest}:
      +c : Rl.Cell = Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}
      +xs = R.Frags.cell(c)
      +key = Lk.Fn.key(f)
      +hole = L.Hole(rest)
      +size = Cd.Words.count(K.app(Cd.Word32, ws, L.Pad(Nat.add(Nat.sub(w, U32.to_nat(m)), hole))))
      +at1 = U32.add(at, U32.from_nat(w))
      +i1 = Nat.add(p, i)
      +names1 = Nm.Trie.set(Nat, key, Some{i}, names)
      +a1 = C.Cell.marks(xs, w, i, at, a)
      +fit = row.fit(c, rest, i, n, r)
      +le = row.le(Con{c, rest}, i, n, r)
      +lt = lt.add.if(p, i, K.lt.le.lt(0n, R.Least(c), p, least.pos(c), R.row.least(c, rest, i, n, r)))
      +re = K.p2.fst(L.Real(c), L.Reals(rest), real)
      +cnt = pad.count(ws, m, w, hole, K.p2.fst({Cd.Words.count(ws) == m : U32}, {Nat.is_le(U32.to_nat(m), w) == True{} : Bool}, re),
        K.p2.snd({Cd.Words.count(ws) == m : U32}, {Nat.is_le(U32.to_nat(m), w) == True{} : Bool}, re))
      +pl = Lk.Bodies.parts(L.Placed(rest))
      %Equal.sym(Nat, j, i, R.row.index(c, rest, i, n, r)) : End.at(Nm.Trie.get(Nat, q, R.Named(rest, Nm.Trie.set(Nat, key, Some{_}, names))), q,
        Pn.Run(S.Parts(K.app(Rl.Fragment, xs, R.Frags(rest))), at, a), Pn.Run(pl, U32.add(to, size), Nm.Trie.set(U32, key, Some{to}, b)))
      %Equal.sym(U32, to, at, Equal.trans(U32, to, U32.add(at, 0), at, e, Gr.zero(at))) : End.at(Nm.Trie.get(Nat, q, R.Named(rest, names1)), q,
        Pn.Run(S.Parts(K.app(Rl.Fragment, xs, R.Frags(rest))), at, a), Pn.Run(pl, U32.add(_, size), Nm.Trie.set(U32, key, Some{_}, b)))
      %Equal.sym(List<&2, Pl.Part>, S.Parts(K.app(Rl.Fragment, xs, R.Frags(rest))), K.app(Pl.Part, S.Parts(xs), S.Parts(R.Frags(rest))), parts.app(xs, R.Frags(rest))) :
        End.at(Nm.Trie.get(Nat, q, R.Named(rest, names1)), q, Pn.Run(_, at, a), Pn.Run(pl, U32.add(at, size), Nm.Trie.set(U32, key, Some{at}, b)))
      %Equal.sym(C.Marks(), Pn.Run(K.app(Pl.Part, S.Parts(xs), S.Parts(R.Frags(rest))), at, a), Pn.Run(S.Parts(R.Frags(rest)), at1, a1),
        C.cell.run(xs, w, i, n, S.Parts(R.Frags(rest)), at, a, L.cell.shape(c), fit)) :
        End.at(Nm.Trie.get(Nat, q, R.Named(rest, names1)), q, _, Pn.Run(pl, U32.add(at, size), Nm.Trie.set(U32, key, Some{at}, b)))
      walk(rest, i1, n, small, names1, a1, Nm.Trie.set(U32, key, Some{at}, b), at1, U32.add(at, size), q, R.row.rest(c, rest, i, n, r), K.p2.snd(L.Real(c), L.Reals(rest), real),
        (%Equal.sym(U32, size, U32.from_nat(Nat.add(w, hole)), cnt) : {U32.add(at, _) == U32.add(at1, U32.from_nat(hole)) : U32}; next.at(at, w, hole)),
        C.same.new(Sd.Name.is_eq(q, key), q, key, names, a, b, c, i, i1, n, at, small, fit, le, lt, {==}, h))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +c : Rl.Cell = Rl.Cell{j, w, p, None{}}
      +xs = R.Frags.cell(c)
      +at1 = U32.add(at, U32.from_nat(w))
      +i1 = Nat.add(p, i)
      +fit = row.fit(c, rest, i, n, r)
      +lt = lt.add.if(p, i, K.lt.le.lt(0n, 1n, p, {==}, R.row.least(c, rest, i, n, r)))
      +m = Nm.Trie.get(Nat, q, R.Named(rest, names))
      +pl = Pn.Run(Lk.Bodies.parts(L.Placed(rest)), to, b)
      %Equal.sym(List<&2, Pl.Part>, S.Parts(K.app(Rl.Fragment, xs, R.Frags(rest))), K.app(Pl.Part, S.Parts(xs), S.Parts(R.Frags(rest))), parts.app(xs, R.Frags(rest))) :
        End.at(m, q, Pn.Run(_, at, a), pl)
      %Equal.sym(C.Marks(), Pn.Run(K.app(Pl.Part, S.Parts(xs), S.Parts(R.Frags(rest))), at, a), Pn.Run(S.Parts(R.Frags(rest)), at1, C.Cell.marks(xs, w, i, at, a)),
        C.cell.run(xs, w, i, n, S.Parts(R.Frags(rest)), at, a, L.cell.shape(c), fit)) : End.at(m, q, _, pl)
      walk(rest, i1, n, small, names, C.Cell.marks(xs, w, i, at, a), b, at1, to, q, R.row.rest(c, rest, i, n, r), K.p2.snd(L.Real(c), L.Reals(rest), real),
        Equal.trans(U32, to, U32.add(at, U32.from_nat(Nat.add(w, L.Hole(rest)))), U32.add(at1, U32.from_nat(L.Hole(rest))), e, next.at(at, w, L.Hole(rest))),
        C.same.keep(Nm.Trie.get(Nat, q, names), q, a, b, c, i, i1, n, at, small, fit, row.le(Con{c, rest}, i, n, r), lt, h))

# Calls
# -----

def Slots.places(+cs: R.Cells()) -> Pl.Places:
  Pl.Places.adds(S.Parts(R.Frags(cs)), Pl.Places.none())

def Names.of(+cs: R.Cells()) -> R.Names():
  R.Named(cs, Nm.Trie.empty{})

# where a call of the function with the slot m goes
def Through(m: Maybe<&2, Nat>, +ps: Pl.Places) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{j}:
      Pl.Places.get(ps, S.Key(j), 5)

def through.end(m: Maybe<&2, Nat>, +cs: R.Cells(), +q: S.Name(),
  h: End.at(m, q, Pn.Run(S.Parts(R.Frags(cs)), 5, Nm.Trie.empty{}), Pn.Run(Lk.Bodies.parts(L.Placed(cs)), 5, Nm.Trie.empty{}))) ->
  {Through(m, Slots.places(cs)) == Nm.Trie.get(U32, q, Pn.Run(Lk.Bodies.parts(L.Placed(cs)), 5, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  match m:
    case None{}:
      Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, q, Pn.Run(Lk.Bodies.parts(L.Placed(cs)), 5, Nm.Trie.empty{})), None{}, h)
    case Some{+j}:
      Equal.trans(Maybe<&2, U32>, Pl.Places.get(Slots.places(cs), S.Key(j), 5), Nm.Trie.get(U32, S.Key(j), Pn.Run(S.Parts(R.Frags(cs)), 5, Nm.Trie.empty{})),
        Nm.Trie.get(U32, q, Pn.Run(Lk.Bodies.parts(L.Placed(cs)), 5, Nm.Trie.empty{})), Pn.run.is(S.Parts(R.Frags(cs)), 5, S.Key(j)), h)

# LAW: a call goes to the same place in both
def place.same(+cs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(cs, 0n, n), +real: L.Reals(cs), +e: {L.Hole(cs) == 0n : Nat}, +q: S.Name()) ->
  {Through(Nm.Trie.get(Nat, q, Names.of(cs)), Slots.places(cs)) == Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5) : Maybe<&2, U32>}:
  +m = Nm.Trie.get(Nat, q, Names.of(cs))
  +b = Nm.Trie.get(U32, q, Pn.Run(Lk.Bodies.parts(L.Placed(cs)), 5, Nm.Trie.empty{}))
  Equal.trans(Maybe<&2, U32>, Through(m, Slots.places(cs)), b, Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5),
    through.end(m, cs, q, walk(cs, 0n, n, small, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, 5, 5, q, r, real,
      (%Equal.sym(Nat, L.Hole(cs), 0n, e) : {5 == U32.add(5, U32.from_nat(_)) : U32}; {==}), {==})),
    Equal.sym(Maybe<&2, U32>, Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5), b, Pn.run.is(Lk.Bodies.parts(L.Placed(cs)), 5, q)))

# what the row cs must be for its link
def Good(+cs: R.Cells(), +n: Nat) -> Data:
  K.P2(P.Small(n), K.P2(R.Row(cs, 0n, n), K.P2(L.Reals(cs), {L.Hole(cs) == 0n : Nat})))

def good.place(+cs: R.Cells(), +n: Nat, g: Good(cs, n), +q: S.Name()) ->
  {Through(Nm.Trie.get(Nat, q, Names.of(cs)), Slots.places(cs)) == Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5) : Maybe<&2, U32>}:
  (small, (r, (real, e))) = g
  place.same(cs, n, small, r, real, e, q)

def target.number(m: Maybe<&2, Nat>, +ps: Pl.Places, +ls: Lb.Labels) -> {Lk.Word32.number(Rl.Fragment.target(m), ps, ls) == Lk.Found(Through(m, ps)) : U32}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      {==}

# Words
# -----

def word.same(w: Cd.Word32, +cs: R.Cells(), +n: Nat, +g: Good(cs, n), +ls: Lb.Labels) ->
  {Lk.Word32.number(L.Via.word(w, Names.of(cs)), Slots.places(cs), ls) == Lk.Word32.number(w, Lk.Bodies.places(L.Placed(cs)), ls) : U32}:
  match w:
    case Cd.Word32.fn{+f}:
      +q = Lk.Fn.key(f)
      +m = Nm.Trie.get(Nat, q, Names.of(cs))
      Equal.trans(U32, Lk.Word32.number(Rl.Fragment.target(m), Slots.places(cs), ls), Lk.Found(Through(m, Slots.places(cs))), Lk.Found(Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5)),
        target.number(m, Slots.places(cs), ls),
        Equal.cong(Maybe<&2, U32>, U32, x => Lk.Found(x), Through(m, Slots.places(cs)), Pl.Places.get(Lk.Bodies.places(L.Placed(cs)), q, 5), good.place(cs, n, g, q)))
    case Cd.Word32.k{_}:
      {==}
    case Cd.Word32.label{_}:
      {==}
    case Cd.Word32.high{_, _}:
      {==}

def words.same(ws: P.Ws(), +cs: R.Cells(), +n: Nat, +g: Good(cs, n), +ls: Lb.Labels, +r: List<&2, U32>) ->
  {Lk.Words.link(L.Via(ws, Names.of(cs)), Slots.places(cs), ls, r) == Lk.Words.link(ws, Lk.Bodies.places(L.Placed(cs)), ls, r) : List<&2, U32>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      K.cong2(U32, List<&2, U32>, List<&2, U32>, x => l => Con{x, l}, Lk.Word32.number(L.Via.word(w, Names.of(cs)), Slots.places(cs), ls), Lk.Word32.number(w, Lk.Bodies.places(L.Placed(cs)), ls),
        Lk.Words.link(L.Via(rest, Names.of(cs)), Slots.places(cs), ls, r), Lk.Words.link(rest, Lk.Bodies.places(L.Placed(cs)), ls, r), word.same(w, cs, n, g, ls), words.same(rest, cs, n, g, ls, r))

# zeros link to zeros, wherever the functions are
def pad.link(n: Nat, +ps: Pl.Places, +qs: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) -> {Lk.Words.link(L.Pad(n), ps, ls, r) == Lk.Words.link(L.Pad(n), qs, ls, r) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, Lk.Words.link(L.Pad(p), ps, ls, r), Lk.Words.link(L.Pad(p), qs, ls, r), pad.link(p, ps, qs, ls, r))

def pads.link(+a: Nat, +b: Nat, +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) ->
  {Lk.Words.link(L.Pad(a), ps, ls, Lk.Words.link(L.Pad(b), ps, ls, r)) == Lk.Words.link(L.Pad(Nat.add(a, b)), ps, ls, r) : List<&2, U32>}:
  %Equal.sym(P.Ws(), L.Pad(Nat.add(a, b)), K.app(Cd.Word32, L.Pad(a), L.Pad(b)), pad.add(a, b)) : {Lk.Words.link(L.Pad(a), ps, ls, Lk.Words.link(L.Pad(b), ps, ls, r)) == Lk.Words.link(_, ps, ls, r) : List<&2, U32>}
  Equal.sym(List<&2, U32>, Lk.Words.link(K.app(Cd.Word32, L.Pad(a), L.Pad(b)), ps, ls, r), Lk.Words.link(L.Pad(a), ps, ls, Lk.Words.link(L.Pad(b), ps, ls, r)), L.words.app(L.Pad(a), L.Pad(b), ps, ls, r))

# the cells ds of the row cs
def cells.link(ds: R.Cells(), +cs: R.Cells(), +n: Nat, +g: Good(cs, n), +ls: Lb.Labels) ->
  {L.Link(R.Frags(ds), Names.of(cs), Slots.places(cs), ls, Nil{}) ==
    Lk.Words.link(L.Pad(L.Hole(ds)), Lk.Bodies.places(L.Placed(cs)), ls, Lk.Bodies.link(L.Placed(ds), Lk.Bodies.places(L.Placed(cs)), ls)) : List<&2, U32>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest}:
      +names = Names.of(cs)
      +ps = Slots.places(cs)
      +qs = Lk.Bodies.places(L.Placed(cs))
      +gap = Nat.sub(w, U32.to_nat(m))
      +hole = L.Hole(rest)
      +u = Nat.sub(p, Rl.Pieces.count(ws, 1n))
      +xs = P.Split(ws, Nil{}, j, w, k, gap, u)
      +end = Lk.Bodies.link(L.Placed(rest), qs, ls)
      +tail = Lk.Words.link(L.Pad(hole), qs, ls, end)
      +after = Lk.Words.link(L.Pad(gap), qs, ls, tail)
      +placed = Lk.Words.link(K.app(Cd.Word32, ws, L.Pad(Nat.add(gap, hole))), qs, ls, end)
      %Equal.sym(List<&2, U32>, L.Link(K.app(Rl.Fragment, xs, R.Frags(rest)), names, ps, ls, Nil{}), L.Link(xs, names, ps, ls, L.Link(R.Frags(rest), names, ps, ls, Nil{})),
        L.link.app(xs, R.Frags(rest), names, ps, ls, Nil{})) : {_ == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.Link(R.Frags(rest), names, ps, ls, Nil{}), tail, cells.link(rest, cs, n, g, ls)) : {L.Link(xs, names, ps, ls, _) == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.Link(xs, names, ps, ls, tail), Lk.Words.link(K.app(Cd.Word32, L.Via(ws, names), L.Pad(gap)), ps, ls, tail),
        L.split.link(ws, Nil{}, j, w, k, gap, u, names, ps, ls, tail, Unit{})) : {_ == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Lk.Words.link(K.app(Cd.Word32, L.Via(ws, names), L.Pad(gap)), ps, ls, tail), Lk.Words.link(L.Via(ws, names), ps, ls, Lk.Words.link(L.Pad(gap), ps, ls, tail)),
        L.words.app(L.Via(ws, names), L.Pad(gap), ps, ls, tail)) : {_ == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Lk.Words.link(L.Pad(gap), ps, ls, tail), after, pad.link(gap, ps, qs, ls, tail)) : {Lk.Words.link(L.Via(ws, names), ps, ls, _) == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Lk.Words.link(L.Via(ws, names), ps, ls, after), Lk.Words.link(ws, qs, ls, after), words.same(ws, cs, n, g, ls, after)) : {_ == placed : List<&2, U32>}
      %Equal.sym(List<&2, U32>, after, Lk.Words.link(L.Pad(Nat.add(gap, hole)), qs, ls, end), pads.link(gap, hole, qs, ls, end)) : {Lk.Words.link(ws, qs, ls, _) == placed : List<&2, U32>}
      Equal.sym(List<&2, U32>, placed, Lk.Words.link(ws, qs, ls, Lk.Words.link(L.Pad(Nat.add(gap, hole)), qs, ls, end)), L.words.app(ws, L.Pad(Nat.add(gap, hole)), qs, ls, end))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +names = Names.of(cs)
      +ps = Slots.places(cs)
      +qs = Lk.Bodies.places(L.Placed(cs))
      +hole = L.Hole(rest)
      +es = P.Empties(Nat.sub(p, 1n), 1n+j)
      +end = Lk.Bodies.link(L.Placed(rest), qs, ls)
      +tail = Lk.Words.link(L.Pad(hole), qs, ls, end)
      +all = Lk.Words.link(L.Pad(Nat.add(w, hole)), qs, ls, end)
      %Equal.sym(P.Ws(), Rl.Fragment.words(L.Pad(w), names), L.Pad(w), L.plain.words(L.Pad(w), names, L.plain.pad(w))) :
        {Lk.Words.link(_, ps, ls, L.Link(K.app(Rl.Fragment, es, R.Frags(rest)), names, ps, ls, Nil{})) == all : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.Link(K.app(Rl.Fragment, es, R.Frags(rest)), names, ps, ls, Nil{}), L.Link(es, names, ps, ls, L.Link(R.Frags(rest), names, ps, ls, Nil{})),
        L.link.app(es, R.Frags(rest), names, ps, ls, Nil{})) : {Lk.Words.link(L.Pad(w), ps, ls, _) == all : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.Link(R.Frags(rest), names, ps, ls, Nil{}), tail, cells.link(rest, cs, n, g, ls)) : {Lk.Words.link(L.Pad(w), ps, ls, L.Link(es, names, ps, ls, _)) == all : List<&2, U32>}
      %Equal.sym(List<&2, U32>, L.Link(es, names, ps, ls, tail), tail, L.empties.link(Nat.sub(p, 1n), 1n+j, names, ps, ls, tail)) : {Lk.Words.link(L.Pad(w), ps, ls, _) == all : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Lk.Words.link(L.Pad(w), ps, ls, tail), Lk.Words.link(L.Pad(w), qs, ls, tail), pad.link(w, ps, qs, ls, tail)) : {_ == all : List<&2, U32>}
      pads.link(w, hole, qs, ls, end)

# LAW: the slots of a row link to the words of its placed functions
def link.same(+cs: R.Cells(), +n: Nat, +g: Good(cs, n), +ls: Lb.Labels, +e: {L.Hole(cs) == 0n : Nat}) ->
  {Lk.Bodies.link(S.Slots.of(R.Frags(cs), Names.of(cs)), Slots.places(cs), ls) == Lk.Bodies.link(L.Placed(cs), Lk.Bodies.places(L.Placed(cs)), ls) : List<&2, U32>}:
  +qs = Lk.Bodies.places(L.Placed(cs))
  +end = Lk.Bodies.link(L.Placed(cs), qs, ls)
  %Equal.sym(List<&2, U32>, Lk.Bodies.link(S.Slots.of(R.Frags(cs), Names.of(cs)), Slots.places(cs), ls), L.Link(R.Frags(cs), Names.of(cs), Slots.places(cs), ls, Nil{}),
    L.link.slots(R.Frags(cs), Names.of(cs), Slots.places(cs), ls)) : {_ == end : List<&2, U32>}
  %Equal.sym(List<&2, U32>, L.Link(R.Frags(cs), Names.of(cs), Slots.places(cs), ls, Nil{}), Lk.Words.link(L.Pad(L.Hole(cs)), qs, ls, end), cells.link(cs, cs, n, g, ls)) : {_ == end : List<&2, U32>}
  %Equal.sym(Nat, L.Hole(cs), 0n, e) : {Lk.Words.link(L.Pad(_), qs, ls, end) == end : List<&2, U32>}
  {==}

# Labels
# ------

# the functions of a row, in its order
def Funs(cs: R.Cells()) -> List<&2, Cd.Body>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Rl.Cell{_, _, _, Some{b}}, rest}:
      Con{b, Funs(rest)}
    case Con{Rl.Cell{_, _, _, None{}}, rest}:
      Funs(rest)

def labels.words.app(ws: P.Ws(), +vs: P.Ws(), +ls: Lb.Labels) -> {Lk.Labels.words(K.app(Cd.Word32, ws, vs), ls) == Lk.Labels.words(vs, Lk.Labels.words(ws, ls)) : Lb.Labels}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{+k}, +rest}:
      labels.words.app(rest, vs, Lk.Labels.with(ls, k))
    case Con{Cd.Word32.high{+k, +a}, +rest}:
      labels.words.app(rest, vs, Lk.Labels.with(ls, k))
    case Con{Cd.Word32.fn{_}, +rest}:
      labels.words.app(rest, vs, ls)
    case Con{Cd.Word32.k{_}, +rest}:
      labels.words.app(rest, vs, ls)

def labels.pad(n: Nat, +ls: Lb.Labels) -> {Lk.Labels.words(L.Pad(n), ls) == ls : Lb.Labels}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      labels.pad(p, ls)

def labels.pieces(xs: P.Fs(), +ls: Lb.Labels) -> {S.Labels(xs, ls) == Lk.Labels.words(P.Words(xs), ls) : Lb.Labels}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{_, _, _, +ws}, +rest}:
      Equal.trans(Lb.Labels, S.Labels(rest, Lk.Labels.words(ws, ls)), Lk.Labels.words(P.Words(rest), Lk.Labels.words(ws, ls)), Lk.Labels.words(K.app(Cd.Word32, ws, P.Words(rest)), ls),
        labels.pieces(rest, Lk.Labels.words(ws, ls)), Equal.sym(Lb.Labels, Lk.Labels.words(K.app(Cd.Word32, ws, P.Words(rest)), ls), Lk.Labels.words(P.Words(rest), Lk.Labels.words(ws, ls)), labels.words.app(ws, P.Words(rest), ls)))

def labels.app(xs: P.Fs(), +ys: P.Fs(), +ls: Lb.Labels) -> {S.Labels(K.app(Rl.Fragment, xs, ys), ls) == S.Labels(ys, S.Labels(xs, ls)) : Lb.Labels}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{_, _, _, +ws}, +rest}:
      labels.app(rest, ys, Lk.Labels.words(ws, ls))

def Funs.cell(c: Rl.Cell) -> P.Ws():
  match c:
    case Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, ws}}}:
      ws
    case Rl.Cell{_, _, _, None{}}:
      Nil{}

def labels.cell(c: Rl.Cell, +ls: Lb.Labels) -> {S.Labels(R.Frags.cell(c), ls) == Lk.Labels.words(Funs.cell(c), ls) : Lb.Labels}:
  match c:
    case Rl.Cell{+j, +w, +p, Some{Cd.Body{_, +k, +m, +ws}}}:
      +gap = Nat.sub(w, U32.to_nat(m))
      +u = Nat.sub(p, Rl.Pieces.count(ws, 1n))
      +xs = P.Split(ws, Nil{}, j, w, k, gap, u)
      %Equal.sym(Lb.Labels, S.Labels(xs, ls), Lk.Labels.words(P.Words(xs), ls), labels.pieces(xs, ls)) : {_ == Lk.Labels.words(ws, ls) : Lb.Labels}
      %Equal.sym(P.Ws(), P.Words(xs), K.app(Cd.Word32, ws, L.Pad(gap)), P.split.words(ws, Nil{}, j, w, k, gap, u)) : {Lk.Labels.words(_, ls) == Lk.Labels.words(ws, ls) : Lb.Labels}
      Equal.trans(Lb.Labels, Lk.Labels.words(K.app(Cd.Word32, ws, L.Pad(gap)), ls), Lk.Labels.words(L.Pad(gap), Lk.Labels.words(ws, ls)), Lk.Labels.words(ws, ls),
        labels.words.app(ws, L.Pad(gap), ls), labels.pad(gap, Lk.Labels.words(ws, ls)))
    case Rl.Cell{+j, +w, +p, None{}}:
      +es = P.Empties(Nat.sub(p, 1n), 1n+j)
      %Equal.sym(Lb.Labels, Lk.Labels.words(L.Pad(w), ls), ls, labels.pad(w, ls)) : {S.Labels(es, _) == ls : Lb.Labels}
      %Equal.sym(Lb.Labels, S.Labels(es, ls), Lk.Labels.words(P.Words(es), ls), labels.pieces(es, ls)) : {_ == ls : Lb.Labels}
      %Equal.sym(P.Ws(), P.Words(es), Nil{}, P.empties.words(Nat.sub(p, 1n), 1n+j)) : {Lk.Labels.words(_, ls) == ls : Lb.Labels}
      {==}

# LAW: the slots have the labels of the functions, in the same order
def labels.same(cs: R.Cells(), +ls: Lb.Labels) -> {S.Labels(R.Frags(cs), ls) == Lk.Labels.of(Funs(cs), ls) : Lb.Labels}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}, +rest}:
      +xs = R.Frags.cell(Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}})
      %Equal.sym(Lb.Labels, S.Labels(K.app(Rl.Fragment, xs, R.Frags(rest)), ls), S.Labels(R.Frags(rest), S.Labels(xs, ls)), labels.app(xs, R.Frags(rest), ls)) :
        {_ == Lk.Labels.of(Funs(rest), Lk.Labels.words(ws, ls)) : Lb.Labels}
      %Equal.sym(Lb.Labels, S.Labels(xs, ls), Lk.Labels.words(ws, ls), labels.cell(Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}, ls)) :
        {S.Labels(R.Frags(rest), _) == Lk.Labels.of(Funs(rest), Lk.Labels.words(ws, ls)) : Lb.Labels}
      labels.same(rest, Lk.Labels.words(ws, ls))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +xs = R.Frags.cell(Rl.Cell{j, w, p, None{}})
      %Equal.sym(Lb.Labels, S.Labels(K.app(Rl.Fragment, xs, R.Frags(rest)), ls), S.Labels(R.Frags(rest), S.Labels(xs, ls)), labels.app(xs, R.Frags(rest), ls)) : {_ == Lk.Labels.of(Funs(rest), ls) : Lb.Labels}
      %Equal.sym(Lb.Labels, S.Labels(xs, ls), ls, labels.cell(Rl.Cell{j, w, p, None{}}, ls)) : {S.Labels(R.Frags(rest), _) == Lk.Labels.of(Funs(rest), ls) : Lb.Labels}
      labels.same(rest, ls)

# The gaps
# --------

def Gaps(cs: R.Cells()) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Rl.Cell{_, w, _, Some{b}}, +rest}:
      Con{Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest)), Gaps(rest)}
    case Con{Rl.Cell{_, _, _, None{}}, rest}:
      Gaps(rest)

def placed.pad(cs: R.Cells()) -> {L.Placed(cs) == Re.Bodies.pad(Funs(cs), Gaps(cs)) : List<&2, Cd.Body>}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+b}}, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, l => Con{Re.Body.pad(b, Nat.add(Nat.sub(w, R.Size(b)), L.Hole(rest))), l}, L.Placed(rest), Re.Bodies.pad(Funs(rest), Gaps(rest)), placed.pad(rest))
    case Con{Rl.Cell{_, _, _, None{}}, +rest}:
      placed.pad(rest)
