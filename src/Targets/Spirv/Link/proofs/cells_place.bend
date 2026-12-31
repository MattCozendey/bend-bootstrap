# Each name has the same place in both layouts
# ============================================
#
# The slots and the placed functions of a row are walked at one time. For a name, the place of its
# slot is the place of its function.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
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

def Marks() -> Data:
  Nm.Trie<U32>

def add.nat(+a: Nat, +b: Nat) -> {U32.add(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.add(a, b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.add(_, U32.from_nat(b)) == U32.from_nat(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.add(Gr.U(a), _) == U32.from_nat(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(a, b)), Gr.U(Nat.add(a, b)), N.u32.from(Nat.add(a, b))) : {U32.add(Gr.U(a), Gr.U(b)) == _ : U32}
  Gr.add.nat(a, b)

# Pieces without a size
# ---------------------

# their names all get the place at
def Zero.marks(xs: P.Fs(), +at: U32, r: Marks()) -> Marks():
  match xs:
    case Nil{}:
      r
    case Con{Rl.Fragment{i, _, _, _}, rest}:
      Zero.marks(rest, at, Nm.Trie.set(U32, S.Key(i), Some{at}, r))

def zeros.run(xs: P.Fs(), +ys: List<&2, Pl.Part>, +at: U32, +r: Marks(), z: L.Zeros(xs)) ->
  {Pn.Run(K.app(Pl.Part, S.Parts(xs), ys), at, r) == Pn.Run(ys, at, Zero.marks(xs, at, r)) : Marks()}:
  match xs z:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+i, +w, _, _}, +rest} Tuple{+e, +more}:
      +r1 = Nm.Trie.set(U32, S.Key(i), Some{at}, r)
      %Equal.sym(Nat, w, 0n, e) : {Pn.Run(K.app(Pl.Part, S.Parts(rest), ys), U32.add(at, U32.from_nat(_)), r1) == Pn.Run(ys, at, Zero.marks(rest, at, r1)) : Marks()}
      %Equal.sym(U32, U32.add(at, 0), at, Gr.zero(at)) : {Pn.Run(K.app(Pl.Part, S.Parts(rest), ys), _, r1) == Pn.Run(ys, at, Zero.marks(rest, at, r1)) : Marks()}
      zeros.run(rest, ys, at, r1, more)

def zeros.get(xs: P.Fs(), +i: Nat, +k: Nat, +at: U32, +r: Marks(), +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +lt: {Nat.is_lt(k, i) == True{} : Bool}) ->
  {Nm.Trie.get(U32, S.Key(k), Zero.marks(xs, at, r)) == Nm.Trie.get(U32, S.Key(k), r) : Maybe<&2, U32>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, _, _, _}, +rest} Tuple{+q, +more}:
      +r1 = Nm.Trie.set(U32, S.Key(i), Some{at}, r)
      +le = K.lt.weak(i, n, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)))
      %Equal.sym(Nat, j, i, q) : {Nm.Trie.get(U32, S.Key(k), Zero.marks(rest, at, Nm.Trie.set(U32, S.Key(_), Some{at}, r))) == Nm.Trie.get(U32, S.Key(k), r) : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, S.Key(k), Zero.marks(rest, at, r1)), Nm.Trie.get(U32, S.Key(k), r1), Nm.Trie.get(U32, S.Key(k), r),
        zeros.get(rest, 1n+i, k, at, r1, n, small, more, K.lt.succ(k, i, lt)),
        Np.get.other(U32, S.Key(k), S.Key(i), Some{at}, r, S.key.ne.if(Sd.Name.is_eq(S.Key(k), S.Key(i)), k, i, {==}, S.index.ne(k, i, n, small, lt, le))))

# The marks after a cell
# ----------------------

# the pieces of a cell after its first one
def Rest(xs: P.Fs()) -> P.Fs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Cell.marks(xs: P.Fs(), +w: Nat, +i: Nat, +at: U32, r: Marks()) -> Marks():
  Zero.marks(Rest(xs), U32.add(at, U32.from_nat(w)), Nm.Trie.set(U32, S.Key(i), Some{at}, r))

def cell.run(xs: P.Fs(), +w: Nat, +i: Nat, +n: Nat, +ys: List<&2, Pl.Part>, +at: U32, +r: Marks(), h: L.Shape(xs, w), f: P.Fit(xs, i, n)) ->
  {Pn.Run(K.app(Pl.Part, S.Parts(xs), ys), at, r) == Pn.Run(ys, U32.add(at, U32.from_nat(w)), Cell.marks(xs, w, i, at, r)) : Marks()}:
  match xs h f:
    case Nil{} e _:
      K.ff({Pn.Run(ys, at, r) == Pn.Run(ys, U32.add(at, U32.from_nat(w)), Cell.marks(Nil{}, w, i, at, r)) : Marks()}, e)
    case Con{Rl.Fragment{+j, +v, +top, +ws}, +rest} Tuple{+ev, +z} Tuple{+q, _}:
      +next = U32.add(at, U32.from_nat(w))
      %Equal.sym(Nat, j, i, q) : {Pn.Run(K.app(Pl.Part, S.Parts(rest), ys), U32.add(at, U32.from_nat(v)), Nm.Trie.set(U32, S.Key(_), Some{at}, r)) ==
        Pn.Run(ys, next, Zero.marks(rest, next, Nm.Trie.set(U32, S.Key(i), Some{at}, r))) : Marks()}
      %Equal.sym(Nat, v, w, ev) : {Pn.Run(K.app(Pl.Part, S.Parts(rest), ys), U32.add(at, U32.from_nat(_)), Nm.Trie.set(U32, S.Key(i), Some{at}, r)) ==
        Pn.Run(ys, next, Zero.marks(rest, next, Nm.Trie.set(U32, S.Key(i), Some{at}, r))) : Marks()}
      zeros.run(rest, ys, next, Nm.Trie.set(U32, S.Key(i), Some{at}, r), z)

def cell.get(xs: P.Fs(), +w: Nat, +i: Nat, +k: Nat, +n: Nat, +at: U32, +r: Marks(), +small: P.Small(n), +h: L.Shape(xs, w), f: P.Fit(xs, i, n), +lt: {Nat.is_le(k, i) == True{} : Bool}) ->
  {Nm.Trie.get(U32, S.Key(k), Cell.marks(xs, w, i, at, r)) == Nm.Trie.get(U32, S.Key(k), Nm.Trie.set(U32, S.Key(i), Some{at}, r)) : Maybe<&2, U32>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{_, +more}:
      zeros.get(rest, 1n+i, k, U32.add(at, U32.from_nat(w)), Nm.Trie.set(U32, S.Key(i), Some{at}, r), n, small, more, K.le.lt(k, 1n+i, lt))

# One name
# --------

# the name q has the same place in the marks a of the slots and in the marks b of the functions
def Same.at(m: Maybe<&2, Nat>, +q: S.Name(), +a: Marks(), +b: Marks(), +i: Nat) -> Data:
  match m:
    case None{}:
      {Nm.Trie.get(U32, q, b) == None{} : Maybe<&2, U32>}
    case Some{+j}:
      K.P2({Nm.Trie.get(U32, S.Key(j), a) == Nm.Trie.get(U32, q, b) : Maybe<&2, U32>}, {Nat.is_lt(j, i) == True{} : Bool})

def Same(+q: S.Name(), +names: R.Names(), +a: Marks(), +b: Marks(), +i: Nat) -> Data:
  Same.at(Nm.Trie.get(Nat, q, names), q, a, b, i)

# more pieces after the slot i do not matter
def same.keep(m: Maybe<&2, Nat>, +q: S.Name(), +a: Marks(), +b: Marks(), +c: Rl.Cell, +i: Nat, +e: Nat, +n: Nat, +at: U32, +small: P.Small(n), +f: P.Fit(R.Frags.cell(c), i, n),
  +le: {Nat.is_le(i, n) == True{} : Bool}, +lt: {Nat.is_lt(i, e) == True{} : Bool}, h: Same.at(m, q, a, b, i)) ->
  Same.at(m, q, Cell.marks(R.Frags.cell(c), L.Width(c), i, at, a), b, e):
  match m h:
    case None{} g:
      g
    case Some{+j} Tuple{+g, +lj}:
      +xs = R.Frags.cell(c)
      +w = L.Width(c)
      +a1 = Nm.Trie.set(U32, S.Key(i), Some{at}, a)
      (K.trans3(Maybe<&2, U32>, Nm.Trie.get(U32, S.Key(j), Cell.marks(xs, w, i, at, a)), Nm.Trie.get(U32, S.Key(j), a1), Nm.Trie.get(U32, S.Key(j), a), Nm.Trie.get(U32, q, b),
        cell.get(xs, w, i, j, n, at, a, small, L.cell.shape(c), f, K.lt.weak(j, i, lj)),
        Np.get.other(U32, S.Key(j), S.Key(i), Some{at}, a, S.key.ne.if(Sd.Name.is_eq(S.Key(j), S.Key(i)), j, i, {==}, S.index.ne(j, i, n, small, lj, le))), g),
        K.lt.le.lt(j, i, e, lj, K.lt.weak(i, e, lt)))

def same.other(m: Maybe<&2, Nat>, +q: S.Name(), +key: S.Name(), +a: Marks(), +b: Marks(), +i: Nat, +at: U32, +ne: {Sd.Name.is_eq(q, key) == False{} : Bool}, h: Same.at(m, q, a, b, i)) ->
  Same.at(m, q, a, Nm.Trie.set(U32, key, Some{at}, b), i):
  match m h:
    case None{} g:
      Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, q, Nm.Trie.set(U32, key, Some{at}, b)), Nm.Trie.get(U32, q, b), None{}, Np.get.other(U32, q, key, Some{at}, b, ne), g)
    case Some{+j} Tuple{+g, +lj}:
      (Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, S.Key(j), a), Nm.Trie.get(U32, q, b), Nm.Trie.get(U32, q, Nm.Trie.set(U32, key, Some{at}, b)), g,
        Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, q, Nm.Trie.set(U32, key, Some{at}, b)), Nm.Trie.get(U32, q, b), Np.get.other(U32, q, key, Some{at}, b, ne))), lj)

# a cell with a function: its name gets the place at in both
def same.new(b: Bool, +q: S.Name(), +key: S.Name(), +names: R.Names(), +a: Marks(), +t: Marks(), +c: Rl.Cell, +i: Nat, +e: Nat, +n: Nat, +at: U32, +small: P.Small(n),
  +f: P.Fit(R.Frags.cell(c), i, n), +le: {Nat.is_le(i, n) == True{} : Bool}, +lt: {Nat.is_lt(i, e) == True{} : Bool}, +eb: {Sd.Name.is_eq(q, key) == b : Bool}, h: Same(q, names, a, t, i)) ->
  Same(q, Nm.Trie.set(Nat, key, Some{i}, names), Cell.marks(R.Frags.cell(c), L.Width(c), i, at, a), Nm.Trie.set(U32, key, Some{at}, t), e):
  match b:
    case True{}:
      +xs = R.Frags.cell(c)
      +w = L.Width(c)
      +a1 = Cell.marks(xs, w, i, at, a)
      +t1 = Nm.Trie.set(U32, key, Some{at}, t)
      %Equal.sym(S.Name(), q, key, Np.name.eq(q, key, eb)) : Same.at(Nm.Trie.get(Nat, _, Nm.Trie.set(Nat, key, Some{i}, names)), _, a1, t1, e)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, key, Nm.Trie.set(Nat, key, Some{i}, names)), Some{i}, Np.get.same(Nat, key, Some{i}, names)) : Same.at(_, key, a1, t1, e)
      (K.trans3(Maybe<&2, U32>, Nm.Trie.get(U32, S.Key(i), a1), Nm.Trie.get(U32, S.Key(i), Nm.Trie.set(U32, S.Key(i), Some{at}, a)), Some{at}, Nm.Trie.get(U32, key, t1),
        cell.get(xs, w, i, i, n, at, a, small, L.cell.shape(c), f, K.le.refl(i)), Np.get.same(U32, S.Key(i), Some{at}, a),
        Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, key, t1), Some{at}, Np.get.same(U32, key, Some{at}, t))), lt)
    case False{}:
      +m = Nm.Trie.get(Nat, q, names)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, Some{i}, names)), m, Np.get.other(Nat, q, key, Some{i}, names, eb)) :
        Same.at(_, q, Cell.marks(R.Frags.cell(c), L.Width(c), i, at, a), Nm.Trie.set(U32, key, Some{at}, t), e)
      same.keep(m, q, a, Nm.Trie.set(U32, key, Some{at}, t), c, i, e, n, at, small, f, le, lt, same.other(m, q, key, a, t, i, at, eb, h))
