# The store while functions come and go
# =====================================
#
# What a turn does with one function: the store stays the row of the functions that it has. This holds as long as 32 bits
# count the pieces, and no name comes twice.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_sums.bend as Cs
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./fun_row.bend as Fr
import ./marks.bend as Mk
import ./order.bend as Od
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./row_parts.bend as Rp
import ./store_ops.bend as So
import ./store_state.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Ps(b: Cd.Body) -> Nat:
  Rl.Body.pieces(b)

# Few pieces for the words of a cell
# ----------------------------------

def Thick(c: Rl.Cell) -> Data:
  match c:
    case Rl.Cell{_, w, p, _}:
      {Nat.is_le(p, Nat.double(w)) == True{} : Bool}

# z: whether the words of the functions are so few that 32 bits count them
def Thin(z: Bool, cs: R.Cells()) -> Data:
  match z:
    case False{}:
      Unit
    case True{}:
      match cs:
        case Nil{}:
          Unit
        case Con{c, rest}:
          K.P2(Thick(c), Thin(True{}, rest))

def Slim(z: Bool, b: Cd.Body) -> Data:
  match z:
    case False{}:
      Unit
    case True{}:
      {Nat.is_le(Rl.Body.pieces(b), Nat.double(R.Size(b))) == True{} : Bool}

def Ok(z: Bool, +b: Cd.Body) -> Data:
  K.P2(M.Sized([b]), Slim(z, b))

def thin.with(z: Bool, as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +u: Maybe<&2, Cd.Body>, +v: Maybe<&2, Cd.Body>, +bs: R.Cells(), h: Thin(z, Ce.Mid(as, Rl.Cell{j, w, p, u}, bs))) -> Thin(z, Ce.Mid(as, Rl.Cell{j, w, p, v}, bs)):
  match z as h:
    case False{} _ _:
      Unit{}
    case True{} Nil{} Tuple{a, more}:
      (a, more)
    case True{} Con{+c, +rest} Tuple{a, more}:
      (a, thin.with(True{}, rest, j, w, p, u, v, bs, more))

def thin.end(z: Bool, cs: R.Cells(), +j: Nat, +b: Cd.Body, h: Thin(z, cs), s: Slim(z, b)) -> Thin(z, Ce.Mid(cs, Tc.Held(j, R.Size(b), Ps(b), b), Nil{})):
  match z cs h:
    case False{} _ _:
      Unit{}
    case True{} Nil{} _:
      (s, Unit{})
    case True{} Con{+c, +rest} Tuple{a, more}:
      (a, thin.end(True{}, rest, j, b, more, s))

# The state with its functions
# ----------------------------

type Has<-d: Rl.Relocation, -z: Bool, -xs: P.Fs(), -m0: R.Names(), -f: Fs()> is Data:
  Has{cs: R.Cells(), st: So.St<d, cs, xs, m0, None{}>, thin: Thin(z, cs), grow: Rp.Grown(xs, cs), ord: Od.Ord(Sa.Funs(cs), f)}

# the functions in another order
def has.order(-d: Rl.Relocation, -z: Bool, -xs: P.Fs(), -m0: R.Names(), +f: Fs(), -g: Fs(), h: Has<d, z, xs, m0, f>, o: Od.Ord(f, g)) -> Has<d, z, xs, m0, g>:
  match h:
    case Has{+cs, st, thin, grow, ord}:
      Has{cs, st, thin, grow, Od.then(Sa.Funs(cs), f, g, ord, o)}

# no more than n pieces
def Low(d: Rl.Relocation, +n: Nat) -> Data:
  match d:
    case Rl.Relocation.duplicate{}:
      Unit
    case Rl.Relocation{Rl.Store{_, _, _, count}, _}:
      {Nat.is_le(count, n) == True{} : Bool}

# New functions
# -------------

def Room(+t: Rl.Table(), +n: Nat, +p: Nat) -> Maybe<&2, Rl.Cell>:
  Ct.If(~Maybe<&2, Rl.Cell>, Rl.Size.room(Rl.Table.size(t), n), u => Rl.Table.find(t, n, p), u => None{})

def room.found(b: Bool, +cs: R.Cells(), +n: Nat, +p: Nat, e: {Rl.Size.room(Rl.Table.size(Sp.Tab(cs)), n) == b : Bool}) -> Cs.Found(Ct.If(~Maybe<&2, Rl.Cell>, b, u => Rl.Table.find(Sp.Tab(cs), n, p), u => None{}), cs, n, p):
  match b:
    case True{}:
      Cs.tab.find(cs, n, p, e)
    case False{}:
      Unit{}

def Placed(m: Maybe<&2, Rl.Cell>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) -> Rl.Relocation:
  Rl.Relocation.place(m, b, R.Size(b), Ps(b), Rl.Store{names, cl, t, count}, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))))

def new.is(+b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), e: Sp.Absent(names, Sp.Key(b))) ->
  {Rl.Relocation.new(b, Ps(b), Fi.Store.at(names, cl, t, count, js)) == Placed(Room(t, R.Size(b), Ps(b)), b, names, cl, t, count, js) : Rl.Relocation}:
  +end = Placed(Room(t, R.Size(b), Ps(b)), b, names, cl, t, count, js)
  %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, Sp.Key(b), names), None{}, e) :
    {Ct.If(~Rl.Relocation, Maybe.is_none(&2, Nat, _), u => Placed(Room(t, R.Size(b), Ps(b)), b, names, cl, t, count, js), u => Rl.Relocation.duplicate{}) == end : Rl.Relocation}
  {==}

def fits.of(b: Cd.Body, +w: Nat, +p: Nat, s: M.Sized([b]), le: {Nat.is_le(R.Size(b), w) == True{} : Bool}, +e: {Nat.is_le(Ps(b), p) == True{} : Bool}) -> So.Fits(b, w, p):
  match b s:
    case Cd.Body{_, _, _, _} Tuple{a, _}:
      ((a, le), e)

def hole.words(+n: Nat, +w: Nat, h: {Nat.is_le(Nat.max(1n, n), w) == True{} : Bool}) -> {Nat.is_le(n, w) == True{} : Bool}:
  K.le.trans(n, Nat.max(1n, n), w, Mx.max.r(1n, n), h)

def low.end(+b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +n: Nat, h: Low(Placed(None{}, b, names, cl, t, count, js), n)) -> {Nat.is_le(Nat.add(count, Ps(b)), n) == True{} : Bool}:
  +js1 = T.Merge(js, Rl.Callers.get(cl, Sp.Key(b)))
  +m = Nat.add(count, Ps(b))
  +c = Tc.Held(count, R.Size(b), Ps(b), b)
  +x : Low(Fi.Store.at(Nm.Trie.set(Nat, Sp.Key(b), Some{count}, names), Tc.Added(b, count, cl), Rl.Table.set.u32(t, U32.from_nat(count), c), m, So.Changed(c, js1)), n) =
    (%So.write.held(count, R.Size(b), Ps(b), b, names, cl, t, m, js1) : Low(_, n); h)
  x

def hole.least(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +bs: R.Cells(), +n: Nat, +row: R.Row(Ce.Mid(as, Tc.Hollow(j, w, p), bs), 0n, n)) -> {Nat.is_le(1n, p) == True{} : Bool}:
  R.row.least(Tc.Hollow(j, w, p), bs, j, n, So.right(as, Tc.Hollow(j, w, p), bs, n, row))

def new.place(m: Maybe<&2, Rl.Cell>, +z: Bool, +b: Cd.Body, +ok: Ok(z, b), +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(cs),
  +xs: P.Fs(), +m0: R.Names(), +q: Maybe<&2, S.Name()>, +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, q), +wait: So.Waits(q, Sp.Key(b)), +new: Sp.Absent(names, Sp.Key(b)), +n: Nat, +sn: P.Small(n), +thin: Thin(z, cs), +grow: Rp.Grown(xs, cs), +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f),
  +found: Cs.Found(m, cs, R.Size(b), Ps(b)), +low: Low(Placed(m, b, names, cl, Sp.Tab(cs), count, js), n)) -> Has<Placed(m, b, names, cl, Sp.Tab(cs), count, js), z, xs, m0, Con{b, f}>:
  match m found:
    case None{} _:
      +sized = K.p2.fst(M.Sized([b]), Slim(z, b), ok)
      +slim = K.p2.snd(M.Sized([b]), Slim(z, b), ok)
      Has{Ce.Mid(cs, Tc.Held(count, R.Size(b), Ps(b), b), Nil{}),
        Sp.st.end(cs, R.Size(b), Ps(b), b, names, cl, count, js, So.small.of(Nat.add(count, Ps(b)), n, sn, low.end(b, names, cl, Sp.Tab(cs), count, js, n, low)), row, tr, wj, pj, reals, xs, m0, q, marks, wait, new,
          fits.of(b, R.Size(b), Ps(b), sized, K.le.refl(R.Size(b)), K.le.refl(Ps(b)))),
        thin.end(z, cs, count, b, thin, slim), Rp.grown.end(xs, cs, Tc.Held(count, R.Size(b), Ps(b), b), grow), Fr.ord.end(cs, count, R.Size(b), Ps(b), b, f, ord)}
    case Some{Rl.Cell{+j, +w, +p, None{}}} Tuple{Ce.In{+as, +bs, +e}, Tuple{+room, +more}}:
      +sized = K.p2.fst(M.Sized([b]), Slim(z, b), ok)
      +c = Tc.Hollow(j, w, p)
      +us = Ce.Mid(as, c, bs)
      %Equal.sym(R.Cells(), cs, us, e) : Has<Rl.Relocation.write(j, w, p, b, Ps(b), names, cl, Sp.Tab(_), count, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b)))), z, xs, m0, Con{b, f}>
      Has{Ce.Mid(as, Tc.Held(j, w, p, b), bs),
        Sp.st.fill(as, bs, j, w, p, b, names, cl, count, js, small, (%e : R.Row(_, 0n, count); row), (%e : Tc.Trace<names, cl, _>; tr), wj, pj, (%e : L.Reals(_); reals), xs, m0, q, (%e : Mk.Marked(R.Frags(_), js, xs, m0, names, q); marks), wait, new,
          fits.of(b, w, p, sized, hole.words(R.Size(b), w, room), more)),
        thin.with(z, as, j, w, p, None{}, Some{b}, bs, (%e : Thin(z, _); thin)), Rp.grown.with(xs, as, j, w, p, None{}, Some{b}, bs, hole.least(as, j, w, p, bs, count, (%e : R.Row(_, 0n, count); row)), more, (%e : Rp.Grown(xs, _); grow)), Fr.ord.fill(as, bs, j, w, p, b, f, (%e : Od.Ord(Sa.Funs(_), f); ord))}
    case Some{Rl.Cell{+j, +w, +p, Some{+o}}} Tuple{_, bad}:
      K.ff(Has<Placed(Some{Rl.Cell{j, w, p, Some{o}}}, b, names, cl, Sp.Tab(cs), count, js), z, xs, m0, Con{b, f}>, bad)

# no function of the store has the name k
def NoName(d: Rl.Relocation, +k: S.Name()) -> Data:
  match d:
    case Rl.Relocation.duplicate{}:
      {True{} == False{} : Bool}
    case Rl.Relocation{Rl.Store{names, _, _, _}, _}:
      Sp.Absent(names, k)

# FACT: a new function comes to those that are there. q: the name whose callers still wait
def new.st(+z: Bool, +b: Cd.Body, +ok: Ok(z, b), -d: Rl.Relocation, +cs: R.Cells(), +xs: P.Fs(), +m0: R.Names(), +q: Maybe<&2, S.Name()>, st: So.St<d, cs, xs, m0, q>, +wait: So.Waits(q, Sp.Key(b)), +thin: Thin(z, cs), +grow: Rp.Grown(xs, cs), +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f),
  +n: Nat, +sn: P.Small(n), new: NoName(d, Sp.Key(b)), low: Low(Rl.Relocation.new(b, Ps(b), d), n)) -> Has<Rl.Relocation.new(b, Ps(b), d), z, xs, m0, Con{b, f}>:
  match st:
    case So.St{+names, +cl, +count, +js, +small, +at, +row, +tr, +wj, +pj, +reals, +marks}:
      +d0 = Fi.Store.at(names, cl, Sp.Tab(cs), count, js)
      +no : Sp.Absent(names, Sp.Key(b)) = (%Equal.sym(Rl.Relocation, d0, d, at) : NoName(_, Sp.Key(b)); new)
      +ei = new.is(b, names, cl, Sp.Tab(cs), count, js, no)
      +m = Room(Sp.Tab(cs), R.Size(b), Ps(b))
      %at : Has<Rl.Relocation.new(b, Ps(b), _), z, xs, m0, Con{b, f}>
      %Equal.sym(Rl.Relocation, Rl.Relocation.new(b, Ps(b), d0), Placed(m, b, names, cl, Sp.Tab(cs), count, js), ei) : Has<_, z, xs, m0, Con{b, f}>
      new.place(m, z, b, ok, names, cl, cs, count, js, small, row, tr, wj, pj, reals, xs, m0, q, marks, wait, no, n, sn, thin, grow, f, ord,
        room.found(Rl.Size.room(Rl.Table.size(Sp.Tab(cs)), R.Size(b)), cs, R.Size(b), Ps(b), {==}),
        (%ei : Low(_, n); (%Equal.sym(Rl.Relocation, d0, d, at) : Low(Rl.Relocation.new(b, Ps(b), _), n); low)))
