# Each step of a turn keeps the store a row
# =========================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./marks.bend as Mk
import ./marks_row.bend as Mr
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./store_state.bend as Ss
import ./trace.bend as Tc

type St<-d: Rl.Relocation, -cs: R.Cells(), -xs: P.Fs(), -m0: R.Names(), -q: Maybe<&2, S.Name()>> is Data:
  St{names: R.Names(), cl: Rl.Callers(), t: Rl.Table(), count: Nat, js: Cl.Tr(), at: {Fi.Store.at(names, cl, t, count, js) == d : Rl.Relocation},
    row: R.Row(cs, 0n, count), tab: {Ce.Tab(cs, Bt.MonTree.none{}) == t : Rl.Table()}, tr: Tc.Trace<names, cl, cs>, wj: T.Wf(js), pj: Ss.Path<js>, reals: L.Reals(cs),
    marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, q)}

# Rows
# ----

def row.with(as: R.Cells(), +c: Rl.Cell, +d: Rl.Cell, +bs: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(Ce.Mid(as, c, bs), i, n), +ei: {R.Index(d) == R.Index(c) : Nat}, +ep: {R.Pieces(d) == R.Pieces(c) : Nat},
  +le: {Nat.is_le(R.Least(d), R.Pieces(d)) == True{} : Bool}) -> R.Row(Ce.Mid(as, d, bs), i, n):
  match as:
    case Nil{}:
      (Equal.trans(Nat, R.Index(d), R.Index(c), i, ei, R.row.index(c, bs, i, n, r)), (le, (%Equal.sym(Nat, R.Pieces(d), R.Pieces(c), ep) : R.Row(bs, Nat.add(_, i), n); R.row.rest(c, bs, i, n, r))))
    case Con{+a, +rest}:
      (R.row.index(a, Ce.Mid(rest, c, bs), i, n, r), (R.row.least(a, Ce.Mid(rest, c, bs), i, n, r), row.with(rest, c, d, bs, Nat.add(R.Pieces(a), i), n, R.row.rest(a, Ce.Mid(rest, c, bs), i, n, r), ei, ep, le)))

def left(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, c, bs), 0n, n)) -> R.Row(as, 0n, R.Index(c)):
  K.p2.fst(R.Row(as, 0n, R.Index(c)), R.Row(Con{c, bs}, R.Index(c), n), Ce.row.split(as, c, bs, 0n, n, r))

def right(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, c, bs), 0n, n)) -> R.Row(Con{c, bs}, R.Index(c), n):
  K.p2.snd(R.Row(as, 0n, R.Index(c)), R.Row(Con{c, bs}, R.Index(c), n), Ce.row.split(as, c, bs, 0n, n, r))

def reals.with(as: R.Cells(), +c: Rl.Cell, +d: Rl.Cell, +bs: R.Cells(), h: L.Reals(Ce.Mid(as, c, bs)), g: L.Real(d)) -> L.Reals(Ce.Mid(as, d, bs)):
  match as h:
    case Nil{} Tuple{_, more}:
      (g, more)
    case Con{+a, +rest} Tuple{e, more}:
      (e, reals.with(rest, c, d, bs, more, g))

def reals.app(as: R.Cells(), +bs: R.Cells(), h: L.Reals(as), g: L.Reals(bs)) -> L.Reals(K.app(Rl.Cell, as, bs)):
  match as h:
    case Nil{} _:
      g
    case Con{+a, +rest} Tuple{e, more}:
      (e, reals.app(rest, bs, more, g))

# The pieces on both sides
# ------------------------

def Hi(+c: Rl.Cell) -> Nat:
  Nat.add(R.Len(R.Frags.cell(c)), R.Index(c))

def hi.is(+c: Rl.Cell, +bs: R.Cells(), +n: Nat, +r: R.Row(Con{c, bs}, R.Index(c), n)) -> {Hi(c) == Nat.add(R.Pieces(c), R.Index(c)) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(x, R.Index(c)), R.Len(R.Frags.cell(c)), R.Pieces(c), R.cell.len(c, R.row.least(c, bs, R.Index(c), n, r)))

def small.of(+j: Nat, +n: Nat, +small: P.Small(n), +le: {Nat.is_le(j, n) == True{} : Bool}) -> P.Small(j):
  N.fits.le(Nu.n32(), j, n, le, small)

def far.a(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n)) -> Mr.Far(R.Frags(as), R.Index(c), Hi(c)):
  +l = left(as, c, bs, n, r)
  +j = R.Index(c)
  Mr.far.low(R.Frags(as), 0n, j, Hi(c), small.of(j, n, small, Sa.row.le(Con{c, bs}, j, n, right(as, c, bs, n, r))), R.row.numbered(as, 0n, j, l),
    (%Equal.sym(Nat, Nat.add(R.Len(R.Frags(as)), 0n), j, R.row.len(as, 0n, j, l)) : {Nat.is_le(_, j) == True{} : Bool}; K.le.refl(j)))

def far.b(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n)) -> Mr.Far(R.Frags(bs), R.Index(c), Hi(c)):
  +j = R.Index(c)
  +g = right(as, c, bs, n, r)
  +i = Nat.add(R.Pieces(c), j)
  +rest = R.row.rest(c, bs, j, n, g)
  Mr.far.high(R.Frags(bs), i, j, Hi(c), n, small, R.row.numbered(bs, i, n, rest), (%Equal.sym(Nat, Hi(c), i, hi.is(c, bs, n, g)) : {Nat.is_le(_, i) == True{} : Bool}; K.le.refl(i)),
    (%Equal.sym(Nat, Nat.add(R.Len(R.Frags(bs)), i), n, R.row.len(bs, i, n, rest)) : {Nat.is_le(_, n) == True{} : Bool}; K.le.refl(n)))

def fit.c(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, c, bs), 0n, n)) -> P.Fit(R.Frags.cell(c), R.Index(c), n):
  Sa.row.fit(c, bs, R.Index(c), n, right(as, c, bs, n, r))

# the marks of the cell c and of both sides are those of the row
def join(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n), +t: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>,
  a: Mk.Marked(R.Frags(as), P.Puts(R.Frags.cell(c), t), xs, m0, m, q), b: Mk.Marked(R.Frags(bs), P.Puts(R.Frags.cell(c), t), xs, m0, m, q)) -> Mk.Marked(R.Frags(Ce.Mid(as, c, bs)), P.Puts(R.Frags.cell(c), t), xs, m0, m, q):
  +js = P.Puts(R.Frags.cell(c), t)
  +y = R.Frags.cell(c)
  +self = Mr.marked.self(y, R.Index(c), js, xs, m0, m, q, R.cell.numbered(c), P.puts.holds(y, t, R.Index(c), n, small, fit.c(as, c, bs, n, r)))
  %Equal.sym(P.Fs(), R.Frags(Ce.Mid(as, c, bs)), K.app(Rl.Fragment, R.Frags(as), K.app(Rl.Fragment, y, R.Frags(bs))), R.frags.app(as, Con{c, bs})) : Mk.Marked(_, js, xs, m0, m, q)
  Mk.marked.app(R.Frags(as), K.app(Rl.Fragment, y, R.Frags(bs)), js, xs, m0, m, q, a, Mk.marked.app(y, R.Frags(bs), js, xs, m0, m, q, self, b))

def Both(+as: R.Cells(), +bs: R.Cells(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>) -> Data:
  K.P2(Mk.Marked(R.Frags(as), js, xs, m0, m, q), Mk.Marked(R.Frags(bs), js, xs, m0, m, q))

def both.of(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>, h: Mk.Marked(R.Frags(Ce.Mid(as, c, bs)), js, xs, m0, m, q)) -> Both(as, bs, js, xs, m0, m, q):
  +y = R.Frags.cell(c)
  +tail = K.app(Rl.Fragment, y, R.Frags(bs))
  +two = Mk.marked.split(R.Frags(as), tail, js, xs, m0, m, q, (%R.frags.app(as, Con{c, bs}) : Mk.Marked(_, js, xs, m0, m, q); h))
  +more = Mk.marked.split(y, R.Frags(bs), js, xs, m0, m, q, K.p2.snd(Mk.Marked(R.Frags(as), js, xs, m0, m, q), Mk.Marked(tail, js, xs, m0, m, q), two))
  (K.p2.fst(Mk.Marked(R.Frags(as), js, xs, m0, m, q), Mk.Marked(tail, js, xs, m0, m, q), two), K.p2.snd(Mk.Marked(y, js, xs, m0, m, q), Mk.Marked(R.Frags(bs), js, xs, m0, m, q), more))

# the callers of k may wait, and no others
def Waits(q: Maybe<&2, S.Name()>, +k: S.Name()) -> Data:
  match q:
    case None{}:
      Unit
    case Some{l}:
      {l == k : S.Name()}

def both.wait(+as: R.Cells(), +bs: R.Cells(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), q: Maybe<&2, S.Name()>, +e: Waits(q, k), h: Both(as, bs, js, xs, m0, m, q)) -> Both(as, bs, js, xs, m0, m, Some{k}):
  match q h:
    case None{} Tuple{a, b}:
      (Mr.marked.wait(R.Frags(as), js, xs, m0, m, k, a), Mr.marked.wait(R.Frags(bs), js, xs, m0, m, k, b))
    case Some{+l} g:
      %e : Both(as, bs, js, xs, m0, m, Some{_})
      g

def LoneBoth(+as: R.Cells(), +bs: R.Cells(), +cs: R.Cells(), +k: S.Name()) -> Data:
  K.P2(Mr.Lone(R.Frags(as), R.Frags(cs), k), Mr.Lone(R.Frags(bs), R.Frags(cs), k))

def lone.both(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, c, bs), 0n, n), +k: S.Name()) -> LoneBoth(as, bs, Ce.Mid(as, c, bs), k):
  +cs = Ce.Mid(as, c, bs)
  +fs = R.Frags(cs)
  +y = R.Frags.cell(c)
  +tail = K.app(Rl.Fragment, y, R.Frags(bs))
  +two = Mr.lone.split(R.Frags(as), tail, fs, k, (%R.frags.app(as, Con{c, bs}) : Mr.Lone(_, fs, k); Mr.lone.all(fs, 0n, k, R.row.numbered(cs, 0n, n, r))))
  +more = Mr.lone.split(y, R.Frags(bs), fs, k, K.p2.snd(Mr.Lone(R.Frags(as), fs, k), Mr.Lone(tail, fs, k), two))
  (K.p2.fst(Mr.Lone(R.Frags(as), fs, k), Mr.Lone(tail, fs, k), two), K.p2.snd(Mr.Lone(y, fs, k), Mr.Lone(R.Frags(bs), fs, k), more))

# the marks when the name k gets a new slot, or none
def marks.new(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n), +js: Cl.Tr(), +wj: T.Wf(js), -names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +tr: Tc.Trace<names, cl, cs>,
  +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>, lone: LoneBoth(as, bs, cs, k), h: Both(as, bs, js, xs, m0, m, Some{k})) ->
  Mk.Marked(R.Frags(Ce.Mid(as, c, bs)), P.Puts(R.Frags.cell(c), T.Merge(js, Rl.Callers.get(cl, k))), xs, m0, Nm.Trie.set(Nat, k, v, m), None{}):
  (la, lb) = lone
  (a, b) = h
  +f = fit.c(as, c, bs, n, r)
  join(as, c, bs, n, small, r, T.Merge(js, Rl.Callers.get(cl, k)), xs, m0, Nm.Trie.set(Nat, k, v, m), None{},
    Mr.beside.new(R.Frags(as), R.Frags.cell(c), R.Index(c), n, small, f, js, wj, names, cl, cs, tr, xs, m0, m, k, v, far.a(as, c, bs, n, small, r), la, a),
    Mr.beside.new(R.Frags(bs), R.Frags.cell(c), R.Index(c), n, small, f, js, wj, names, cl, cs, tr, xs, m0, m, k, v, far.b(as, c, bs, n, small, r), lb, b))

def marks.lose(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>, h: Both(as, bs, js, xs, m0, m, None{})) ->
  Mk.Marked(R.Frags(Ce.Mid(as, c, bs)), P.Puts(R.Frags.cell(c), js), xs, m0, Nm.Trie.set(Nat, k, v, m), Some{k}):
  (a, b) = h
  +f = fit.c(as, c, bs, n, r)
  join(as, c, bs, n, small, r, js, xs, m0, Nm.Trie.set(Nat, k, v, m), Some{k},
    Mr.beside.lose(R.Frags(as), R.Frags.cell(c), R.Index(c), n, small, f, js, xs, m0, m, k, v, far.a(as, c, bs, n, small, r), a),
    Mr.beside.lose(R.Frags(bs), R.Frags.cell(c), R.Index(c), n, small, f, js, xs, m0, m, k, v, far.b(as, c, bs, n, small, r), b))

def marks.stay(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, c, bs), 0n, n), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +s: Nat, +es: {Nm.Trie.get(Nat, k, m) == Some{s} : Maybe<&2, Nat>}, h: Both(as, bs, js, xs, m0, m, None{})) ->
  Mk.Marked(R.Frags(Ce.Mid(as, c, bs)), P.Puts(R.Frags.cell(c), js), xs, m0, Nm.Trie.set(Nat, k, Some{s}, m), None{}):
  (a, b) = h
  +f = fit.c(as, c, bs, n, r)
  join(as, c, bs, n, small, r, js, xs, m0, Nm.Trie.set(Nat, k, Some{s}, m), None{},
    Mr.beside.stay(R.Frags(as), R.Frags.cell(c), R.Index(c), n, small, f, js, xs, m0, m, k, s, es, far.a(as, c, bs, n, small, r), a),
    Mr.beside.stay(R.Frags(bs), R.Frags.cell(c), R.Index(c), n, small, f, js, xs, m0, m, k, s, es, far.b(as, c, bs, n, small, r), b))

# A write
# -------

def Changed(+c: Rl.Cell, t: Cl.Tr()) -> Cl.Tr():
  P.Puts(R.Frags.cell(c), t)

def write.held(+j: Nat, +w: Nat, +p: Nat, b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) ->
  {Rl.Relocation.write(j, w, p, b, Rl.Body.pieces(b), names, cl, t, count, js) ==
    Fi.Store.at(Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, names), Tc.Added(b, j, cl), Rl.Table.set.u32(t, U32.from_nat(j), Tc.Held(j, w, p, b)), count, Changed(Tc.Held(j, w, p, b), js)) : Rl.Relocation}:
  match b:
    case Cd.Body{+f, +top, +m, +ws}:
      +pad = Nat.sub(w, U32.to_nat(m))
      +u = Nat.sub(p, Rl.Pieces.count(ws, 1n))
      +names1 = Nm.Trie.set(Nat, Lk.Fn.key(f), Some{j}, names)
      +t1 = Rl.Table.set.u32(t, U32.from_nat(j), Tc.Held(j, w, p, Cd.Body{f, top, m, ws}))
      +end = Fi.Store.at(names1, Tc.Added(Cd.Body{f, top, m, ws}, j, cl), t1, count, Changed(Tc.Held(j, w, p, Cd.Body{f, top, m, ws}), js))
      +out = Rl.Writes.words(ws, Nil{}, j, w, top, pad, u, Rl.Writes{cl, js})
      %Equal.sym(Rl.Relocation, Rl.Relocation.write(j, w, p, Cd.Body{f, top, m, ws}, Rl.Pieces.count(ws, 1n), names, cl, t, count, js), Fi.Store.at(names1, T.Writes.callers(out), t1, count, P.Writes.changes(out)),
        R.write.is(j, w, p, f, top, m, ws, Rl.Pieces.count(ws, 1n), names, cl, t, count, js)) : {_ == end : Rl.Relocation}
      %Equal.sym(Rl.Callers(), T.Writes.callers(out), Tc.Added(Cd.Body{f, top, m, ws}, j, cl), Cl.words.any(ws, Nil{}, Nil{}, j, w, 0n, top, 0n, pad, 0n, u, 0n, cl, js, Bt.BitTree.none{})) :
        {Fi.Store.at(names1, _, t1, count, P.Writes.changes(out)) == end : Rl.Relocation}
      %Equal.sym(Cl.Tr(), P.Writes.changes(out), P.Puts(P.Split(ws, Nil{}, j, w, top, pad, u), js), P.words.puts(ws, Nil{}, j, w, top, pad, u, cl, js)) :
        {Fi.Store.at(names1, Tc.Added(Cd.Body{f, top, m, ws}, j, cl), t1, count, _) == end : Rl.Relocation}
      {==}

def wf.new(+c: Rl.Cell, +js: Cl.Tr(), +wj: T.Wf(js)) -> T.Wf(Changed(c, js)):
  T.wf.puts(R.Frags.cell(c), js, wj)

def mark.name(+js: Cl.Tr(), +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +k: S.Name(), +wj: T.Wf(js), pj: Ss.Path<js>, +tr: Tc.Trace<names, cl, cs>) -> K.P2(T.Wf(T.Merge(js, Rl.Callers.get(cl, k))), Ss.Path<T.Merge(js, Rl.Callers.get(cl, k))>):
  (T.wf.merge(js, Rl.Callers.get(cl, k), wj, T.sites.get(cl, k, Mk.trace.wf(names, cl, cs, tr))), Ss.Path.join{js, names, cl, cs, k, pj, wj, tr, {==}})

def Fits(b: Cd.Body, +w: Nat, +p: Nat) -> Data:
  K.P2(L.Real(Rl.Cell{0n, w, p, Some{b}}), {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool})

def real.held(b: Cd.Body, +j: Nat, +w: Nat, +p: Nat, h: L.Real(Rl.Cell{0n, w, p, Some{b}})) -> L.Real(Tc.Held(j, w, p, b)):
  match b:
    case Cd.Body{_, _, _, _}:
      h
