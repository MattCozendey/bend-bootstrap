# The four steps of a turn
# ========================
#
# A turn puts a function in a free cell or at the end, takes one out, or writes one again in its own cell. After each of them the
# store is a row again.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./marks.bend as Mk
import ./marks_row.bend as Mr
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./store_ops.bend as So
import ./store_state.bend as Ss
import ./trace.bend as Tc

def Tab(cs: R.Cells()) -> Rl.Table():
  Ce.Tab(cs, Bt.MonTree.none{})

def Key(b: Cd.Body) -> S.Name():
  Lk.Body.key(b)

def Absent(names: R.Names(), +k: S.Name()) -> Data:
  {Nm.Trie.get(Nat, k, names) == None{} : Maybe<&2, Nat>}

def fits.real(+b: Cd.Body, +w: Nat, +p: Nat, h: So.Fits(b, w, p)) -> L.Real(Rl.Cell{0n, w, p, Some{b}}):
  K.p2.fst(L.Real(Rl.Cell{0n, w, p, Some{b}}), {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool}, h)

def fits.pieces(+b: Cd.Body, +w: Nat, +p: Nat, h: So.Fits(b, w, p)) -> {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool}:
  K.p2.snd(L.Real(Rl.Cell{0n, w, p, Some{b}}), {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool}, h)

# In a free cell
# --------------

def st.fill(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count),
  +row: R.Row(Ce.Mid(as, Tc.Hollow(j, w, p), bs), 0n, count), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Hollow(j, w, p), bs)>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), +xs: P.Fs(), +m0: R.Names(),
  +q: Maybe<&2, S.Name()>, +marks: Mk.Marked(R.Frags(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), js, xs, m0, names, q), +wait: So.Waits(q, Key(b)), +new: Absent(names, Key(b)), +fit: So.Fits(b, w, p)) ->
  So.St<Rl.Relocation.write(j, w, p, b, Rl.Body.pieces(b), names, cl, Tab(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), count, T.Merge(js, Rl.Callers.get(cl, Key(b)))), Ce.Mid(as, Tc.Held(j, w, p, b), bs), xs, m0, None{}>:
  +old = Tc.Hollow(j, w, p)
  +c = Tc.Held(j, w, p, b)
  +k = Key(b)
  +js1 = T.Merge(js, Rl.Callers.get(cl, k))
  +row1 = So.row.with(as, old, c, bs, 0n, count, row, {==}, {==}, fits.pieces(b, w, p, fit))
  +two = So.mark.name(js, names, cl, Ce.Mid(as, old, bs), k, wj, pj, tr)
  +names1 = Nm.Trie.set(Nat, k, Some{j}, names)
  So.St{names1, Tc.Added(b, j, cl), count, So.Changed(c, js1), small,
    (%Equal.sym(Rl.Relocation, Rl.Relocation.write(j, w, p, b, Rl.Body.pieces(b), names, cl, Tab(Ce.Mid(as, old, bs)), count, js1), Fi.Store.at(names1, Tc.Added(b, j, cl), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), count, So.Changed(c, js1)),
      So.write.held(j, w, p, b, names, cl, Tab(Ce.Mid(as, old, bs)), count, js1)) : {Fi.Store.at(names1, Tc.Added(b, j, cl), Tab(Ce.Mid(as, c, bs)), count, So.Changed(c, js1)) == _ : Rl.Relocation};
      Equal.cong(Rl.Table(), Rl.Relocation, x => Fi.Store.at(names1, Tc.Added(b, j, cl), x, count, So.Changed(c, js1)), Tab(Ce.Mid(as, c, bs)), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c),
        Equal.sym(Rl.Table(), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), Tab(Ce.Mid(as, c, bs)), Ce.tab.put(as, old, c, bs, count, small, row, {==})))),
    row1, Tc.Trace.fill{names, cl, as, bs, j, w, p, b, count, small, row1, tr, new, {==}, {==}, {==}},
    So.wf.new(c, js1, K.p2.fst(T.Wf(js1), Ss.Path<js1>, two)), Ss.path.puts(R.Frags.cell(c), js1, K.p2.snd(T.Wf(js1), Ss.Path<js1>, two)),
    So.reals.with(as, old, c, bs, reals, So.real.held(b, j, w, p, fits.real(b, w, p, fit))),
    So.marks.new(as, c, bs, count, small, row1, js, wj, names, cl, Ce.Mid(as, old, bs), tr, xs, m0, names, k, Some{j}, So.lone.both(as, old, bs, count, row, k),
      So.both.wait(as, bs, js, xs, m0, names, k, q, wait, So.both.of(as, old, bs, js, xs, m0, names, q, marks)))}

# At the end
# ----------

def st.end(+cs: R.Cells(), +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(Nat.add(count, p)),
  +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(cs), +xs: P.Fs(), +m0: R.Names(),
  +q: Maybe<&2, S.Name()>, +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, q), +wait: So.Waits(q, Key(b)), +new: Absent(names, Key(b)), +fit: So.Fits(b, w, p)) ->
  So.St<Rl.Relocation.write(count, w, p, b, Rl.Body.pieces(b), names, cl, Tab(cs), Nat.add(count, p), T.Merge(js, Rl.Callers.get(cl, Key(b)))), Ce.Mid(cs, Tc.Held(count, w, p, b), Nil{}), xs, m0, None{}>:
  +c = Tc.Held(count, w, p, b)
  +k = Key(b)
  +js1 = T.Merge(js, Rl.Callers.get(cl, k))
  +n = Nat.add(count, p)
  +row1 = R.row.app(cs, 0n, count, n, [c], row, ({==}, (fits.pieces(b, w, p, fit), K.add.comm(p, count))))
  +two = So.mark.name(js, names, cl, cs, k, wj, pj, tr)
  +names1 = Nm.Trie.set(Nat, k, Some{count}, names)
  So.St{names1, Tc.Added(b, count, cl), n, So.Changed(c, js1), small,
    (%Equal.sym(Rl.Relocation, Rl.Relocation.write(count, w, p, b, Rl.Body.pieces(b), names, cl, Tab(cs), n, js1), Fi.Store.at(names1, Tc.Added(b, count, cl), Rl.Table.set.u32(Tab(cs), U32.from_nat(count), c), n, So.Changed(c, js1)),
      So.write.held(count, w, p, b, names, cl, Tab(cs), n, js1)) : {Fi.Store.at(names1, Tc.Added(b, count, cl), Tab(Ce.Mid(cs, c, Nil{})), n, So.Changed(c, js1)) == _ : Rl.Relocation};
      Equal.cong(Rl.Table(), Rl.Relocation, x => Fi.Store.at(names1, Tc.Added(b, count, cl), x, n, So.Changed(c, js1)), Tab(Ce.Mid(cs, c, Nil{})), Rl.Table.set.u32(Tab(cs), U32.from_nat(count), c),
        Ce.tab.app(cs, [c], Bt.MonTree.none{}))),
    row1, Tc.Trace.end{names, cl, cs, count, w, p, b, n, small, row1, tr, new, {==}, {==}, {==}},
    So.wf.new(c, js1, K.p2.fst(T.Wf(js1), Ss.Path<js1>, two)), Ss.path.puts(R.Frags.cell(c), js1, K.p2.snd(T.Wf(js1), Ss.Path<js1>, two)),
    So.reals.app(cs, [c], reals, (So.real.held(b, count, w, p, fits.real(b, w, p, fit)), Unit{})),
    So.marks.new(cs, c, Nil{}, n, small, row1, js, wj, names, cl, cs, tr, xs, m0, names, k, Some{count}, (Mr.lone.all(R.Frags(cs), 0n, k, R.row.numbered(cs, 0n, count, row)), Unit{}),
      So.both.wait(cs, Nil{}, js, xs, m0, names, k, q, wait, (marks, Unit{})))}

# Out of the row
# --------------

def Freed(+cs: R.Cells(), +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +c: Rl.Cell, removed: Bool) -> Rl.Relocation:
  Rl.Relocation.free(Some{c}, removed, Fi.Store.at(names, cl, Tab(cs), count, js))

# what a freed cell writes
def free.is(+cs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), removed: Bool) ->
  {Fi.Store.at(Nm.Trie.set(Nat, Key(b), None{}, names), Tc.Dropped(b, j, cl), Rl.Table.set.u32(Tab(cs), U32.from_nat(j), Tc.Hollow(j, w, p)), count,
    So.Changed(Tc.Hollow(j, w, p), Bool.pick(Cl.Tr(), removed, T.Merge(js, Rl.Callers.get(Tc.Dropped(b, j, cl), Key(b))), js))) == Freed(cs, names, cl, count, js, Tc.Held(j, w, p, b), removed) : Rl.Relocation}:
  match b removed:
    case Cd.Body{+f, +top, +m, +ws} True{}:
      +b0 : Cd.Body = Cd.Body{f, top, m, ws}
      +js1 = T.Merge(js, Rl.Callers.get(Tc.Dropped(b0, j, cl), Lk.Fn.key(f)))
      Equal.cong(Cl.Tr(), Rl.Relocation, x => Fi.Store.at(Nm.Trie.set(Nat, Lk.Fn.key(f), None{}, names), Tc.Dropped(b0, j, cl), Rl.Table.set.u32(Tab(cs), U32.from_nat(j), Tc.Hollow(j, w, p)), count, x),
        So.Changed(Tc.Hollow(j, w, p), js1), Rl.Changes.clear(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js1, j, w, 0n, Rl.Changes.pad(w))),
        Equal.sym(Cl.Tr(), Rl.Changes.clear(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js1, j, w, 0n, Rl.Changes.pad(w))), So.Changed(Tc.Hollow(j, w, p), js1), P.clear.puts(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js1, j, w, 0n, Rl.Changes.pad(w)))))
    case Cd.Body{+f, +top, +m, +ws} False{}:
      +b0 : Cd.Body = Cd.Body{f, top, m, ws}
      Equal.cong(Cl.Tr(), Rl.Relocation, x => Fi.Store.at(Nm.Trie.set(Nat, Lk.Fn.key(f), None{}, names), Tc.Dropped(b0, j, cl), Rl.Table.set.u32(Tab(cs), U32.from_nat(j), Tc.Hollow(j, w, p)), count, x),
        So.Changed(Tc.Hollow(j, w, p), js), Rl.Changes.clear(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js, j, w, 0n, Rl.Changes.pad(w))),
        Equal.sym(Cl.Tr(), Rl.Changes.clear(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js, j, w, 0n, Rl.Changes.pad(w))), So.Changed(Tc.Hollow(j, w, p), js), P.clear.puts(Nat.sub(p, 1n), 1n+j, Rl.Changes.set(js, j, w, 0n, Rl.Changes.pad(w)))))

# a cell needs a piece at least
def one.body(b: Cd.Body) -> {Nat.is_le(1n, Rl.Body.pieces(b)) == True{} : Bool}:
  match b:
    case Cd.Body{_, _, _, +ws}:
      %Equal.sym(Nat, Rl.Pieces.count(ws, 1n), 1n+Rl.Pieces.count(ws, 0n), P.count.more(ws, 0n)) : {Nat.is_le(1n, _) == True{} : Bool}
      K.le.of_zero(Rl.Pieces.count(ws, 0n))

def one.le(+b: Cd.Body, +p: Nat, +le: {Nat.is_le(Rl.Body.pieces(b), p) == True{} : Bool}) -> {Nat.is_le(1n, p) == True{} : Bool}:
  K.le.trans(1n, Rl.Body.pieces(b), p, one.body(b), le)

# the name that waits after the function k is taken out
def Moves(removed: Bool, +k: S.Name()) -> Maybe<&2, S.Name()>:
  match removed:
    case True{}:
      None{}
    case False{}:
      Some{k}

def freed.wf(removed: Bool, +js: Cl.Tr(), +names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +k: S.Name(), +wj: T.Wf(js), +pj: Ss.Path<js>, +tr: Tc.Trace<names, cl, cs>) ->
  K.P2(T.Wf(Bool.pick(Cl.Tr(), removed, T.Merge(js, Rl.Callers.get(cl, k)), js)), Ss.Path<Bool.pick(Cl.Tr(), removed, T.Merge(js, Rl.Callers.get(cl, k)), js)>):
  match removed:
    case True{}:
      So.mark.name(js, names, cl, cs, k, wj, pj, tr)
    case False{}:
      (wj, pj)

def freed.marks(removed: Bool, +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +count: Nat, +small: P.Small(count), +row1: R.Row(Ce.Mid(as, Tc.Hollow(j, w, p), bs), 0n, count), +js: Cl.Tr(), +wj: T.Wf(js),
  +names1: R.Names(), +cl1: Rl.Callers(), +tr1: Tc.Trace<names1, cl1, Ce.Mid(as, Tc.Hollow(j, w, p), bs)>, +xs: P.Fs(), +m0: R.Names(), +names: R.Names(), +k: S.Name(), +both: So.Both(as, bs, js, xs, m0, names, None{})) ->
  Mk.Marked(R.Frags(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), So.Changed(Tc.Hollow(j, w, p), Bool.pick(Cl.Tr(), removed, T.Merge(js, Rl.Callers.get(cl1, k)), js)), xs, m0, Nm.Trie.set(Nat, k, None{}, names), Moves(removed, k)):
  match removed:
    case True{}:
      +c = Tc.Hollow(j, w, p)
      So.marks.new(as, c, bs, count, small, row1, js, wj, names1, cl1, Ce.Mid(as, c, bs), tr1, xs, m0, names, k, None{}, So.lone.both(as, c, bs, count, row1, k), So.both.wait(as, bs, js, xs, m0, names, k, None{}, Unit{}, both))
    case False{}:
      So.marks.lose(as, Tc.Hollow(j, w, p), bs, count, small, row1, js, xs, m0, names, k, None{}, both)

def st.free(+removed: Bool, +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count),
  +row: R.Row(Ce.Mid(as, Tc.Held(j, w, p, b), bs), 0n, count), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Held(j, w, p, b), bs)>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), +xs: P.Fs(), +m0: R.Names(),
  +marks: Mk.Marked(R.Frags(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), js, xs, m0, names, None{})) ->
  So.St<Freed(Ce.Mid(as, Tc.Held(j, w, p, b), bs), names, cl, count, js, Tc.Held(j, w, p, b), removed), Ce.Mid(as, Tc.Hollow(j, w, p), bs), xs, m0, Moves(removed, Key(b))>:
  +old = Tc.Held(j, w, p, b)
  +c = Tc.Hollow(j, w, p)
  +k = Key(b)
  +cl1 = Tc.Dropped(b, j, cl)
  +names1 = Nm.Trie.set(Nat, k, None{}, names)
  +js1 = Bool.pick(Cl.Tr(), removed, T.Merge(js, Rl.Callers.get(cl1, k)), js)
  +row1 = So.row.with(as, old, c, bs, 0n, count, row, {==}, {==}, one.le(b, p, R.row.least(old, bs, j, count, So.right(as, old, bs, count, row))))
  +tr1 : Tc.Trace<names1, cl1, Ce.Mid(as, c, bs)> = Tc.Trace.free{names, cl, as, bs, j, w, p, b, count, small, row, tr, {==}, {==}, {==}}
  +two = freed.wf(removed, js, names1, cl1, Ce.Mid(as, c, bs), k, wj, pj, tr1)
  So.St{names1, cl1, count, So.Changed(c, js1), small,
    Equal.trans(Rl.Relocation, Fi.Store.at(names1, cl1, Tab(Ce.Mid(as, c, bs)), count, So.Changed(c, js1)), Fi.Store.at(names1, cl1, Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), count, So.Changed(c, js1)), Freed(Ce.Mid(as, old, bs), names, cl, count, js, old, removed),
      Equal.cong(Rl.Table(), Rl.Relocation, x => Fi.Store.at(names1, cl1, x, count, So.Changed(c, js1)), Tab(Ce.Mid(as, c, bs)), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c),
        Equal.sym(Rl.Table(), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), Tab(Ce.Mid(as, c, bs)), Ce.tab.put(as, old, c, bs, count, small, row, {==}))),
      free.is(Ce.Mid(as, old, bs), j, w, p, b, names, cl, count, js, removed)),
    row1, tr1, So.wf.new(c, js1, K.p2.fst(T.Wf(js1), Ss.Path<js1>, two)), Ss.path.puts(R.Frags.cell(c), js1, K.p2.snd(T.Wf(js1), Ss.Path<js1>, two)),
    So.reals.with(as, old, c, bs, reals, Unit{}),
    freed.marks(removed, as, bs, j, w, p, count, small, row1, js, wj, names1, cl1, tr1, xs, m0, names, k, So.both.of(as, old, bs, js, xs, m0, names, None{}, marks))}

# In its own cell
# ---------------

def key.self(+k: S.Name()) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  Np.name.refl(k)

def listed.one(m: Maybe<&2, Nat>, +j: Nat, h: {[j] == Tc.Listed(m) : Tc.Ns()}) -> {m == Some{j} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Tc.cons.nil({None{} == Some{j} : Maybe<&2, Nat>}, j, Nil{}, h)
    case Some{+i}:
      Equal.sym(Maybe<&2, Nat>, Some{j}, Some{i}, Equal.cong(Tc.Ns(), Maybe<&2, Nat>, l => List.head(&2, Nat, l), [j], [i], h))

# a function of the row has its index under its name
def name.of(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, -cl: Rl.Callers(), +names: R.Names(), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Held(j, w, p, b), bs)>) -> {Nm.Trie.get(Nat, Key(b), names) == Some{j} : Maybe<&2, Nat>}:
  +k = Key(b)
  +c = Tc.Held(j, w, p, b)
  +mine : {Tc.Mine(c, k) == [j] : Tc.Ns()} = Tc.mine.eq(True{}, k, b, j, w, p, key.self(k))
  +m = Nm.Trie.get(Nat, k, names)
  +are = Tc.names.are(names, cl, Ce.Mid(as, c, bs), k, tr)
  +open : {K.app(Nat, Tc.Those(as, k), Con{j, Tc.Those(bs, k)}) == Tc.Listed(m) : Tc.Ns()} =
    (%mine : {K.app(Nat, Tc.Those(as, k), K.app(Nat, _, Tc.Those(bs, k))) == Tc.Listed(m) : Tc.Ns()}; (%Tc.all.mid(as, c, bs, k) : {_ == Tc.Listed(m) : Tc.Ns()}; are))
  +two = Tc.only.one(Tc.Those(as, k), j, Tc.Those(bs, k), m, open)
  listed.one(m, j, (%mine : {_ == Tc.Listed(m) : Tc.Ns()}; (%Tc.mid.only(as, c, bs, k, two) : {_ == Tc.Listed(m) : Tc.Ns()}; are)))

def st.again(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +o: Cd.Body, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count),
  +row: R.Row(Ce.Mid(as, Tc.Held(j, w, p, o), bs), 0n, count), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Held(j, w, p, o), bs)>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(Ce.Mid(as, Tc.Held(j, w, p, o), bs)), +xs: P.Fs(), +m0: R.Names(),
  +marks: Mk.Marked(R.Frags(Ce.Mid(as, Tc.Held(j, w, p, o), bs)), js, xs, m0, names, None{}), +same: {Key(o) == Key(b) : S.Name()}, +fit: So.Fits(b, w, p)) ->
  So.St<Rl.Relocation.write(j, w, p, b, Rl.Body.pieces(b), names, Tc.Dropped(o, j, cl), Tab(Ce.Mid(as, Tc.Held(j, w, p, o), bs)), count, js), Ce.Mid(as, Tc.Held(j, w, p, b), bs), xs, m0, None{}>:
  +old = Tc.Held(j, w, p, o)
  +c = Tc.Held(j, w, p, b)
  +k = Key(b)
  +cl0 = Tc.Dropped(o, j, cl)
  +cl1 = Tc.Added(b, j, cl0)
  +names1 = Nm.Trie.set(Nat, k, Some{j}, names)
  +row1 = So.row.with(as, old, c, bs, 0n, count, row, {==}, {==}, fits.pieces(b, w, p, fit))
  So.St{names1, cl1, count, So.Changed(c, js), small,
    (%Equal.sym(Rl.Relocation, Rl.Relocation.write(j, w, p, b, Rl.Body.pieces(b), names, cl0, Tab(Ce.Mid(as, old, bs)), count, js), Fi.Store.at(names1, cl1, Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), count, So.Changed(c, js)),
      So.write.held(j, w, p, b, names, cl0, Tab(Ce.Mid(as, old, bs)), count, js)) : {Fi.Store.at(names1, cl1, Tab(Ce.Mid(as, c, bs)), count, So.Changed(c, js)) == _ : Rl.Relocation};
      Equal.cong(Rl.Table(), Rl.Relocation, x => Fi.Store.at(names1, cl1, x, count, So.Changed(c, js)), Tab(Ce.Mid(as, c, bs)), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c),
        Equal.sym(Rl.Table(), Rl.Table.set.u32(Tab(Ce.Mid(as, old, bs)), U32.from_nat(j), c), Tab(Ce.Mid(as, c, bs)), Ce.tab.put(as, old, c, bs, count, small, row, {==})))),
    row1, Tc.Trace.again{names, cl, as, bs, j, w, p, o, b, count, small, row, row1, tr, same, {==}, {==}, {==}},
    So.wf.new(c, js, wj), Ss.path.puts(R.Frags.cell(c), js, pj),
    So.reals.with(as, old, c, bs, reals, So.real.held(b, j, w, p, fits.real(b, w, p, fit))),
    So.marks.stay(as, c, bs, count, small, row1, js, xs, m0, names, k, j, (%same : {Nm.Trie.get(Nat, _, names) == Some{j} : Maybe<&2, Nat>}; name.of(as, bs, j, w, p, o, cl, names, tr)),
      So.both.of(as, old, bs, js, xs, m0, names, None{}, marks))}
