# A run of edits keeps the store a row of its functions
# =====================================================

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Ns
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cache_homes.bend as Ch
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_moved.bend as M
import ./first_order.bend as Fd
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./fun_row.bend as Fr
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./marks.bend as Mk
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./row_parts.bend as Rp
import ./store_ops.bend as So
import ./store_state.bend as Ss
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# Names
# -----

def no.name(-d: Dn(), +cs: R.Cells(), -xs: P.Fs(), -m0: R.Names(), -q: Maybe<&2, S.Name()>, st: So.St<d, cs, xs, m0, q>, +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f), +k: S.Name(), +h: {Fo.Has(k, f) == False{} : Bool}) -> Fu.NoName(d, k):
  match st:
    case So.St{+names, +cl, +count, +js, _, at, _, +tr, _, _, _, _}:
      %at : Fu.NoName(_, k)
      Fr.absent(cs, cl, names, k, tr, Equal.trans(Bool, Fo.Has(k, Sa.Funs(cs)), Fo.Has(k, f), False{}, Fo.has.order(Sa.Funs(cs), f, k, ord), h))

def dist.st(-d: Dn(), +cs: R.Cells(), -xs: P.Fs(), -m0: R.Names(), -q: Maybe<&2, S.Name()>, st: So.St<d, cs, xs, m0, q>, +f: Fs(), +ord: Od.Ord(Sa.Funs(cs), f)) -> {Fo.Dist(f) == True{} : Bool}:
  match st:
    case So.St{+names, +cl, _, _, _, _, _, +tr, _, _, _, _}:
      %Fo.dist.order(Sa.Funs(cs), f, ord) : {_ == True{} : Bool}
      Fr.row.dist(cs, cl, names, tr)

def not.t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def head.new(+x: Cd.Body, +f: Fs(), +h: {Fo.Dist(Con{x, f}) == True{} : Bool}) -> {Fo.Has(Fo.Key(x), f) == False{} : Bool}:
  not.t(Fo.Has(Fo.Key(x), f), K.and.l(Bool.not(Fo.Has(Fo.Key(x), f)), Fo.Dist(f), h))

# The cell of a function
# ----------------------

def find.at(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +x: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count),
  +row: R.Row(Ce.Mid(as, Tc.Held(j, w, p, x), bs), 0n, count), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Held(j, w, p, x), bs)>) ->
  {Ru.Find(Fi.Store.at(names, cl, Sp.Tab(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), count, js), Sp.Key(x)) == Some{Tc.Held(j, w, p, x)} : Maybe<&2, Rl.Cell>}:
  +c = Tc.Held(j, w, p, x)
  +t = Sp.Tab(Ce.Mid(as, c, bs))
  %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, Sp.Key(x), names), Some{j}, Sp.name.of(as, bs, j, w, p, x, cl, names, tr)) : {Rl.Store.find.at(_, t) == Some{c} : Maybe<&2, Rl.Cell>}
  Ce.tab.get(as, c, bs, count, small, row)

def held.least(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +x: Cd.Body, +bs: R.Cells(), +n: Nat, +row: R.Row(Ce.Mid(as, Tc.Held(j, w, p, x), bs), 0n, n)) -> {Nat.is_le(Fu.Ps(x), p) == True{} : Bool}:
  R.row.least(Tc.Held(j, w, p, x), bs, j, n, So.right(as, Tc.Held(j, w, p, x), bs, n, row))

def gone.at(+z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +f: Fs(), +cs: R.Cells(), a: Fr.At<x, cs>, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(cs), +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, None{}), +thin: Fu.Thin(z, cs), +grow: Rp.Grown(xs, cs), +ord: Od.Ord(Sa.Funs(cs), Con{x, f})) ->
  Fu.Has<Ru.Gone(x, Fi.Store.at(names, cl, Sp.Tab(cs), count, js)), z, xs, m0, f>:
  match a:
    case Fr.At{+as, +bs, +j, +w, +p, +e}:
      +c = Tc.Held(j, w, p, x)
      +us = Ce.Mid(as, c, bs)
      +back = Equal.sym(R.Cells(), us, cs, e)
      +row1 : R.Row(us, 0n, count) = (%back : R.Row(_, 0n, count); row)
      +tr1 : Tc.Trace<names, cl, us> = (%back : Tc.Trace<names, cl, _>; tr)
      %e : Fu.Has<Ru.Gone(x, Fi.Store.at(names, cl, Sp.Tab(_), count, js)), z, xs, m0, f>
      %Equal.sym(Maybe<&2, Rl.Cell>, Ru.Find(Fi.Store.at(names, cl, Sp.Tab(us), count, js), Sp.Key(x)), Some{c}, find.at(as, bs, j, w, p, x, names, cl, count, js, small, row1, tr1)) :
        Fu.Has<Rl.Relocation.free(_, True{}, Fi.Store.at(names, cl, Sp.Tab(us), count, js)), z, xs, m0, f>
      Fu.Has{Ce.Mid(as, Tc.Hollow(j, w, p), bs),
        Sp.st.free(True{}, as, bs, j, w, p, x, names, cl, count, js, small, row1, tr1, wj, pj, (%back : L.Reals(_); reals), xs, m0, (%back : Mk.Marked(R.Frags(_), js, xs, m0, names, None{}); marks)),
        Fu.thin.with(z, as, j, w, p, Some{x}, None{}, bs, (%back : Fu.Thin(z, _); thin)), Rp.grown.with(xs, as, j, w, p, Some{x}, None{}, bs, held.least(as, j, w, p, x, bs, count, row1), Sp.one.le(x, p, held.least(as, j, w, p, x, bs, count, row1)), (%back : Rp.Grown(xs, _); grow)), Fr.ord.free(as, bs, j, w, p, x, f, (%back : Od.Ord(Sa.Funs(_), Con{x, f}); ord))}

# FACT: a function goes away
def gone.st(-d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +f: Fs(), h: Fu.Has<d, z, xs, m0, Con{x, f}>) -> Fu.Has<Ru.Gone(x, d), z, xs, m0, f>:
  match h:
    case Fu.Has{+cs, So.St{+names, +cl, +count, +js, +small, at, +row, +tr, +wj, +pj, +reals, +marks}, +thin, +grow, +ord}:
      %at : Fu.Has<Ru.Gone(x, _), z, xs, m0, f>
      gone.at(z, xs, m0, x, f, cs, Fr.head.at(cs, x, f, ord), names, cl, count, js, small, row, tr, wj, pj, reals, marks, thin, grow, ord)

# A function in the place of another
# ----------------------------------

def put.is(+c0: Bool, +j: Nat, +w: Nat, +p: Nat, x: Cd.Body, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +e: {(Nat.is_le(R.Size(b), w) && Nat.is_le(Fu.Ps(b), p)) == c0 : Bool}) ->
  {Rl.Relocation.put.at(Some{Tc.Held(j, w, p, x)}, b, Fu.Ps(b), Fi.Store.at(names, cl, t, count, js)) ==
    Ct.If(~Dn(), c0, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, Tc.Dropped(x, j, cl), t, count, js), u => Ru.New(b, Rl.Relocation.free(Some{Tc.Held(j, w, p, x)}, False{}, Fi.Store.at(names, cl, t, count, js)))) : Dn()}:
  match x:
    case Cd.Body{+f, +k, +m, +ws}:
      %e : {Rl.Relocation.put.at(Some{Tc.Held(j, w, p, Cd.Body{f, k, m, ws})}, b, Fu.Ps(b), Fi.Store.at(names, cl, t, count, js)) ==
        Ct.If(~Dn(), _, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, Rl.Callers.drop(ws, j, cl), t, count, js), u => Ru.New(b, Rl.Relocation.free(Some{Tc.Held(j, w, p, Cd.Body{f, k, m, ws})}, False{}, Fi.Store.at(names, cl, t, count, js)))) : Dn()}
      {==}

def put.held(c0: Bool, +z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +b: Cd.Body, +ok: Fu.Ok(z, b), +same: {Sp.Key(x) == Sp.Key(b) : S.Name()}, +f: Fs(), +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat,
  +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +row: R.Row(Ce.Mid(as, Tc.Held(j, w, p, x), bs), 0n, count), +tr: Tc.Trace<names, cl, Ce.Mid(as, Tc.Held(j, w, p, x), bs)>, +wj: T.Wf(js), +pj: Ss.Path<js>,
  +reals: L.Reals(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), +marks: Mk.Marked(R.Frags(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), js, xs, m0, names, None{}), +thin: Fu.Thin(z, Ce.Mid(as, Tc.Held(j, w, p, x), bs)), +grow: Rp.Grown(xs, Ce.Mid(as, Tc.Held(j, w, p, x), bs)), +ord: Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), Con{x, f}),
  +n: Nat, +sn: P.Small(n), +e: {(Nat.is_le(R.Size(b), w) && Nat.is_le(Fu.Ps(b), p)) == c0 : Bool},
  +low: Fu.Low(Ct.If(~Dn(), c0, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, Tc.Dropped(x, j, cl), Sp.Tab(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), count, js),
    u => Ru.New(b, Rl.Relocation.free(Some{Tc.Held(j, w, p, x)}, False{}, Fi.Store.at(names, cl, Sp.Tab(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), count, js)))), n)) ->
  Fu.Has<Ct.If(~Dn(), c0, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, Tc.Dropped(x, j, cl), Sp.Tab(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), count, js),
    u => Ru.New(b, Rl.Relocation.free(Some{Tc.Held(j, w, p, x)}, False{}, Fi.Store.at(names, cl, Sp.Tab(Ce.Mid(as, Tc.Held(j, w, p, x), bs)), count, js)))), z, xs, m0, Con{b, f}>:
  match c0:
    case True{}:
      +le = K.and.l(Nat.is_le(R.Size(b), w), Nat.is_le(Fu.Ps(b), p), e)
      +lp = K.and.r(Nat.is_le(R.Size(b), w), Nat.is_le(Fu.Ps(b), p), e)
      Fu.Has{Ce.Mid(as, Tc.Held(j, w, p, b), bs),
        Sp.st.again(as, bs, j, w, p, x, b, names, cl, count, js, small, row, tr, wj, pj, reals, xs, m0, marks, same, Fu.fits.of(b, w, p, K.p2.fst(M.Sized([b]), Fu.Slim(z, b), ok), le, lp)),
        Fu.thin.with(z, as, j, w, p, Some{x}, Some{b}, bs, thin), Rp.grown.with(xs, as, j, w, p, Some{x}, Some{b}, bs, held.least(as, j, w, p, x, bs, count, row), lp, grow), Fr.ord.again(as, bs, j, w, p, x, b, f, ord)}
    case False{}:
      +us = Ce.Mid(as, Tc.Held(j, w, p, x), bs)
      +vs = Ce.Mid(as, Tc.Hollow(j, w, p), bs)
      +d = Rl.Relocation.free(Some{Tc.Held(j, w, p, x)}, False{}, Fi.Store.at(names, cl, Sp.Tab(us), count, js))
      +st = Sp.st.free(False{}, as, bs, j, w, p, x, names, cl, count, js, small, row, tr, wj, pj, reals, xs, m0, marks)
      +o1 = Fr.ord.free(as, bs, j, w, p, x, f, ord)
      +d0 = Fi.Store.at(names, cl, Sp.Tab(us), count, js)
      +all : So.St<d0, us, xs, m0, None{}> = So.St{names, cl, count, js, small, {==}, row, tr, wj, pj, reals, marks}
      +no = head.new(x, f, dist.st(d0, us, xs, m0, None{}, all, Con{x, f}, ord))
      Fu.new.st(z, b, ok, d, vs, xs, m0, Some{Sp.Key(x)}, st, same, Fu.thin.with(z, as, j, w, p, Some{x}, None{}, bs, thin),
        Rp.grown.with(xs, as, j, w, p, Some{x}, None{}, bs, held.least(as, j, w, p, x, bs, count, row), Sp.one.le(x, p, held.least(as, j, w, p, x, bs, count, row)), grow), f, o1, n, sn,
        no.name(d, vs, xs, m0, Some{Sp.Key(x)}, st, f, o1, Sp.Key(b), (%same : {Fo.Has(_, f) == False{} : Bool}; no)), low)

def put.at(+z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +b: Cd.Body, +ok: Fu.Ok(z, b), +same: {Sp.Key(x) == Sp.Key(b) : S.Name()}, +f: Fs(), +cs: R.Cells(), a: Fr.At<x, cs>, +names: R.Names(), +cl: Rl.Callers(), +count: Nat, +js: Cl.Tr(), +small: P.Small(count), +row: R.Row(cs, 0n, count), +tr: Tc.Trace<names, cl, cs>, +wj: T.Wf(js), +pj: Ss.Path<js>, +reals: L.Reals(cs), +marks: Mk.Marked(R.Frags(cs), js, xs, m0, names, None{}), +thin: Fu.Thin(z, cs), +grow: Rp.Grown(xs, cs), +ord: Od.Ord(Sa.Funs(cs), Con{x, f}),
  +n: Nat, +sn: P.Small(n), +low: Fu.Low(Ru.Put(x, b, Fi.Store.at(names, cl, Sp.Tab(cs), count, js)), n)) -> Fu.Has<Ru.Put(x, b, Fi.Store.at(names, cl, Sp.Tab(cs), count, js)), z, xs, m0, Con{b, f}>:
  match a:
    case Fr.At{+as, +bs, +j, +w, +p, +e}:
      +c = Tc.Held(j, w, p, x)
      +us = Ce.Mid(as, c, bs)
      +back = Equal.sym(R.Cells(), us, cs, e)
      +row1 : R.Row(us, 0n, count) = (%back : R.Row(_, 0n, count); row)
      +tr1 : Tc.Trace<names, cl, us> = (%back : Tc.Trace<names, cl, _>; tr)
      +d = Fi.Store.at(names, cl, Sp.Tab(us), count, js)
      +c0 = Nat.is_le(R.Size(b), w) && Nat.is_le(Fu.Ps(b), p)
      +end = Ct.If(~Dn(), c0, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, Tc.Dropped(x, j, cl), Sp.Tab(us), count, js), u => Ru.New(b, Rl.Relocation.free(Some{c}, False{}, d)))
      +ei : {Ru.Put(x, b, d) == end : Dn()} = (%Equal.sym(Maybe<&2, Rl.Cell>, Ru.Find(d, Sp.Key(x)), Some{c}, find.at(as, bs, j, w, p, x, names, cl, count, js, small, row1, tr1)) : {Rl.Relocation.put.at(_, b, Fu.Ps(b), d) == end : Dn()};
        put.is(c0, j, w, p, x, b, names, cl, Sp.Tab(us), count, js, {==}))
      %e : Fu.Has<Ru.Put(x, b, Fi.Store.at(names, cl, Sp.Tab(_), count, js)), z, xs, m0, Con{b, f}>
      %Equal.sym(Dn(), Ru.Put(x, b, d), end, ei) : Fu.Has<_, z, xs, m0, Con{b, f}>
      put.held(c0, z, xs, m0, x, b, ok, same, f, as, bs, j, w, p, names, cl, count, js, small, row1, tr1, wj, pj, (%back : L.Reals(_); reals), (%back : Mk.Marked(R.Frags(_), js, xs, m0, names, None{}); marks), (%back : Fu.Thin(z, _); thin), (%back : Rp.Grown(xs, _); grow),
        (%back : Od.Ord(Sa.Funs(_), Con{x, f}); ord), n, sn, {==}, (%ei : Fu.Low(_, n); (%back : Fu.Low(Ru.Put(x, b, Fi.Store.at(names, cl, Sp.Tab(_), count, js)), n); low)))

# FACT: b comes in the place of x
def put.st(-d: Dn(), +z: Bool, +xs: P.Fs(), +m0: R.Names(), +x: Cd.Body, +b: Cd.Body, +ok: Fu.Ok(z, b), +same: {Sp.Key(x) == Sp.Key(b) : S.Name()}, +f: Fs(), +n: Nat, +sn: P.Small(n), h: Fu.Has<d, z, xs, m0, Con{x, f}>, low: Fu.Low(Ru.Put(x, b, d), n)) ->
  Fu.Has<Ru.Put(x, b, d), z, xs, m0, Con{b, f}>:
  match h:
    case Fu.Has{+cs, So.St{+names, +cl, +count, +js, +small, +at, +row, +tr, +wj, +pj, +reals, +marks}, +thin, +grow, +ord}:
      +d0 = Fi.Store.at(names, cl, Sp.Tab(cs), count, js)
      %at : Fu.Has<Ru.Put(x, b, _), z, xs, m0, Con{b, f}>
      put.at(z, xs, m0, x, b, ok, same, f, cs, Fr.head.at(cs, x, f, ord), names, cl, count, js, small, row, tr, wj, pj, reals, marks, thin, grow, ord, n, sn, (%Equal.sym(Dn(), d0, d, at) : Fu.Low(Ru.Put(x, b, _), n); low))
