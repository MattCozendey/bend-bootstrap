import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr
import ./store_two.bend as Tw
import ./read_named.bend as Rn
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/host.bend as Ho
import ./read_def.bend as Rd

import ./read_rules.bend as Ru

# The book is read
# ================
#
# The state that read a book is one that checks its defs.

# Its steps
# ---------

def frozen_is(
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  -known: Kn.Known, -t5: Ar.Tree<S.Def>, e5: {Kn.Rules.of(Ar.arr(S.Def, defs), known) == Ar.arr(S.Def, t5) : Array<S.Def>}, nw: {new == 0 : U32}
) -> {C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known)) == St.st(St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}) : S.St}:
  %Equal.sym(U32, new, 0, nw) : {C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, _, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known)) == St.st(St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}) : S.St}
  %Equal.sym(Array<S.Def>, Kn.Rules.of(Ar.arr(S.Def, defs), known), Ar.arr(S.Def, t5), e5) :
    {S.St{Ar.arr(S.Row, rows), 0, S.Stay{Ar.arr(S.Head, book), S.Mask.small(), Ar.arr(S.Weak, weak), n, 2, 2147483648, S.World{Ar.arr(S.Head, heads), bm, _, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, n, wtop, wera, open}}} == St.st(St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}) : S.St}
  {==}

# Its meaning
# -----------

def ok_frozen(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  ok: St.Ok<Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, +dn: Nat, +t5: Ar.Tree<S.Def>, +fd5: P.Full(S.Def, dn, t5), +fn: {Nat.is_le(dn, 24n) == True{} : Bool}, +ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, +de5: St.DefsOk(N, ds, w, t5, P.Pow(dn)),
  hr: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w), 0n), P.Pow(d)) == True{} : Bool}
) -> St.Ok<Rr.Cy(N, ds, w, d), w, St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}>:
  match ok:
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, fr1, em, rk1, hb1, dn1, fd1, fn1, ln1, de1}, wk}:
      K.ff(St.Ok<Rr.Cy(N, ds, w, d), w, St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}>, e)
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, +fr, +rk, +en, ro, hs, ws, nw, gb, mk, St.Based.read{e, fr1, +eg, +zw, +zs, zb, uc}, St.WorldOk{hb, dn1, fd1, fn1, ln1, de1, sa, so}}:
      +rk2 = Fz.held_check(False{}, w, rows, rk)
      +hs2 : Ar.All<S.Head, h => St.HeadOk<True{}, w, 1, h>, heads> = Fz.heads_check(False{}, w, 1, heads, (%eg : Ar.All<S.Head, h => St.HeadOk<False{}, w, _, h>, heads>; hs))
      St.Ok{no, Mg.Ext.same{{==}}, d1, St.Room{le, ed}, fr, rk2, en,
        (%Equal.sym(Nat, d1, d, ed) : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w), 0n), P.Pow(_)) == True{} : Bool}; hr),
        Fz.heads_zero(True{}, w, 2, {==}, book, zb), Fz.weaks_zero(N, ds, w, 2, {==}, St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}, weak, zw), {==}, {==}, {==},
        St.Based.check{{==}, (%ed : P.Full(S.Row, _, rows); fr), en, rk2, hs2, dn, fd5, fn, ln, de5},
        St.WorldOk{hs2, dn, fd5, fn, ln, de5, Fz.sames_zero(N, ds, w, 2, {==}, St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}, same, zs), St.shut_no(N, open, St.uncut_shut(N, uc))}}

def new_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, -m: St.M, ok: St.Ok<Rr.Cx(N, ds, d), w, m>) -> {St.M.new(m) == 0 : U32}:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ba, wk}:
      nw

def fixed_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, so: Fr.Solid(ds), uc: St.Uncut(N), fi: Rr.Firsts<N, w>, hn: {Nat.is_le(1n+List.length(&2, Mg.Ent, w), P.Pow(d)) == True{} : Bool}) -> I.Fixed<Rr.Cy(N, ds, w, d)>:
  match fi:
    case Rr.Firsts{t1, t2, qs, ze}:
      I.Fixed{{==}, hn, Sl.Base{so, t1, t2, qs, ze}, uc}

def freeze_with(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  +ok: St.Ok<Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, -known: Kn.Known, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds), +hn: {Nat.is_le(1n+List.length(&2, Mg.Ent, w), P.Pow(d)) == True{} : Bool},
  hr: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w), 0n), P.Pow(d)) == True{} : Bool},
  +dn: Nat, fn: {Nat.is_le(dn, 24n) == True{} : Bool}, ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, tb: Ru.Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, defs), known)>
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known))>:
  match tb:
    case Ru.Tabled{+t5, e5, fd5, de5}:
      Rr.Frozen{St.M{rows, book, S.Mask.small(), weak, n, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, n, wtop, wera, open}}, frozen_is(rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, known, t5, e5, new_zero(N, ds, w, d, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)), fixed_of(N, ds, w, d, so, St.read_uncut(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok, {==}), fi, hn),
        ok_frozen(N, ds, w, d, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, dn, t5, fd5, fn, ln, de5, hr)}

def freeze_go(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m), known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds),
  +no: St.NamesOk<N>, tb: Fz.Table<N, ds, w, St.World.defs(St.M.w(m))>
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  match m kn tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Rr.KnownOk{+add, +double, +cmp, +sub, +mul, +nat, +inc, +word, +zero, +wzero, +wnat, +go, +dm, +ek, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13} Fz.Table{+dn, +fd, +fn, +ln, +de}:
      +hr = Fz.room_of(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)
      +a : Nat = 1n+List.length(&2, Mg.Ent, w)
      +hn = K.le.trans(a, Nat.add(a, U32.to_nat(left)), P.Pow(d), K.le.add(a, U32.to_nat(left)), hr)
      +h26 = K.le.trans(26n, List.length(&2, Mg.Name, N), P.Pow(dn), Ru.known_room(N, no), ln)
      freeze_with(N, ds, w, d, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, known, fi, so, hn, (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {Nat.is_le(_, P.Pow(d)) == True{} : Bool}; hn), dn, fn, ln,
        (%Equal.sym(Kn.Known, known, Kn.Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm}, ek) : Ru.Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, defs), _)>;
         Ru.rules(N, no, ds, w, dn, Ru.Facts{False{}, rows, St.ok_rows(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), T.pow_fits(dn, fn), h26, St.read_uncut(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok, {==})}, defs, fd, de, pl, add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13)))

def freeze_at(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m), +known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds), l: Fz.Listed<w>
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  match l:
    case Fz.Listed{+v, +e}:
      %e : Rr.Frozen<N, ds, _, d, C.St.freeze(C.St.known(St.st(m), known))>
      +e2 = Equal.sym(Mg.Rows, v, w, e)
      +o2 : St.Ok<Rr.Cx(N, ds, d), v, m> = (%e2 : St.Ok<Rr.Cx(N, ds, d), _, m>; ok)
      freeze_go(N, ds, v, d, m, o2, pl, known, (%e2 : Rr.KnownOk<N, _, known>; kn), (%e2 : Rr.Firsts<N, _>; fi), so, Fz.names_ok(Rr.Cx(N, ds, d), v, m, o2), Fz.table(Rr.Cx(N, ds, d), v, m, o2))

def freeze(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m), +known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds)
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  freeze_at(N, ds, w, d, m, ok, pl, known, kn, fi, so, Fz.listed(Rr.Cx(N, ds, d), w, m, ok))
