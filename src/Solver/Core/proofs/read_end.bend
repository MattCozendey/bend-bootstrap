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
import ./rows_base.bend as Rs
import ./rows_facts.bend as Rf
import ../../../Compiler/shared/wasm/host.bend as Hs2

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
) -> {C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known)) == St.st(St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}) : S.St}:
  %Equal.sym(U32, new, 0, nw) : {C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, _, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known)) == St.st(St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}) : S.St}
  %Equal.sym(Array<S.Def>, Kn.Rules.of(Ar.arr(S.Def, defs), known), Ar.arr(S.Def, t5), e5) :
    {S.St{Ar.arr(S.Row, rows), 0, S.Stay{Ar.arr(S.Head, book), S.Mask.small(), Ar.arr(S.Weak, weak), U32.add(n, C.Arena.size(left)), 2, 2147483648, S.World{Ar.arr(S.Head, heads), bm, _, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}} == St.st(St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}) : S.St}
  {==}

# The arena
# ---------

def min_first.if(b: Bool, +x: Word(32n), +y: Word(32n), e: {U32.is_lt(U32{x}, U32{y}) == b : Bool}) -> {Nat.is_le(U32.to_nat(Bool.pick(U32, b, U32{x}, U32{y})), U32.to_nat(U32{x})) == True{} : Bool}:
  match b:
    case True{}:
      K.le.refl(U32.to_nat(U32{x}))
    case False{}:
      K.lt.not(U32.to_nat(U32{x}), U32.to_nat(U32{y}), (%Q.cmp.to(32n, x, y) : {Cmp.is_lt(_) == False{} : Bool}; e))

def min_first(a: U32, b: U32) -> {Nat.is_le(U32.to_nat(U32.min(a, b)), U32.to_nat(a)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      min_first.if(U32.is_lt(U32{x}, U32{y}), x, y, {==})

# the arena has at most the rows that are left
def arena_le(+left: U32) -> {Nat.is_le(U32.to_nat(C.Arena.size(left)), U32.to_nat(left)) == True{} : Bool}:
  +l = U32.to_nat(left)
  +fl = Gr.nat_ok(left)
  +sh : {U32.shrn(left, 1n) == U.U(Q.half(l)) : U32} = (%Gr.back(left) : {U32.shr(_) == U.U(Q.half(l)) : U32}; Hs2.shr.half(l, fl))
  +hh : {Nat.is_le(U32.to_nat(U32.shrn(left, 1n)), l) == True{} : Bool} = (%Equal.sym(U32, U32.shrn(left, 1n), U.U(Q.half(l)), sh) : {Nat.is_le(U32.to_nat(_), l) == True{} : Bool};
    %Equal.sym(Nat, U32.to_nat(U.U(Q.half(l))), Q.half(l), T.nat_u(Q.half(l), N.fits.le(32n, Q.half(l), l, Q.half.le(l), fl))) : {Nat.is_le(_, l) == True{} : Bool}; Q.half.le(l))
  K.le.trans(U32.to_nat(C.Arena.size(left)), U32.to_nat(U32.shrn(left, 1n)), l, min_first(U32.shrn(left, 1n), 2097152), hh)

def not_one.if(z: Bool, +g2: U32, ez: {U32.is_eq(1, g2) == z : Bool}, lt: {St.Lt(g2, 1) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Equal.sym(U32, 1, g2, Q.eq.of(1, g2, ez)) : {St.Lt(_, 1) == True{} : Bool}; lt))

def not_one(+g2: U32, lt: {St.Lt(g2, 1) == True{} : Bool}) -> {U32.is_eq(1, g2) == False{} : Bool}:
  not_one.if(U32.is_eq(1, g2), g2, {==}, lt)

# the heads of the book that is read are of the book
def head_read(-w: Mg.Rows, +x: S.Head, h: St.HeadOk<False{}, w, 1, x>) -> {Mg.Ref.is_new(S.Head.ref(x, 1)) == False{} : Bool}:
  match h:
    case St.HeadOk.old{+g2, +r, e, lt}:
      %Equal.sym(S.Head, x, S.Head{g2, r}, e) : {Mg.Ref.is_new(S.Head.ref(_, 1)) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq(1, g2), False{}, not_one(g2, lt)) : {Mg.Ref.is_new(Bool.pick(U32, _, r, 0)) == False{} : Bool}
      {==}
    case St.HeadOk.now{+r, e, p}:
      %Equal.sym(S.Head, x, S.Head{1, r}, e) : {Mg.Ref.is_new(S.Head.ref(_, 1)) == False{} : Bool}
      Mk.num_old(w, r, p)

def heads_read(-w: Mg.Rows, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<False{}, w, 1, h>, a>) -> Ar.All<S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, head_read(w, x, px), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, heads_read(w, xs, l), heads_read(w, ys, r), e}

# Its meaning
# -----------

def ok_frozen(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  ok: St.Ok<Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, +dn: Nat, +t5: Ar.Tree<S.Def>, +fd5: P.Full(S.Def, dn, t5), +fn: {Nat.is_le(dn, 24n) == True{} : Bool}, +ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, +de5: St.DefsOk(N, ds, w, t5, P.Pow(dn))
) -> St.Ok<Rr.Cy(N, ds, w, d), w, St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}>:
  match ok:
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, _, _, _, _, _, _, _, _, _, _}, wk}:
      K.ff(St.Ok<Rr.Cy(N, ds, w, d), w, St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}>, e)
    case St.Ok{no, x0, +d1, St.Room{+le, +ed}, +fr, St.Rows.Held{+u, +eu, rk}, +en, +ro, +hs, St.Weaks{+wx, +wy, +we, wsx, wsy, _, _}, nw, gb, mk, St.Based.read{e, fr1, +eg, +zw, +zs, zb, uc, mz, +nc, ze}, St.WorldOk{hb, dn1, fd1, fn1, ln1, de1, St.Sames{+sx, +sy, +se, ssx, ssy, _, _, _}, so}}:
      +MK = U32.add(n, C.Arena.size(left))
      +M2 = U32.to_nat(MK)
      +q : Nat = 1n+St.Nb(u)
      +l = U32.to_nat(left)
      +sz = U32.to_nat(C.Arena.size(left))
      +ncu : {St.Nc(u) == 0n : Nat} = (%Equal.sym(Mg.Rows, u, w, eu) : {St.Nc(_) == 0n : Nat}; nc)
      +enu : {n == U.U(q) : U32} = (%Equal.sym(Mg.Rows, u, w, eu) : {n == U.U(1n+St.Nb(_)) : U32}; en)
      +rou : {Nat.is_le(Nat.add(q, l), P.Pow(d1)) == True{} : Bool} = (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(1n+St.Nb(_), l), P.Pow(d1)) == True{} : Bool}; ro)
      +hqs : {Nat.is_le(Nat.add(q, sz), P.Pow(d1)) == True{} : Bool} = K.le.trans(Nat.add(q, sz), Nat.add(q, l), P.Pow(d1), K.le.mono(q, sz, l, arena_le(left)), rou)
      +fqs = N.fits.le(32n, Nat.add(q, sz), P.Pow(d1), hqs, T.pow_fits(d1, le))
      +emk : {MK == U.U(Nat.add(q, sz)) : U32} = (%Equal.sym(U32, n, U.U(q), enu) : {U32.add(_, C.Arena.size(left)) == U.U(Nat.add(q, sz)) : U32};
        %Gr.back(C.Arena.size(left)) : {U32.add(U.U(q), _) == U.U(Nat.add(q, sz)) : U32}; U.add(q, sz))
      +em2 : {M2 == Nat.add(q, sz) : Nat} = (%Equal.sym(U32, MK, U.U(Nat.add(q, sz)), emk) : {U32.to_nat(_) == Nat.add(q, sz) : Nat}; T.nat_u(Nat.add(q, sz), fqs))
      +m2 : St.M = St.M{rows, book, S.Mask.small(), weak, MK, 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, MK, n, 1, True{}}}
      +hs2 : Ar.All<S.Head, h => St.HeadOk<True{}, w, 1, h>, heads> = Fz.heads_check(False{}, w, 1, heads, (%eg : Ar.All<S.Head, h => St.HeadOk<False{}, w, _, h>, heads>; hs))
      +ob : Ar.All<S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, heads> = heads_read(w, heads, (%eg : Ar.All<S.Head, h => St.HeadOk<False{}, w, _, h>, heads>; hs))
      %eu : St.Ok<Rr.Cy(N, ds, _, d), _, m2>
      St.Ok{no, Mg.Ext.same{{==}}, d1, St.Room{le, ed}, fr,
        St.Rows.Held{u, {==}, Fz.rows_check(False{}, u, u, rows, M2, Rs.rows_mark(False{}, U32.to_nat(mark), M2, u, u, rows, ncu, rk))},
        (%Equal.sym(Nat, St.Nc(u), 0n, ncu) : {MK == U.U(Nat.add(_, M2)) : U32}; Equal.sym(U32, U.U(M2), MK, Gr.back(MK))),
        (%Equal.sym(Nat, St.Nc(u), 0n, ncu) : {Nat.is_le(Nat.add(Nat.add(_, M2), 0n), P.Pow(d1)) == True{} : Bool};
         %Equal.sym(Nat, Nat.add(M2, 0n), M2, K.add.zero(M2)) : {Nat.is_le(_, P.Pow(d1)) == True{} : Bool};
         %Equal.sym(Nat, M2, Nat.add(q, sz), em2) : {Nat.is_le(_, P.Pow(d1)) == True{} : Bool}; hqs),
        Fz.heads_zero(True{}, u, 2, {==}, book, zb),
        St.Weaks{wx, wy, we, wsx, wsy, Fz.weaks_zero(N, ds, u, 2, {==}, m2, wx, Rf.all_l(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, wx, wy, (%we : Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, _>; zw))),
          Fz.factws_zero(N, ds, u, wy, Rf.all_r(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, wx, wy, (%we : Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, _>; zw)))},
        {==}, {==}, {==},
        St.Based.check{{==}, (%ed : P.Full(S.Row, _, rows); fr), enu, (%Equal.sym(Nat, M2, Nat.add(q, sz), em2) : {Nat.is_le(q, _) == True{} : Bool}; K.le.add(q, sz)), Rf.base_nil(u, ncu), ob, dn, fd5, fn, ln, (%Equal.sym(Mg.Rows, u, w, eu) : St.DefsOk(N, ds, _, t5, P.Pow(dn)); de5)},
        St.WorldOk{(%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Head, h => St.HeadOk<True{}, _, 1, h>, heads>; hs2), dn, fd5, fn, ln, (%Equal.sym(Mg.Rows, u, w, eu) : St.DefsOk(N, ds, _, t5, P.Pow(dn)); de5),
          St.Sames{sx, sy, se, ssx, ssy, Fz.sames_zero(N, ds, u, 2, {==}, m2, sx, Rf.all_l(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, sx, sy, (%se : Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, _>; zs))),
            Fz.factss_zero(N, ds, u, sy, Rf.all_r(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, sx, sy, (%se : Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, _>; zs))), St.Facts.off{{==}}},
          St.shut_no(N, True{}, St.uncut_shut(N, uc))}}

def new_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, -m: St.M, ok: St.Ok<Rr.Cx(N, ds, d), w, m>) -> {St.M.new(m) == 0 : U32}:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ba, wk}:
      nw

def fixed_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat, so: Fr.Solid(ds), uc: St.Uncut(N), fi: Rr.Firsts<N, w>, hn: {Nat.is_le(1n+St.Nb(w), P.Pow(d)) == True{} : Bool}) -> I.Fixed<Rr.Cy(N, ds, w, d)>:
  match fi:
    case Rr.Firsts{t1, t2, qs, ze}:
      I.Fixed{{==}, hn, Sl.Base{so, t1, t2, qs, ze}, uc}

def freeze_with(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  +ok: St.Ok<Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, -known: Kn.Known, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds), +hn: {Nat.is_le(1n+St.Nb(w), P.Pow(d)) == True{} : Bool},
  +dn: Nat, fn: {Nat.is_le(dn, 24n) == True{} : Bool}, ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, tb: Ru.Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, defs), known)>
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), known))>:
  match tb:
    case Ru.Tabled{+t5, e5, fd5, de5}:
      Rr.Frozen{St.M{rows, book, S.Mask.small(), weak, U32.add(n, C.Arena.size(left)), 2, 2147483648, 0, St.World{heads, bm, t5, same, seen, log, logged, turn, U32.add(n, C.Arena.size(left)), n, 1, True{}}}, frozen_is(rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, known, t5, e5, new_zero(N, ds, w, d, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)), fixed_of(N, ds, w, d, so, St.read_uncut(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok, {==}), fi, hn),
        ok_frozen(N, ds, w, d, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, dn, t5, fd5, fn, ln, de5), {==}}

def freeze_go(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m), known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds),
  +no: St.NamesOk<N>, tb: Fz.Table<N, ds, w, St.World.defs(St.M.w(m))>
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  match m kn tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Rr.KnownOk{+add, +double, +cmp, +sub, +mul, +nat, +inc, +word, +zero, +wzero, +wnat, +go, +dm, +ek, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13} Fz.Table{+dn, +fd, +fn, +ln, +de}:
      +hr = Fz.room_of(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)
      +a : Nat = 1n+St.Nb(w)
      +hn = K.le.trans(a, Nat.add(a, U32.to_nat(left)), P.Pow(d), K.le.add(a, U32.to_nat(left)), hr)
      +h26 = K.le.trans(26n, List.length(&2, Mg.Name, N), P.Pow(dn), Ru.known_room(N, no), ln)
      freeze_with(N, ds, w, d, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, known, fi, so, hn, dn, fn, ln,
        (%Equal.sym(Kn.Known, known, Kn.Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm}, ek) : Ru.Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, defs), _)>;
         Ru.rules(N, no, ds, w, dn, Ru.Facts{False{}, rows, St.Mark(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), St.ok_rows(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), T.pow_fits(dn, fn), h26, St.read_uncut(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok, {==})}, defs, fd, de, pl, add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13)))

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
