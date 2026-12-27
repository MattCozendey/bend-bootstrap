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
import ../solver_laws.bend as Lw
import ./part_cut.bend as Pc
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_fill.bend as Pf
import ./part_run.bend as Rc
import ./laws.bend as Lp
import ../../../Theory/proofs/part_typed.bend as Pt

# The answer of a check, in the part
# ==================================

# The state of the part
# ---------------------

def Cut(c: St.Ctx, +ks: Pc.Ks()) -> St.Ctx:
  match c:
    case St.Ctx{_, N, ds, w0, d}:
      St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d}

def solid_put(h: Bool, +k: Mg.Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, +k0: Mg.Name, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +r: List<&2, Bk.Def>, h1: {Mg.Name.below(k, 0n) == True{} : Bool}, h2: {Mg.Term.below(v, 0n) == True{} : Bool},
  h3: {Mg.Name.below(k0, 0n) == True{} : Bool}, h4: {Mg.Term.below(v0, 0n) == True{} : Bool}, hr: {Fr.Book.solid(r) == True{} : Bool}) -> {Fr.Book.solid(Con{Pf.put(h, Bk.Def{k, T, v, o}, Bk.Def{k0, T0, v0, o0}), r}) == True{} : Bool}:
  match h:
    case True{}:
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(r)), h1, K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(r), h2, hr))
    case False{}:
      K.and.i(Mg.Name.below(k0, 0n), Bool.and(Mg.Term.below(v0, 0n), Fr.Book.solid(r)), h3, K.and.i(Mg.Term.below(v0, 0n), Fr.Book.solid(r), h4, hr))

def solid_fill(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k0: Mg.Name, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +h3: {Mg.Name.below(k0, 0n) == True{} : Bool}, +h4: {Mg.Term.below(v0, 0n) == True{} : Bool}, +h: {Fr.Book.solid(ds) == True{} : Bool})
  -> {Fr.Book.solid(Pf.fill(ds, ks, Bk.Def{k0, T0, v0, o0})) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +h2 = K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      solid_put(Th.Names.has(ks, k), k, T, v, o, k0, T0, v0, o0, Pf.fill(rest, ks, Bk.Def{k0, T0, v0, o0}), K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h), K.and.l(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2),
        h3, h4, solid_fill(rest, ks, k0, T0, v0, o0, h3, h4, K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)))

def solid_if(h: Bool, +k: Mg.Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: List<&2, Bk.Def>, -b: List<&2, Bk.Def>, h1: {Mg.Name.below(k, 0n) == True{} : Bool}, h2: {Mg.Term.below(v, 0n) == True{} : Bool}, ha: {Fr.Book.solid(a) == True{} : Bool},
  hb: {Fr.Book.solid(b) == True{} : Bool}) -> {Fr.Book.solid(Pf.filled.if(h, Con{Bk.Def{k, T, v, o}, a}, b)) == True{} : Bool}:
  match h:
    case True{}:
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(a)), h1, K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(a), h2, ha))
    case False{}:
      hb

def solid_filled(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +h: {Fr.Book.solid(ds) == True{} : Bool}) -> {Fr.Book.solid(Pf.filled(ds, ks)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +h1 = K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      +h2 = K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      +hv = K.and.l(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)
      +hr = K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)
      solid_if(Th.Names.has(ks, k), k, T, v, o, Pf.fill(rest, ks, Bk.Def{k, T, v, o}), Pf.filled(rest, ks), h1, hv, solid_fill(rest, ks, k, T, v, o, h1, hv, hr), solid_filled(rest, ks, hr))

def has_6(-N: Mg.Names, no: St.NamesOk<N>) -> {Mg.Names.has(N, 6) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.has(_, 6) == True{} : Bool}
      {==}

def base_cut(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Cut(x, ks)>:
  match x b:
    case St.Ctx{c, +N, +ds, +w0, d} Sl.Base{so, t1, t2, qs, ze}:
      +sp = Pc.split(N, no)
      Sl.Base{solid_filled(ds, ks, so), Pc.is_cut(N, no, ks, w0, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1, {==}), Pc.is_cut(N, no, ks, w0, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2, {==}),
        Pc.is_cut(N, no, ks, w0, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs, {==}),
        (%Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), 6), Mg.Names.get(N, 6), Pc.get_cut(N, sp, ks, 6, has_6(N, no))) :
            Mg.Is<Pc.Cuts(N, ks), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Mg.Names.get(Pc.Cuts(N, ks), 4)}}>;
         %Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), 4), Mg.Names.get(N, 4), Pc.get_cut(N, sp, ks, 4, Rn.has_4(N, no))) :
            Mg.Is<Pc.Cuts(N, ks), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{_}}>;
         Pc.is_cut(N, no, ks, w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}, ze, {==}))}

# The begin of the check
# ----------------------

def Left(s: S.St) -> U32:
  match s:
    case S.St{_, x, _}:
      x

# the check begins in a good state of the part, or has no step
type Restart<-c: St.Ctx, -r: S.St> is Data:
  Go{b: I.Begun<c, r>}
  Stop{e: {U32.is_zero(Left(r)) == True{} : Bool}}

def restart_if(
  stamps: Bool, -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {k == True{} : Bool}, +uc: St.Uncut(N), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Restart<St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d0}, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} St.Ok{+no, x0, +d, St.Room{le, +de2}, fr2, _, _, _, hs, ws, _, _, _, St.Based.check{+e, +fr, +em, +rk, +hb, +dn, +fd, +fn, +ln, +de}, St.WorldOk{_, _, _, _, _, _, sa, _}}:
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +sp = Pc.split(N, no)
      +ln2 : {Nat.is_le(List.length(&2, Mg.Name, Pc.Cuts(N, ks)), P.Pow(dn)) == True{} : Bool} = (%Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln)
      +de3 : St.DefsOk(Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, defs, P.Pow(dn)) = Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de)
      Go{I.Begun{w0, m2, {==},
        St.Ok{Pc.names_cut(N, no, ks), Mg.Ext.same{{==}}, d, St.Room{le, de2}, fr2, rk, em, (%Equal.sym(Nat, d, d0, de2) : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(_)) == True{} : Bool}; hl),
          (%hc : Ar.All<S.Head, h => St.HeadOk<_, w0, g2, h>, heads>; I.heads_old(k, w, w0, g, g2, l, heads, hs)),
          I.weaks_old(N, ds, Pc.Cuts(N, ks), Pf.filled(ds, ks), w, w0, m, m2, g, g2, l, weak, ws),
          {==}, I.stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), {==},
          St.Based.check{{==}, fr, em, rk, hb, dn, fd, fn, ln2, de3},
          St.WorldOk{hb, dn, fd, fn, ln2, de3, I.sames_old(N, ds, Pc.Cuts(N, ks), Pf.filled(ds, ks), w, w0, m, m2, g, g2, l, same, sa), St.shut_no(Pc.Cuts(N, ks), open, Pc.shut_cut(N, sp, ks))}}}}
    case True{} St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff(Restart<St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d0}, C.St.begun(True{}, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, k, hc, e)
    case False{} _:
      Stop{{==}}

def restart(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), -w: Mg.Rows, m: St.M, ok: St.Ok<x, w, m>, +hc: {St.Ctx.checks(x) == True{} : Bool}, +uc: St.Uncut(St.Ctx.N(x)), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(left)), P.Pow(St.Ctx.d(x))) == True{} : Bool}) -> Restart<Cut(x, ks), C.St.begin(St.st(m), open, left)>:
  match x m:
    case St.Ctx{k, +N, +ds, w0, d0} St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}}:
      restart_if(U32.is_lt(g, 4294967280), k, N, ds, w0, d0, ks, hw, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, uc, open, left, hl, {==})

# A check that said 1 had steps
# -----------------------------

def left_st(m: St.M) -> {Left(St.st(m)) == St.M.left(m) : U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{_, b}:
      b

def alive_checked(+c: St.Ctx, -s: S.St, b: I.Begun<c, s>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +uc: St.Uncut(St.Ctx.N(c)), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +x: S.Def, a: Tp.AnyDef<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), x>) ->
  I.Checked<c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), {U32.is_zero(Left(s)) == False{} : Bool}>:
  match b a:
    case I.Begun{w, +m, e, ok} Tp.AnyDef{k, o}:
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), _, Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), {U32.is_zero(Left(_)) == False{} : Bool}>
      I.checked_map(c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), Ar.Both<I.Told<c, self>, I.Alive(m)>, {U32.is_zero(Left(St.st(m))) == False{} : Bool},
        h => (%Equal.sym(U32, Left(St.st(m)), St.M.left(m), left_st(m)) : {U32.is_zero(_) == False{} : Bool}; snd(I.Told<c, self>, I.Alive(m), h)),
        I.def_checked(c, w, m, ok, hc, ba, us, fu, self, k, x, o, I.Meant.open{St.uncut_open(St.Ctx.N(c), k, uc), St.shut_no(St.Ctx.N(c), I.Def.open(x), St.uncut_shut(St.Ctx.N(c), uc))}))

# The same check, in the part
# ---------------------------

def told_checked(+c: St.Ctx, -s: S.St, b: I.Begun<c, s>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +x: S.Def, -k: U32, o: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), k, x>, me: I.Meant<St.Ctx.N(c), k, x, self>) ->
  I.Checked<c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), I.Told<c, self>>:
  match b:
    case I.Begun{w, +m, e, ok}:
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), _, Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), I.Told<c, self>>
      I.checked_map(c, C.Def.mark(Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, I.Def.t(x), I.Def.b(x)), Ar.Both<I.Told<c, self>, I.Alive(m)>, I.Told<c, self>, h => I.fst(I.Told<c, self>, I.Alive(m), h),
        I.def_checked(c, w, m, ok, hc, ba, us, fu, self, k, x, o, me))

def cut_def(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>)
  -> St.DefOk<St.Ctx.N(Cut(x, ks)), St.Ctx.ds(Cut(x, ks)), St.Ctx.w0(Cut(x, ks)), k, y>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      Rc.def_cut(N, no, uc, Pc.split(N, no), ds, ks, hw, w0, k, y, o)

def cut_meant(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, +self: U32, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, a: Rc.Asked<St.Ctx.ds(x), ks, self>)
  -> I.Meant<St.Ctx.N(Cut(x, ks)), k, y, self>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      Rc.meant(N, uc, Pc.split(N, no), ds, ks, w0, k, y, self, o, a)

def cut_checks(x: St.Ctx, -ks: Pc.Ks()) -> Su.Checks(Cut(x, ks)):
  match x:
    case St.Ctx{c, N, ds, w0, d}:
      {==}

def told_go(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, a: Rc.Asked<St.Ctx.ds(x), ks, self>,
  -s: S.St, +y: S.Def, d: Tp.AnyDef<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), y>, b: Restart<Cut(x, ks), s>, nz: {U32.is_zero(Left(s)) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}) -> I.Told<Cut(x, ks), self>:
  match d b:
    case _ Stop{z}:
      I.tt_ff(I.Told<Cut(x, ks), self>, U32.is_zero(Left(s)), z, nz)
    case Tp.AnyDef{+k, +o} Go{b}:
      I.marked(Cut(x, ks), C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)), I.Told<Cut(x, ks), self>, m2, m2, {==}, us2, b1, e, al, h1,
        told_checked(Cut(x, ks), s, b, cut_checks(x, ks), base_cut(x, ks, no, ba), us, fu, self, y, k, cut_def(x, ks, hw, no, uc, k, y, o), cut_meant(x, ks, no, uc, k, y, self, o, a)))

def names_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      no

def told_run(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, a: Rc.Asked<St.Ctx.ds(x), ks, self>, -w: Mg.Rows, +m: St.M, +us: Ar.Tree<U32>, +k: U32, +steps: U32, +m2: St.M, -us2: Ar.Tree<U32>, -b: U32,
  +ok: St.Ok<x, w, m>, +hc: Su.Checks(x), +ba: Sl.Base<x>, +uc: St.Uncut(St.Ctx.N(x)), +fu: P.Uses<us>, +hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}, +al: I.Alive(m2), +h1: {I.Is1(b) == True{} : Bool}) -> I.Told<Cut(x, ks), self>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  -s = C.St.begin(St.st(m), I.Def.open(y), steps)
  -r = C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y))
  +er : {r == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark} =
    Equal.trans(C.Mark, r, C.Def.check(C.Found{St.st(m), y}, Ar.arr(U32, us), self, steps), C.Mark{St.st(m2), Ar.arr(U32, us2), b}, I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps),
      (%I.of_eq(m, k) : {C.Def.check(_, Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}; e))
  +d = I.any_def(x, w, m, ok, hc, k)
  told_go(x, ks, hw, names_ok(x, w, m, ok), uc, ba, us, fu, self, a, s, y, d, restart(x, ks, hw, w, m, ok, hc, uc, I.Def.open(y), steps, hl),
    I.marked(x, r, {U32.is_zero(Left(s)) == False{} : Bool}, m2, m2, {==}, us2, b, er, al, h1, alive_checked(x, s, I.begin(x, w, m, ok, hc, I.Def.open(y), steps, hl, St.shut_no(St.Ctx.N(x), I.Def.open(y), St.uncut_shut(St.Ctx.N(x), uc))), hc, ba, uc, us, fu, self, y, d)),
    m2, us2, b, er, al, h1)

# what a 1 of the book says in the part
def told_cut(-c: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(c), ks), +self: U32, a: Rc.Asked<St.Ctx.ds(c), ks, self>, q: I.Run<c, self>) -> I.Told<Cut(c, ks), self>:
  match q:
    case I.Run{+x, +ex, w, +m, +us, +k, +steps, +m2, us2, b, ok, I.Fixed{hc, hn, ba, uc}, fu, hl, e, al, h1}:
      %ex : I.Told<Cut(_, ks), self>
      +xe = Equal.sym(St.Ctx, x, c, ex)
      told_run(x, ks, (%xe : Rc.Closed.in(St.Ctx.ds(_), ks); hw), self, (%xe : Rc.Asked<St.Ctx.ds(_), ks, self>; a), w, m, us, k, steps, m2, us2, b, (%xe : St.Ok<_, w, m>; ok), (%xe : Su.Checks(_); hc), (%xe : Sl.Base<_>; ba),
        (%xe : St.Uncut(St.Ctx.N(_)); uc), fu, (%xe : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(_)), U32.to_nat(steps)), P.Pow(St.Ctx.d(_))) == True{} : Bool}; hl), e, al, h1)
