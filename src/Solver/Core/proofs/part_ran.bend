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
import ./store_grow.bend as Gr
import ./store_rows.bend as Rw
import ./impl.bend as I
import ../laws.bend as La
import ./top_data.bend as Da
import ../../spec.bend as D
import ./sealed.bend as Se
import ./sealed_twice.bend as Sw
import ./part_cut.bend as Pc
import ./part_run.bend as Rc
import ./seal_names.bend as Sn
import ./seal_told.bend as Tl
import ./part_told.bend as Pd
import ./seal_back.bend as Sbk
import ./session.bend as Ss
import ./top_core.bend as Co
import ./both.bend as Bo
import ../../../Theory/proofs/part_fill.bend as Pf

# A check that said 1, again in a part of the book
# ===============================================
#
# The same store, in the part ks (part_told.bend, Cut) for an opaque def, and in the part with heads (both.bend)
# for the others: what holds of the facts of all defs there is in part_lost.bend.

# the book in which the check of the def is again
def Z(c: St.Ctx, +ks: Pc.Ks(), o: Bool) -> St.Ctx:
  match o:
    case True{}:
      Pd.Cut(c, ks)
    case False{}:
      Bo.Both(c, ks)

# what the 1 says in the part; and, for a def that is not opaque, in the part with heads
type PSealed<-c: St.Ctx, -ks: Pc.Ks(), -self: U32> is Data:
  PSealed.plain{t: I.Told<Bo.Both(c, ks), self>}
  PSealed.opaque{j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, ps: St.Placed(St.Ctx.ds(c), self, j), at: {List.get(&2, Bk.Def, St.Ctx.ds(c), j) == Some{Bk.Def{n, T, v, True{}}} : Maybe<&2, Bk.Def>}}

def PSaid(-c: St.Ctx, -ks: Pc.Ks(), -self: U32) -> Data:
  Ar.Both<I.Told<Pd.Cut(c, ks), self>, PSealed<c, ks, self>>

def cu_of(-N2: Mg.Names, -k2: U32, -y: S.Def, -self: U32, me: I.Meant<N2, k2, y, self>, ey: {Co.Fresh(y, self) == True{} : Bool}) -> {Mg.Names.cut(N2, k2) == False{} : Bool}:
  match me:
    case I.Meant.open{cu, _}:
      cu
    case I.Meant.other{e}:
      I.tt_ff({Mg.Names.cut(N2, k2) == False{} : Bool}, Co.Fresh(y, self), ey, e)

def Def.f(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, _, f}:
      f

# the def of the place self, as the part has it
def plain_of_cut(-N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -k2: U32, +i: U32, -t: U32, -b0: U32, +f: U32, +self: U32, dc: St.DefOk<N2, ds2, w0, k2, S.Def{i, t, b0, f}>,
  +ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == True{} : Bool}, +eo: {U32.is_eq(U32.and(f, 1), 1) == False{} : Bool}, cu: {Mg.Names.cut(N2, k2) == False{} : Bool}, sh: {St.Shut(N2) == False{} : Bool}) -> Tl.Plain<ds2, self>:
  match dc:
    case St.DefOk.none{e}:
      +ei : {i == 0 : U32} = Equal.cong(S.Def, U32, x => I.Def.i(x), S.Def{i, t, b0, f}, S.Def{0, 0, 0, 0}, e)
      I.tt_ff(Tl.Plain<ds2, self>, Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))), (%ei : {Bool.and(U32.is_eq(_, self), Bool.not(U32.is_zero(self))) == True{} : Bool}; ey), I.no_place(self, U32.is_zero(self), {==}))
    case St.DefOk.out{kc, _, _}:
      I.tt_ff(Tl.Plain<ds2, self>, Mg.Names.cut(N2, k2), kc, cu)
    case St.DefOk.shut{sh2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      I.tt_ff(Tl.Plain<ds2, self>, St.Shut(N2), sh2, sh)
    case St.DefOk.some{+i2, t2, b2, +f2, +e, +j, +T, +v, +op, hk, nz, +pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, +of, ru}:
      +ei : {i == i2 : U32} = Equal.cong(S.Def, U32, x => I.Def.i(x), S.Def{i, t, b0, f}, S.Def{i2, t2, b2, f2}, e)
      +ef : {f == f2 : U32} = Equal.cong(S.Def, U32, x => Def.f(x), S.Def{i, t, b0, f}, S.Def{i2, t2, b2, f2}, e)
      +ey2 : {Bool.and(U32.is_eq(i2, self), Bool.not(U32.is_zero(self))) == True{} : Bool} = (%ei : {Bool.and(U32.is_eq(_, self), Bool.not(U32.is_zero(self))) == True{} : Bool}; ey)
      Tl.Plain{j, Mg.Names.get(N2, k2), T, v, I.place_here(St.Ctx{True{}, N2, ds2, w0, 0n}, i2, self, j, ey2, pl),
        Co.plain_at(ds2, j, Mg.Names.get(N2, k2), T, v, op, f2, False{}, gi, of, (%ef : {U32.is_eq(U32.and(_, 1), 1) == False{} : Bool}; eo))}

# the def of the place self, checked in the part
def part_fresh(o: Bool, +k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s>,
  +no: St.NamesOk<N>, +uc: St.Uncut(N), +ba: Sl.Base<St.Ctx{k, N, ds, w0, d}>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32,
  +i: U32, +t: U32, +b0: U32, +f: U32, +j: Nat, -T: Bk.Term, -v: Bk.Term, -op0: Bool, +hk: {Mg.Names.has(N, k2) == True{} : Bool},
  +pl: St.Placed(ds, i, j), +gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k2), T, v, op0}} : Maybe<&2, Bk.Def>},
  +of: {U32.is_eq(U32.and(f, 1), 1) == op0 : Bool}, +eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, +ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == True{} : Bool},
  +dok: St.DefOk<N, ds, w0, k2, S.Def{i, t, b0, f}>, +a: Rc.Asked<ds, ks, self>
) -> I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, C.Def.mark(True{}, s, Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>:
  match o b:
    case True{} I.Begun{w, +m, e, ok, ed, eo2}:
      +sp = Pc.split(N, no)
      +y = {S.Def{i, t, b0, f} : S.Def}
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), D, True{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %ed : I.Checked<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), _, True{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %eo2 : I.Checked<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %ey : I.Checked<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      I.checked_map(Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0),
        Ar.Both<I.Told<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), self>, I.Alive(m)>, PSaid(St.Ctx{k, N, ds, w0, d}, ks, self),
        h => Ar.Both{I.fst(I.Told<Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), self>, I.Alive(m), h), PSealed.opaque{j, Mg.Names.get(N, k2), T, v, I.place_here(St.Ctx{k, N, ds, w0, d}, i, self, j, ey, pl), Co.plain_at(ds, j, Mg.Names.get(N, k2), T, v, op0, f, True{}, gi, of, eo)}},
        I.def_checked(Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), w, m, ok, Pd.cut_checks(St.Ctx{k, N, ds, w0, d}, ks), Pd.base_cut(St.Ctx{k, N, ds, w0, d}, ks, no, ba), us, fu, self, k2, y, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k2, y, dok), Rc.meant(N, uc, sp, ds, ks, w0, k2, y, self, dok, a)))
    case False{} I.Begun{w, +m, e, ok, ed, eo2}:
      +sp = Pc.split(N, no)
      +y = {S.Def{i, t, b0, f} : S.Def}
      +me = Rc.meant(N, uc, sp, ds, ks, w0, k2, y, self, dok, a)
      +cu = cu_of(Pc.Cuts(N, ks), k2, y, self, me, ey)
      +pf = plain_of_cut(Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, k2, i, t, b0, f, self, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k2, y, dok), ey, eo, cu, Pc.shut_cut(N, sp, ks))
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), D, False{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %ed : I.Checked<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), _, False{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %eo2 : I.Checked<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %ey : I.Checked<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      I.checked_map(Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0),
        Ar.Both<I.Told<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), self>, I.Alive(m)>, PSaid(St.Ctx{k, N, ds, w0, d}, ks, self),
        +h => Ar.Both{Sbk.told_unshut(Pd.Cut(St.Ctx{k, N, ds, w0, d}, ks), self, pf, I.fst(I.Told<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), self>, I.Alive(m), h)), PSealed.plain{I.fst(I.Told<Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), self>, I.Alive(m), h)}},
        I.def_checked(Bo.Both(St.Ctx{k, N, ds, w0, d}, ks), w, m, ok, Bo.both_checks(St.Ctx{k, N, ds, w0, d}, ks), Bo.both_base(St.Ctx{k, N, ds, w0, d}, ks, no, ba), us, fu, self, k2, y, Bo.both_def(St.Ctx{k, N, ds, w0, d}, ks, hw, no, uc, k2, y, dok),
          Bo.both_meant(St.Ctx{k, N, ds, w0, d}, ks, no, k2, y, self, hk, eo, me)))

def part_some(fr: Bool, +k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s>,
  +no: St.NamesOk<N>, +uc: St.Uncut(N), +ba: Sl.Base<St.Ctx{k, N, ds, w0, d}>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32,
  +i: U32, +t: U32, +b0: U32, +f: U32, +j: Nat, -T: Bk.Term, -v: Bk.Term, -op0: Bool, +hk: {Mg.Names.has(N, k2) == True{} : Bool},
  +pl: St.Placed(ds, i, j), +gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k2), T, v, op0}} : Maybe<&2, Bk.Def>},
  +of: {U32.is_eq(U32.and(f, 1), 1) == op0 : Bool}, +eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, +ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == fr : Bool},
  +dok: St.DefOk<N, ds, w0, k2, S.Def{i, t, b0, f}>, +a: Rc.Asked<ds, ks, self>
) -> I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, C.Def.mark(fr, s, Ar.arr(U32, us), self, t, b0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>:
  match fr:
    case False{}:
      Co.begun_78(Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s, b, us, fu, self, t, b0, PSaid(St.Ctx{k, N, ds, w0, d}, ks, self))
    case True{}:
      part_fresh(o, k, N, ds, w0, d, ks, hw, D, s, b, no, uc, ba, us, fu, self, k2, i, t, b0, f, j, T, v, op0, hk, pl, gi, of, eo, ey, dok, a)

def part_ok(+k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s>,
  +no: St.NamesOk<N>, +uc: St.Uncut(N), +ba: Sl.Base<St.Ctx{k, N, ds, w0, d}>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool},
  dok: St.DefOk<N, ds, w0, k2, y>, +a: Rc.Asked<ds, ks, self>
) -> I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>:
  match dok:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, y, S.Def{0, 0, 0, 0}, e) : I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(_, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      %Equal.sym(Bool, Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))), False{}, I.no_place(self, U32.is_zero(self), {==})) : I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, C.Def.mark(_, s, Ar.arr(U32, us), self, 0, 0), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      Co.begun_78(Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s, b, us, fu, self, 0, 0, PSaid(St.Ctx{k, N, ds, w0, d}, ks, self))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>, Mg.Names.cut(N, k2), kc, St.uncut_open(N, k2, uc))
    case St.DefOk.shut{sh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      I.tt_ff(I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, +t, +b0, +f, +e, +j, +T, +v, +op0, +hk, nz, +pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, +of, ru}:
      %Equal.sym(S.Def, y, S.Def{i, t, b0, f}, e) : I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(_, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>
      part_some(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), k, N, ds, w0, d, ks, hw, o, D, s, b, no, uc, ba, us, fu, self, k2, i, t, b0, f, j, T, v, op0, hk, pl, gi, of,
        (%e : {I.Def.open(_) == o : Bool}; eo), {==},
        St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}, a)

def part_any_at(+k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s>,
  +no: St.NamesOk<N>, +uc: St.Uncut(N), +ba: Sl.Base<St.Ctx{k, N, ds, w0, d}>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool},
  a1: Tp.AnyDef<N, ds, w0, y>, +a: Rc.Asked<ds, ks, self>
) -> I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>:
  match a1:
    case Tp.AnyDef{+k2, dok}:
      part_ok(k, N, ds, w0, d, ks, hw, o, D, s, b, no, uc, ba, us, fu, self, k2, y, eo, dok, a)

# The check again, in the part
# ----------------------------

def part_began_if(stamps: Bool, +k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, o0: Bool, +o: Bool, -w: Mg.Rows,
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<Co.After(St.Ctx{k, N, ds, w0, d}, o0), w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +no: St.NamesOk<N>, +dn: Nat, +fd: P.Full(S.Def, dn, defs), +fn: {Nat.is_le(dn, 24n) == True{} : Bool}, +ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, +de: St.DefsOk(N, ds, w0, defs, P.Pow(dn)),
  +hc: {k == True{} : Bool}, +uc: St.Uncut(N), +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +steps: U32,
  hl: {Nat.is_le(Nat.add(U32.to_nat(mark), U32.to_nat(steps)), P.Pow(d)) == True{} : Bool}, es: {U32.is_lt(g, 4294967280) == stamps : Bool}, hs: {U32.is_lt(g, 4294967280) == True{} : Bool}
) -> I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), defs, o, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, o}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, steps)>:
  match stamps o0 o:
    case True{} True{} True{}:
      +sp = Pc.split(N, no)
      Ss.across_check(k, N, ds, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.DefsAt{dn, fd, fn, (%Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln), Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de)}, True{}, steps, hl, St.shut_no(Pc.Cuts(N, ks), True{}, Pc.shut_cut(N, sp, ks)), I.FactsAt.off{{==}}, es)
    case True{} True{} False{}:
      +sp = Pc.split(N, no)
      Ss.across_check(k, N, ds, Sn.Shuts(Pc.Cuts(N, ks)), Se.Sealed(Pf.filled(ds, ks)), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, Ss.Far.then{Pc.Cuts(N, ks), Pf.filled(ds, ks), Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.Far.link{Ss.Link.shut{Pc.names_cut(N, no, ks), {==}, {==}}, Pf.filled(ds, ks), Se.Sealed(Pf.filled(ds, ks)), {==}, {==}}}, Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(Pc.Cuts(N, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks))) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; %Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln), Tl.defs_sealed(P.Pow(dn), Pc.Cuts(N, ks), Pc.names_cut(N, no, ks), Pc.shut_cut(N, sp, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks)), Pf.filled(ds, ks), w0, defs, Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de))}, False{}, steps, hl, K.and.f(St.Shut(Sn.Shuts(Pc.Cuts(N, ks)))), I.FactsAt.on{Sw.sealed_twice(Pf.filled(ds, ks))}, es)
    case True{} False{} True{}:
      +sp = Pc.split(N, no)
      Ss.across_check(True{}, Sn.Shuts(N), Se.Sealed(ds), Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, {==}, Ss.Far.then{N, ds, Ss.Far.link{Ss.Link.back{no, {==}, {==}}, Se.Sealed(ds), ds, {==}, {==}}, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}}, Ss.DefsAt{dn, fd, fn, (%Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln), Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de)}, True{}, steps, hl, St.shut_no(Pc.Cuts(N, ks), True{}, Pc.shut_cut(N, sp, ks)), I.FactsAt.off{{==}}, es)
    case True{} False{} False{}:
      +sp = Pc.split(N, no)
      Ss.across_check(True{}, Sn.Shuts(N), Se.Sealed(ds), Sn.Shuts(Pc.Cuts(N, ks)), Se.Sealed(Pf.filled(ds, ks)), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, {==}, Ss.Far.then{N, ds, Ss.Far.link{Ss.Link.back{no, {==}, {==}}, Se.Sealed(ds), ds, {==}, {==}}, Ss.Far.then{Pc.Cuts(N, ks), Pf.filled(ds, ks), Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.Far.link{Ss.Link.shut{Pc.names_cut(N, no, ks), {==}, {==}}, Pf.filled(ds, ks), Se.Sealed(Pf.filled(ds, ks)), {==}, {==}}}}, Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(Pc.Cuts(N, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks))) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; %Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln), Tl.defs_sealed(P.Pow(dn), Pc.Cuts(N, ks), Pc.names_cut(N, no, ks), Pc.shut_cut(N, sp, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks)), Pf.filled(ds, ks), w0, defs, Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de))}, False{}, steps, hl, K.and.f(St.Shut(Sn.Shuts(Pc.Cuts(N, ks)))), I.FactsAt.on{Sw.sealed_twice(Pf.filled(ds, ks))}, es)
    case False{} _ _:
      I.tt_ff(I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), defs, o, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, o}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, steps)>, U32.is_lt(g, 4294967280), hs, es)

def part_began(+x: St.Ctx, o0: Bool, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o0), w, m>, +sd: Co.SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +steps: U32,
  hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool}, hs: {U32.is_lt(St.M.g(m), 4294967280) == True{} : Bool}
) -> I.Begun<Z(x, ks, o), St.World.defs(St.M.w(m)), o, C.St.begin(St.st(m), o, steps)>:
  match x m sd fx:
    case St.Ctx{+k, +N, +ds, +w0, +d} St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}} Co.SessOk{+no, Ss.DefsAt{+dn, +fd, +fn, +ln, +de}} I.Fixed{+hc, _, _, +uc}:
      part_began_if(U32.is_lt(g, 4294967280), k, N, ds, w0, d, o0, o, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok,
        no, dn, fd, fn, ln, de, hc, uc, ks, hw, steps, hl, {==}, hs)

# with no stamp left the check has no step, so that it says no 1
def stamps_if(b: Bool, -g: U32, eb: {U32.is_lt(g, 4294967280) == b : Bool}, -rw: S.World, -rm: U32, -rows: Array<S.Row>, -heads: Array<S.Head>, -mask: U32, -weak: Array<S.Weak>, -n: U32, -left: U32,
  nz: {U32.is_zero(Pd.Left(C.St.begun(b, (rw, rm), rows, heads, mask, weak, n, g, left))) == False{} : Bool}) -> {U32.is_lt(g, 4294967280) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      Ar.no({U32.is_lt(g, 4294967280) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, nz))

def stamps_of(m: St.M, -o: Bool, -steps: U32, nz: {U32.is_zero(Pd.Left(C.St.begin(St.st(m), o, steps))) == False{} : Bool}) -> {U32.is_lt(St.M.g(m), 4294967280) == True{} : Bool}:
  match m:
    case St.M{rows, heads, mask, weak, n, +g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      stamps_if(U32.is_lt(g, 4294967280), g, {==}, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), 0, U32.inc(turn), mark, wtop, wera, o}, mark, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, steps, nz)

def part_any(+x: St.Ctx, +ks: Pc.Ks(), +o: Bool, +D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(x, ks, o), D, o, s>, +sd: Co.SessOk<x, D>, +fx: I.Fixed<x>, +hw: Rc.Closed.in(St.Ctx.ds(x), ks),
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, eo: {I.Def.open(P.At(S.Def, D, k)) == o : Bool}, +a: Rc.Asked<St.Ctx.ds(x), ks, self>
) -> I.Checked<Z(x, ks, o), D, o, Co.MarkOf(P.At(S.Def, D, k), s, us, self), PSaid(x, ks, self)>:
  match x sd fx:
    case St.Ctx{+kk, +N, +ds, +w0, +d} Co.SessOk{+no, Ss.DefsAt{+dn, +fd, fn, ln, +de}} I.Fixed{hc, hn, +ba, +uc}:
      part_any_at(kk, N, ds, w0, d, ks, hw, o, D, s, b, no, uc, ba, us, fu, self, P.At(S.Def, D, k), eo, Tp.defs_any(N, ds, w0, D, dn, k, fd, de), a)

# the check of the def under the name k, again in the part
def part_route(+x: St.Ctx, o0: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o0), w, m>, +sd: Co.SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks),
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  hs: {U32.is_lt(St.M.g(m), 4294967280) == True{} : Bool}, +a: Rc.Asked<St.Ctx.ds(x), ks, self>
) -> I.Checked<Z(x, ks, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), PSaid(x, ks, self)>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  +o = I.Def.open(y)
  %Equal.sym(C.Found, C.Def.of(St.st(m), k), C.Found{St.st(m), y}, I.of_eq(m, k)) : I.Checked<Z(x, ks, o), St.World.defs(St.M.w(m)), o, C.Def.check(_, Ar.arr(U32, us), self, steps), PSaid(x, ks, self)>
  %I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps) : I.Checked<Z(x, ks, o), St.World.defs(St.M.w(m)), o, _, PSaid(x, ks, self)>
  part_any(x, ks, o, St.World.defs(St.M.w(m)), C.St.begin(St.st(m), o, steps), part_began(x, o0, o, w, m, ok, sd, fx, ks, hw, steps, hl, hs), sd, fx, hw, us, fu, self, k, {==}, a)

# what a 1 says in the part
def ran_part(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, +a: Rc.Asked<St.Ctx.ds(x), ks, self>, q: Co.Ran<x, self>) -> PSaid(x, ks, self):
  match q:
    case Co.Ran{+o0, w, +m, +ok, +sd, +fx, +us, +fu, +k, +steps, +hl, +m2, +us2, +b, +e, +al, +h1}:
      +o = I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))
      +nz = Co.snd(Co.Said(x, self), {U32.is_zero(Pd.Left(C.St.begin(St.st(m), o, steps))) == False{} : Bool},
        I.marked(Co.After(x, o), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Co.SaidAt(x, self, C.St.begin(St.st(m), o, steps)), m2, m2, {==}, us2, b, e, al, h1,
          St.World.defs(St.M.w(m)), o, Co.route(x, o0, w, m, ok, sd, fx, us, fu, self, k, steps, hl)))
      I.marked(Z(x, ks, o), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), PSaid(x, ks, self), m2, m2, {==}, us2, b, e, al, h1,
        St.World.defs(St.M.w(m)), o, part_route(x, o0, w, m, ok, sd, fx, ks, hw, us, fu, self, k, steps, hl, stamps_of(m, o, steps, nz), a))

def told_cut_ran(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, +a: Rc.Asked<St.Ctx.ds(x), ks, self>, q: Co.Ran<x, self>) -> I.Told<Pd.Cut(x, ks), self>:
  Co.fst(I.Told<Pd.Cut(x, ks), self>, PSealed<x, ks, self>, ran_part(x, ks, hw, self, a, q))

def psealed_plain(-x: St.Ctx, -ks: Pc.Ks(), -self: U32, p: Tl.Plain<St.Ctx.ds(x), self>, s: PSealed<x, ks, self>) -> I.Told<Bo.Both(x, ks), self>:
  match p s:
    case _ PSealed.plain{t}:
      t
    case Tl.Plain{+j2, n2, T2, v2, ps2, at2} PSealed.opaque{+j, n, T, v, ps, at}:
      +ej = Rc.one_index(St.Ctx.ds(x), self, j, j2, ps, ps2)
      +e1 : {Some{Bk.Def{n, T, v, True{}}} == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>} =
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{n, T, v, True{}}}, List.get(&2, Bk.Def, St.Ctx.ds(x), j), Some{Bk.Def{n2, T2, v2, False{}}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, St.Ctx.ds(x), j), Some{Bk.Def{n, T, v, True{}}}, at),
          (%Equal.sym(Nat, j, j2, ej) : {List.get(&2, Bk.Def, St.Ctx.ds(x), _) == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>}; at2))
      K.ff(I.Told<Bo.Both(x, ks), self>, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Tl.Got.o(z), Some{Bk.Def{n, T, v, True{}}}, Some{Bk.Def{n2, T2, v2, False{}}}, e1)))

# a 1 for a def that is not opaque holds of the part with heads
def told_both_ran(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, p: Tl.Plain<St.Ctx.ds(x), self>, +a: Rc.Asked<St.Ctx.ds(x), ks, self>, q: Co.Ran<x, self>) -> I.Told<Bo.Both(x, ks), self>:
  psealed_plain(x, ks, self, p, Co.snd(I.Told<Pd.Cut(x, ks), self>, PSealed<x, ks, self>, ran_part(x, ks, hw, self, a, q)))
