import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./top_places.bend as Tp
import ./impl.bend as I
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
import ../../../Shared/proofs/split.bend as By
import ./live_theory.bend as Li
import ./terms.bend as Te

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

# the def of the place self, as the part has it
def plain_of_cut(-N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -k2: U32, +i: U32, -t: U32, -b0: U32, +f: U32, +self: U32, dc: St.DefOk<N2, ds2, w0, k2, S.Def{i, t, b0, f}>,
  +ey: K.Yes(Te.and.of4(i, self)), +eo: K.No(U32.is_eq(U32.and(f, 1), 1)), cu: K.No(Mg.Names.cut(N2, k2)), sh: K.No(St.Shut(N2))) -> Tl.Plain<ds2, self>:
  match dc:
    case St.DefOk.none{e}:
      +ei : {i == 0 : U32} = Equal.cong(S.Def, U32, x => I.Def.i(x), S.Def{i, t, b0, f}, S.Def{0, 0, 0, 0}, e)
      K.no.both(Tl.Plain<ds2, self>, Te.and.of5(self), (%ei : K.Yes(Bool.and(U32.is_eq(_, self), Bool.not(U32.is_zero(self)))); ey), I.no_place(self, U32.is_zero(self), {==}))
    case St.DefOk.out{kc, _, _}:
      K.no.both(Tl.Plain<ds2, self>, Mg.Names.cut(N2, k2), kc, cu)
    case St.DefOk.shut{sh2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      K.no.both(Tl.Plain<ds2, self>, St.Shut(N2), sh2, sh)
    case St.DefOk.some{+i2, t2, b2, +f2, +e, +j, +T, +v, +op, _, _, +pl, +gi, _, _, _, _, _, _, _, _, +of, _}:
      +ei : {i == i2 : U32} = Equal.cong(S.Def, U32, x => I.Def.i(x), S.Def{i, t, b0, f}, S.Def{i2, t2, b2, f2}, e)
      +ef : {f == f2 : U32} = Equal.cong(S.Def, U32, x => {\{S.Def: _ => _ => _ => f3 => f3; \{}} : @x2: S.Def -> U32}(x), S.Def{i, t, b0, f}, S.Def{i2, t2, b2, f2}, e)
      +ey2 : K.Yes(Te.and.of4(i2, self)) = (%ei : K.Yes(Bool.and(U32.is_eq(_, self), Bool.not(U32.is_zero(self)))); ey)
      Tl.Plain{j, Mg.Names.get(N2, k2), T, v, I.place_here(St.Ctx{True{}, N2, ds2, w0, 0n}, i2, self, j, ey2, pl),
        Co.plain_at(ds2, j, Mg.Names.get(N2, k2), T, v, op, f2, False{}, gi, of, (%ef : K.No(U32.is_eq(U32.and(_, 1), 1)); eo))}

def part_any_at(+k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, +b: I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, s>,
  +no: St.NamesOk<N>, +uc: St.Uncut(N), +ba: Sl.Base<St.Ctx{k, N, ds, w0, d}>, +us: Ar.Tree<U32>, +fu: P.Uses<us>, +self: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool},
  a1: Tp.AnyDef<N, ds, w0, y>, +a: Rc.Asked<ds, ks, self>
) -> I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>:
  match a1:
    case Tp.AnyDef{+k2, dok}:
      match dok:
        case St.DefOk.none{e}:
          -t1: St.Ctx = St.Ctx{k, N, ds, w0, d}
          %Equal.sym(S.Def, y, S.Def{0, 0, 0, 0}, e) : I.Checked<Z(t1, ks, o), D, o, Co.MarkOf(_, s, us, self), PSaid(t1, ks, self)>
          %Equal.sym(Bool, Te.and.of5(self), False{}, I.no_place(self, U32.is_zero(self), {==})) : I.Checked<Z(t1, ks, o), D, o, C.Def.mark(_, s, Ar.arr(U32, us), self, 0, 0), PSaid(t1, ks, self)>
          Co.begun_78(Z(t1, ks, o), D, o, s, b, us, fu, self, 0, 0, PSaid(t1, ks, self))
        case St.DefOk.out{kc, _, _}:
          St.cut_open(I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>, Mg.Names.cut(N, k2), kc, St.uncut_open(N, k2, uc))
        case St.DefOk.shut{sh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
          K.no.both(I.Checked<Z(St.Ctx{k, N, ds, w0, d}, ks, o), D, o, Co.MarkOf(y, s, us, self), PSaid(St.Ctx{k, N, ds, w0, d}, ks, self)>, St.Shut(N), sh, St.uncut_shut(N, uc))
        case St.DefOk.some{+i, +t, +b0, +f, +e, +j, +T, +v, +op0, +hk, +nz, +pl, +gi, +gb, +gj, +pt, +pb, +ct, +cv, +nt, +nb, +of, +ru}:
          -t4 = Ar.arr(U32, us)
          +t2: St.Ctx = St.Ctx{k, N, ds, w0, d}
          +t6 = Pd.Cut(t2, ks)
          +t5 = Bo.Both(t2, ks)
          -t3 = PSaid(t2, ks, self)
          %Equal.sym(S.Def, y, S.Def{i, t, b0, f}, e) : I.Checked<Z(t2, ks, o), D, o, Co.MarkOf(_, s, us, self), t3>
          By.bool.of(Te.and.of4(i, self), fr => I.Checked<Z(t2, ks, o), D, o, C.Def.mark(fr, s, t4, self, t, b0), t3>, +ey => {\{True: \{I.Begun: w => +m => e3 => ok => ed => eo2 => eo3 => (-t9 = C.Def.mark(True{}, St.st(m), t4, self, t, b0); (-t7 = St.World.defs(St.M.w(m)); (+sp = Pc.split(N, no); +y2 = {S.Def{i, t, b0, f} : S.Def}; %Equal.sym(S.St, s, St.st(m), e3) : I.Checked<t6, D, True{}, C.Def.mark(True{}, _, t4, self, t, b0), t3>; %ed : I.Checked<t6, _, True{}, t9, t3>; %eo2 : I.Checked<t6, t7, _, t9, t3>; %ey : I.Checked<t6, t7, St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), t4, self, t, b0), t3>; I.checked_map(t6, t7, St.World.open(St.M.w(m)), C.Def.mark(Te.and.of4(i, self), St.st(m), t4, self, t, b0), Ar.Both<I.Told<t6, self>, I.Alive(m)>, t3, h => Ar.Both{Li.fst(I.Told<t6, self>, I.Alive(m), h), PSealed.opaque{j, Mg.Names.get(N, k2), T, v, I.place_here(t2, i, self, j, ey, pl), Co.plain_at(ds, j, Mg.Names.get(N, k2), T, v, op0, f, True{}, gi, of, eo3)}}, I.def_checked(t6, w, m, ok, Pd.cut_checks(t2, ks), Pd.base_cut(t2, ks, no, ba), us, fu, self, k2, y2, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k2, y2, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}), Rc.meant(N, uc, sp, ds, ks, w0, k2, y2, self, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}, a)))))); \{}}; \{False: \{I.Begun: w => +m => e3 => ok => ed => eo2 => +eo3 => (-t10 = C.Def.mark(True{}, St.st(m), t4, self, t, b0); (-t8 = St.World.defs(St.M.w(m)); (+sp = Pc.split(N, no); +y2 = {S.Def{i, t, b0, f} : S.Def}; +me = Rc.meant(N, uc, sp, ds, ks, w0, k2, y2, self, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}, a); +cu = {\{I.Meant.open: cu2 => _ => cu2; \{I.Meant.other: e2 => K.no.both(K.No(Mg.Names.cut(Pc.Cuts(N, ks), k2)), Co.Fresh(y2, self), ey, e2); \{}}} : @me2: I.Meant<Pc.Cuts(N, ks), k2, y2, self> -> K.No(Mg.Names.cut(Pc.Cuts(N, ks), k2))}(me); +pf = plain_of_cut(Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, k2, i, t, b0, f, self, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k2, y2, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}), ey, eo3, cu, Pc.shut_cut(N, sp, ks)); %Equal.sym(S.St, s, St.st(m), e3) : I.Checked<t5, D, False{}, C.Def.mark(True{}, _, t4, self, t, b0), t3>; %ed : I.Checked<t5, _, False{}, t10, t3>; %eo2 : I.Checked<t5, t8, _, t10, t3>; %ey : I.Checked<t5, t8, St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), t4, self, t, b0), t3>; I.checked_map(t5, t8, St.World.open(St.M.w(m)), C.Def.mark(Te.and.of4(i, self), St.st(m), t4, self, t, b0), Ar.Both<I.Told<t5, self>, I.Alive(m)>, t3, +h => Ar.Both{Sbk.told_unshut(t6, self, pf, Li.fst(I.Told<t5, self>, I.Alive(m), h)), PSealed.plain{Li.fst(I.Told<t5, self>, I.Alive(m), h)}}, I.def_checked(t5, w, m, ok, Bo.both_checks(t2, ks), Bo.both_base(t2, ks, no, ba), us, fu, self, k2, y2, Bo.both_def(t2, ks, hw, no, uc, k2, y2, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}), Bo.both_meant(t2, ks, no, k2, y2, self, hk, eo3, me)))))); \{}}; \{}}} : @o2: Bool -> @b2: I.Begun<Z(t2, ks, o2), D, o2, s> -> @+eo3: {U32.is_eq(U32.and(f, 1), 1) == o2 : Bool} -> I.Checked<Z(t2, ks, o2), D, o2, C.Def.mark(True{}, s, t4, self, t, b0), t3>}(o, b, (%e : {I.Def.open(_) == o : Bool}; eo)), ey => Co.begun_78(Z(t2, ks, o), D, o, s, b, us, fu, self, t, b0, t3))

# The check again, in the part
# ----------------------------

def part_began_if(stamps: Bool, +k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w0: Mg.Rows, +d: Nat, o0: Bool, +o: Bool, -w: Mg.Rows,
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<Co.After(St.Ctx{k, N, ds, w0, d}, o0), w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +no: St.NamesOk<N>, +dn: Nat, +fd: P.Full(S.Def, dn, defs), +fn: K.Yes(Nat.is_le(dn, 24n)), +ln: K.Yes(Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn))), +de: St.DefsOk(N, ds, w0, defs, P.Pow(dn)),
  +hc: K.Yes(k), +uc: St.Uncut(N), +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +steps: U32,
  hl: K.Yes(Nat.is_le(Te.add.of2(mark, steps), P.Pow(d))), es: {U32.is_lt(g, 4294967280) == stamps : Bool}, hs: K.Yes(U32.is_lt(g, 4294967280))
) -> I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), defs, o, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, o}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, steps)>:
  match stamps o0 o:
    case True{} True{} True{}:
      +sp = Pc.split(N, no)
      Ss.across_check(k, N, ds, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.DefsAt{dn, fd, fn, (%Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == o0 : Bool}; ln), Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de)}, o0, steps, hl, St.shut_no(Pc.Cuts(N, ks), o0, Pc.shut_cut(N, sp, ks)), I.FactsAt.off{{==}}, es)
    case True{} True{} False{}:
      +t3 = Pc.names_cut(N, no, ks)
      +t2 = Pc.Cuts(N, ks)
      +t1 = Pf.filled(ds, ks)
      +sp = Pc.split(N, no)
      Ss.across_check(k, N, ds, Sn.Shuts(t2), Se.Sealed(t1), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, Ss.Far.then{t2, t1, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.Far.link{Ss.Link.shut{t3, {==}, {==}}, t1, Se.Sealed(t1), {==}, {==}}}, Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(t2, Pc.split(t2, t3)) : {Nat.is_le(_, P.Pow(dn)) == o0 : Bool}; %Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == o0 : Bool}; ln), Tl.defs_sealed(P.Pow(dn), t2, t3, Pc.shut_cut(N, sp, ks), Pc.split(t2, t3), t1, w0, defs, Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de))}, o, steps, hl, K.and.f(St.Shut(Sn.Shuts(t2))), I.FactsAt.on{Sw.sealed_twice(t1)}, es)
    case True{} False{} True{}:
      +sp = Pc.split(N, no)
      Ss.across_check(o, Sn.Shuts(N), Se.Sealed(ds), Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, {==}, Ss.Far.then{N, ds, Ss.Far.link{Ss.Link.back{no, {==}, {==}}, Se.Sealed(ds), ds, {==}, {==}}, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}}, Ss.DefsAt{dn, fd, fn, (%Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == o : Bool}; ln), Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de)}, o, steps, hl, St.shut_no(Pc.Cuts(N, ks), o, Pc.shut_cut(N, sp, ks)), I.FactsAt.off{{==}}, es)
    case True{} False{} False{}:
      +t6 = Pc.names_cut(N, no, ks)
      +t5 = Pc.Cuts(N, ks)
      +t4 = Pf.filled(ds, ks)
      +sp = Pc.split(N, no)
      Ss.across_check(True{}, Sn.Shuts(N), Se.Sealed(ds), Sn.Shuts(t5), Se.Sealed(t4), w0, d, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, {==}, Ss.Far.then{N, ds, Ss.Far.link{Ss.Link.back{no, {==}, {==}}, Se.Sealed(ds), ds, {==}, {==}}, Ss.Far.then{t5, t4, Ss.Far.cut{no, uc, ks, ds, {==}, hw, {==}, {==}}, Ss.Far.link{Ss.Link.shut{t6, {==}, {==}}, t4, Se.Sealed(t4), {==}, {==}}}}, Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(t5, Pc.split(t5, t6)) : K.Yes(Nat.is_le(_, P.Pow(dn))); %Pc.len_cut(N, sp, ks) : K.Yes(Nat.is_le(_, P.Pow(dn))); ln), Tl.defs_sealed(P.Pow(dn), t5, t6, Pc.shut_cut(N, sp, ks), Pc.split(t5, t6), t4, w0, defs, Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de))}, o0, steps, hl, K.and.f(St.Shut(Sn.Shuts(t5))), I.FactsAt.on{Sw.sealed_twice(t4)}, es)
    case False{} _ _:
      K.no.both(I.Begun<Z(St.Ctx{k, N, ds, w0, d}, ks, o), defs, o, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, o}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, steps)>, U32.is_lt(g, 4294967280), hs, es)

def part_began(+x: St.Ctx, o0: Bool, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o0), w, m>, +sd: Co.SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +steps: U32,
  hl: K.Yes(Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x)))), hs: K.Yes(U32.is_lt(St.M.g(m), 4294967280))
) -> I.Begun<Z(x, ks, o), St.World.defs(St.M.w(m)), o, C.St.begin(St.st(m), o, steps)>:
  match x m sd fx:
    case St.Ctx{+k, +N, +ds, +w0, +d} St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}} Co.SessOk{+no, Ss.DefsAt{+dn, +fd, +fn, +ln, +de}} I.Fixed{+hc, _, _, +uc}:
      part_began_if(U32.is_lt(g, 4294967280), k, N, ds, w0, d, o0, o, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok,
        no, dn, fd, fn, ln, de, hc, uc, ks, hw, steps, hl, {==}, hs)

def part_any(+x: St.Ctx, +ks: Pc.Ks(), +o: Bool, +D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<Z(x, ks, o), D, o, s>, +sd: Co.SessOk<x, D>, +fx: I.Fixed<x>, +hw: Rc.Closed.in(St.Ctx.ds(x), ks),
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, eo: {I.Def.open(P.At(S.Def, D, k)) == o : Bool}, +a: Rc.Asked<St.Ctx.ds(x), ks, self>
) -> I.Checked<Z(x, ks, o), D, o, Co.MarkOf(P.At(S.Def, D, k), s, us, self), PSaid(x, ks, self)>:
  match x sd fx:
    case St.Ctx{+kk, +N, +ds, +w0, +d} Co.SessOk{+no, Ss.DefsAt{+dn, +fd, _, _, +de}} I.Fixed{_, _, +ba, +uc}:
      part_any_at(kk, N, ds, w0, d, ks, hw, o, D, s, b, no, uc, ba, us, fu, self, P.At(S.Def, D, k), eo, Tp.defs_any(N, ds, w0, D, dn, k, fd, de), a)

# what a 1 says in the part
def ran_part(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, +a: Rc.Asked<St.Ctx.ds(x), ks, self>, q: Co.Ran<x, self>) -> PSaid(x, ks, self):
  match q:
    case Co.Ran{+o0, w, +m, +ok, +sd, +fx, +us, +fu, +k, +steps, +hl, +m2, +us2, +b, +e, +al, +h1}:
      -t2 = C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps)
      +t1 = St.World.defs(St.M.w(m))
      +o = I.open.At(m, k)
      +nz = Li.snd(Co.Said(x, self), K.No(U32.is_zero(Pd.Left(C.St.begin(St.st(m), o, steps)))),
        I.marked(Co.After(x, o), t2, Co.SaidAt(x, self, C.St.begin(St.st(m), o, steps)), m2, m2, {==}, us2, b, e, al, h1,
          t1, o, Co.route(x, o0, w, m, ok, sd, fx, us, fu, self, k, steps, hl)))
      I.marked(Z(x, ks, o), t2, PSaid(x, ks, self), m2, m2, {==}, us2, b, e, al, h1,
        t1, o, (+y = P.At(S.Def, t1, k); +o2 = I.Def.open(y); %Equal.sym(C.Found, C.Def.of(St.st(m), k), C.Found{St.st(m), y}, I.of_eq(m, k)) : I.Checked<Z(x, ks, o2), t1, o2, C.Def.check(_, Ar.arr(U32, us), self, steps), PSaid(x, ks, self)>; %I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps) : I.Checked<Z(x, ks, o2), t1, o2, _, PSaid(x, ks, self)>; part_any(x, ks, o2, t1, C.St.begin(St.st(m), o2, steps), part_began(x, o0, o2, w, m, ok, sd, fx, ks, hw, steps, hl, {\{St.M: rows => heads => mask => weak => n => +g => _ => _ => \{St.World: book => bm => defs => same => seen => log => _ => turn => +mark => wtop => wera => _ => nz3 => By.bool.of(U32.is_lt(g, 4294967280), b2 => @nz2: K.No(U32.is_zero(Pd.Left(C.St.begun(b2, (S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), 0, U32.inc(turn), mark, wtop, wera, o}, mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, steps)))) -> K.Yes(U32.is_lt(g, 4294967280)), eb => nz2 => eb, eb => nz2 => K.ff(K.Yes(U32.is_lt(g, 4294967280)), Equal.sym(Bool, True{}, False{}, nz2)))(nz3); \{}}; \{}} : @m3: St.M -> @nz3: K.No(U32.is_zero(Pd.Left(C.St.begin(St.st(m3), o, steps)))) -> K.Yes(U32.is_lt(St.M.g(m3), 4294967280))}(m, nz)), sd, fx, hw, us, fu, self, k, {==}, a)))

def psealed_plain(-x: St.Ctx, -ks: Pc.Ks(), -self: U32, p: Tl.Plain<St.Ctx.ds(x), self>, s: PSealed<x, ks, self>) -> I.Told<Bo.Both(x, ks), self>:
  match p s:
    case _ PSealed.plain{t}:
      t
    case Tl.Plain{+j2, n2, T2, v2, ps2, at2} PSealed.opaque{+j, n, T, v, ps, at}:
      +ej = Rc.one_index(St.Ctx.ds(x), self, j, j2, ps, ps2)
      +e1 : {Some{Bk.Def{n, T, v, True{}}} == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>} =
        %at : {_ == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>}
        (%Equal.sym(Nat, j, j2, ej) : {List.get(&2, Bk.Def, St.Ctx.ds(x), _) == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>}; at2)
      K.ff(I.Told<Bo.Both(x, ks), self>, Equal.sym(Bool, True{}, False{}, (%e1 : {Tl.Got.o(Some{Bk.Def{n, T, v, True{}}}) == Tl.Got.o(_) : Bool}; {==})))
