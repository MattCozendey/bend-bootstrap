import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./impl.bend as I
import ./known_terms.bend as Kt
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./part_cut.bend as Pc
import ./part_run.bend as Rc
import ./part_told.bend as Pd
import ./read_named.bend as Rn
import ./seal_names.bend as Sn
import ./seal_book.bend as Sb
import ./seal_told.bend as Tl
import ./part_proof.bend as Pp
import ./laws.bend as Lp
import ./top_core.bend as Co
import ../laws.bend as La
import ../../spec.bend as D
import ./heads.bend as He
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/num.bend as N

# The answer of a check, in a part with a head for each opaque def
# ================================================================
#
# This has both changes: first the part (part_told.bend), then the heads (seal_told.bend).

def Both(c: St.Ctx, +ks: Pc.Ks()) -> St.Ctx:
  Tl.Shut(Pd.Cut(c, ks))

def both_checks(x: St.Ctx, -ks: Pc.Ks()) -> Su.Checks(Both(x, ks)):
  match x:
    case St.Ctx{c, N, ds, w0, d}:
      {==}

def both_base(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Both(x, ks)>:
  match x:
    case St.Ctx{+c, +N, +ds, +w0, +d}:
      Tl.base_shut(St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d}, Pc.names_cut(N, no, ks), Pd.base_cut(St.Ctx{c, N, ds, w0, d}, ks, no, b))

def both_def(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>)
  -> St.DefOk<St.Ctx.N(Both(x, ks)), St.Ctx.ds(Both(x, ks)), St.Ctx.w0(Both(x, ks)), k, y>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      +no2 = Pc.names_cut(N, no, ks)
      +sp = Pc.split(N, no)
      Tl.def_sealed(Pc.Cuts(N, ks), no2, Pc.shut_cut(N, sp, ks), Pc.split(Pc.Cuts(N, ks), no2), Pf.filled(ds, ks), w0, k, y, Rc.def_cut(N, no, uc, sp, ds, ks, hw, w0, k, y, o))

def both_meant(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, +k: U32, -y: S.Def, -self: U32, hk: {Mg.Names.has(St.Ctx.N(x), k) == True{} : Bool}, op: {I.Def.open(y) == False{} : Bool}, me: I.Meant<St.Ctx.N(Pd.Cut(x, ks)), k, y, self>) -> I.Meant<St.Ctx.N(Both(x, ks)), k, y, self>:
  match x me:
    case St.Ctx{c, +N, +ds, +w0, d} I.Meant.open{cu, _}:
      I.Meant.open{Sn.is_open(Pc.Cuts(N, ks), Pc.split(Pc.Cuts(N, ks), Pc.names_cut(N, no, ks)), k, Pc.has_cut(N, Pc.split(N, no), ks, k, hk), cu), Tl.no_open(Sn.Shuts(Pc.Cuts(N, ks)), y, op)}
    case St.Ctx{c, +N, +ds, +w0, d} I.Meant.other{e}:
      I.Meant.other{e}

def restart_if(
  stamps: Bool, -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open0}}>,
  +hc: {k == True{} : Bool}, +uc: St.Uncut(N), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  so: {Bool.and(St.Shut(Sn.Shuts(Pc.Cuts(N, ks))), open) == False{} : Bool}, +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Tl.Restart<St.Ctx{True{}, Sn.Shuts(Pc.Cuts(N, ks)), Sb.Sealed(Pf.filled(ds, ks)), w0, d0}, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} St.Ok{+no, x0, +d, St.Room{le, +de2}, fr2, _, _, _, hs, ws, _, _, _, St.Based.check{+e, +fr, +em, +rk, +hb, +dn, +fd, +fn, +ln, +de}, St.WorldOk{_, _, _, _, _, _, sa, _}}:
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +sp = Pc.split(N, no)
      +no2 = Pc.names_cut(N, no, ks)
      +sp2 = Pc.split(Pc.Cuts(N, ks), no2)
      +ln2 : {Nat.is_le(List.length(&2, Mg.Name, Sn.Shuts(Pc.Cuts(N, ks))), P.Pow(dn)) == True{} : Bool} = (%Sn.len_shut(Pc.Cuts(N, ks), sp2) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; %Pc.len_cut(N, sp, ks) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln)
      +de3 : St.DefsOk(Sn.Shuts(Pc.Cuts(N, ks)), Sb.Sealed(Pf.filled(ds, ks)), w0, defs, P.Pow(dn)) = Tl.defs_sealed(P.Pow(dn), Pc.Cuts(N, ks), no2, Pc.shut_cut(N, sp, ks), sp2, Pf.filled(ds, ks), w0, defs, Rc.defs_cut(P.Pow(dn), N, no, uc, sp, ds, ks, hw, w0, defs, de))
      Tl.Go{I.Begun{w0, m2, {==},
        St.Ok{Sn.names_shut(Pc.Cuts(N, ks), no2), Mg.Ext.same{{==}}, d, St.Room{le, de2}, fr2, rk, em, (%Equal.sym(Nat, d, d0, de2) : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(_)) == True{} : Bool}; hl),
          (%hc : Ar.All<S.Head, h => St.HeadOk<_, w0, g2, h>, heads>; I.heads_old(k, w, w0, g, g2, l, heads, hs)),
          I.weaks_old(N, ds, Sn.Shuts(Pc.Cuts(N, ks)), Sb.Sealed(Pf.filled(ds, ks)), w, w0, m, m2, g, g2, l, weak, ws),
          {==}, I.stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), {==},
          St.Based.check{{==}, fr, em, rk, hb, dn, fd, fn, ln2, de3},
          St.WorldOk{hb, dn, fd, fn, ln2, de3, I.sames_old(N, ds, Sn.Shuts(Pc.Cuts(N, ks)), Sb.Sealed(Pf.filled(ds, ks)), w, w0, m, m2, g, g2, l, same, sa), so}}}}
    case True{} St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _}, _}:
      I.tt_ff(Tl.Restart<St.Ctx{True{}, Sn.Shuts(Pc.Cuts(N, ks)), Sb.Sealed(Pf.filled(ds, ks)), w0, d0}, C.St.begun(True{}, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, k, hc, e)
    case False{} _:
      Tl.Stop{{==}}

def restart(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), -w: Mg.Rows, m: St.M, ok: St.Ok<x, w, m>, +hc: {St.Ctx.checks(x) == True{} : Bool}, +uc: St.Uncut(St.Ctx.N(x)), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(left)), P.Pow(St.Ctx.d(x))) == True{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(Both(x, ks))), open) == False{} : Bool}) -> Tl.Restart<Both(x, ks), C.St.begin(St.st(m), open, left)>:
  match x m:
    case St.Ctx{k, +N, +ds, w0, d0} St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +open0}}:
      restart_if(U32.is_lt(g, 4294967280), k, N, ds, w0, d0, ks, hw, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, open0, ok, hc, uc, open, left, hl, so, {==})

def told_mine(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32,
  -s: S.St, +y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, b: Tl.Restart<Both(x, ks), s>, nz: {U32.is_zero(Pd.Left(s)) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}, op: {I.Def.open(y) == False{} : Bool}, hk: {Mg.Names.has(St.Ctx.N(x), k) == True{} : Bool}, me: I.Meant<St.Ctx.N(Pd.Cut(x, ks)), k, y, self>) -> I.Told<Both(x, ks), self>:
  match b:
    case Tl.Stop{z}:
      I.tt_ff(I.Told<Both(x, ks), self>, U32.is_zero(Pd.Left(s)), z, nz)
    case Tl.Go{b}:
      I.marked(Both(x, ks), C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)), I.Told<Both(x, ks), self>, m2, m2, {==}, us2, b1, e, al, h1,
        Pd.told_checked(Both(x, ks), s, b, both_checks(x, ks), both_base(x, ks, no, ba), us, fu, self, y, k, both_def(x, ks, hw, no, uc, k, y, o), both_meant(x, ks, no, k, y, self, hk, op, me)))

def mine_open(+x: St.Ctx, +ks: Pc.Ks(), -y: S.Def, op: {I.Def.open(y) == False{} : Bool}) -> {Bool.and(St.Shut(St.Ctx.N(Both(x, ks))), I.Def.open(y)) == False{} : Bool}:
  Tl.no_open(St.Ctx.N(Both(x, ks)), y, op)

def told_go(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +hc: Su.Checks(x), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  +y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, nz: {U32.is_zero(Pd.Left(C.St.begin(St.st(m), I.Def.open(y), steps))) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}, me: I.Meant<St.Ctx.N(Pd.Cut(x, ks)), k, y, self>, q: Tl.Which<St.Ctx.N(x), k, y, self>) -> I.Told<Both(x, ks), self>:
  match q:
    case Tl.Which.mine{+op, hk}:
      told_mine(x, ks, hw, no, uc, ba, us, fu, self, k, C.St.begin(St.st(m), I.Def.open(y), steps), y, o, restart(x, ks, hw, w, m, ok, hc, uc, I.Def.open(y), steps, hl, mine_open(x, ks, y, op)), nz, m2, us2, b1, e, al, h1, op, hk, me)
    case Tl.Which.other{ea}:
      Tl.told_other(Both(x, ks), self, Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), ea, C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), I.Def.t(y), I.Def.b(y), St.st(m2), Ar.arr(U32, us2), b1, e, h1)

def told_any(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +hc: Su.Checks(x), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, a: Tl.Plain<St.Ctx.ds(x), self>, +a2: Rc.Asked<St.Ctx.ds(x), ks, self>, +steps: U32, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  +y: S.Def, d: Tp.AnyDef<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), y>, nz: {U32.is_zero(Pd.Left(C.St.begin(St.st(m), I.Def.open(y), steps))) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}) -> I.Told<Both(x, ks), self>:
  match d:
    case Tp.AnyDef{+k, +o}:
      told_go(x, ks, hw, no, uc, ba, hc, us, fu, self, k, steps, w, m, ok, hl, y, o, nz, m2, us2, b1, e, al, h1, Pd.cut_meant(x, ks, no, uc, k, y, self, o, a2), Tl.which(St.Ctx.N(x), uc, Pc.split(St.Ctx.N(x), no), St.Ctx.ds(x), St.Ctx.w0(x), k, y, self, o, a))

def told_run(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +self: U32, a: Tl.Plain<St.Ctx.ds(x), self>, +a2: Rc.Asked<St.Ctx.ds(x), ks, self>, -w: Mg.Rows, +m: St.M, +us: Ar.Tree<U32>, +k: U32, +steps: U32, +m2: St.M, -us2: Ar.Tree<U32>, -b: U32,
  +ok: St.Ok<x, w, m>, +hc: Su.Checks(x), +ba: Sl.Base<x>, +uc: St.Uncut(St.Ctx.N(x)), +fu: P.Uses<us>, +hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}, +al: I.Alive(m2), +h1: {I.Is1(b) == True{} : Bool}) -> I.Told<Both(x, ks), self>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  -s = C.St.begin(St.st(m), I.Def.open(y), steps)
  -r = C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y))
  +er : {r == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark} =
    Equal.trans(C.Mark, r, C.Def.check(C.Found{St.st(m), y}, Ar.arr(U32, us), self, steps), C.Mark{St.st(m2), Ar.arr(U32, us2), b}, I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps),
      (%I.of_eq(m, k) : {C.Def.check(_, Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}; e))
  +d = I.any_def(x, w, m, ok, hc, k)
  told_any(x, ks, hw, Pd.names_ok(x, w, m, ok), uc, ba, hc, us, fu, self, a, a2, steps, w, m, ok, hl, y, d,
    I.marked(x, r, {U32.is_zero(Pd.Left(s)) == False{} : Bool}, m2, m2, {==}, us2, b, er, al, h1, Pd.alive_checked(x, s, I.begin(x, w, m, ok, hc, I.Def.open(y), steps, hl, St.shut_no(St.Ctx.N(x), I.Def.open(y), St.uncut_shut(St.Ctx.N(x), uc))), hc, ba, uc, us, fu, self, y, d)),
    m2, us2, b, er, al, h1)

# what a 1 for a def that is not opaque says in the book with heads
def told_both(-c: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(c), ks), +self: U32, a: Tl.Plain<St.Ctx.ds(c), self>, a2: Rc.Asked<St.Ctx.ds(c), ks, self>, q: I.Run<c, self>) -> I.Told<Both(c, ks), self>:
  match q:
    case I.Run{+x, +ex, w, +m, +us, +k, +steps, +m2, us2, b, ok, I.Fixed{hc, hn, ba, uc}, fu, hl, e, al, h1}:
      %ex : I.Told<Both(_, ks), self>
      +xe = Equal.sym(St.Ctx, x, c, ex)
      told_run(x, ks, (%xe : Rc.Closed.in(St.Ctx.ds(_), ks); hw), self, (%xe : Tl.Plain<St.Ctx.ds(_), self>; a), (%xe : Rc.Asked<St.Ctx.ds(_), ks, self>; a2), w, m, us, k, steps, m2, us2, b, (%xe : St.Ok<_, w, m>; ok), (%xe : Su.Checks(_); hc), (%xe : Sl.Base<_>; ba),
        (%xe : St.Uncut(St.Ctx.N(_)); uc), fu, (%xe : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(_)), U32.to_nat(steps)), P.Pow(St.Ctx.d(_))) == True{} : Bool}; hl), e, al, h1)

# The sealed part
# ---------------

def Defs() -> Data:
  List<&2, Bk.Def>

def two_defs(b: Bool, -d: Bk.Def, -f: Bk.Def, -x: Defs(), -y: Defs(), e: {x == y : Defs()}) -> {Con{Sb.Def.sealed(Pf.put(b, d, f)), x} == Con{Pf.put(b, Sb.Def.sealed(d), Sb.Def.sealed(f)), y} : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(d), r}, x, y, e)
    case False{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(f), r}, x, y, e)

def seal_con(d: Bk.Def, -r: Defs()) -> {Sb.Sealed(Con{d, r}) == Con{Sb.Def.sealed(d), Sb.Sealed(r)} : Defs()}:
  match d:
    case Bk.Def{k, T, v, o}:
      {==}

def fill_con(o: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Pc.Ks(), +f: Bk.Def) -> {Pf.fill(Con{Sb.Sealed.def(o, k, T, v), rest}, ks, f) == Con{Pf.put(Th.Names.has(ks, k), Sb.Sealed.def(o, k, T, v), f), Pf.fill(rest, ks, f)} : Defs()}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def seal_fill(ds: Defs(), +ks: Pc.Ks(), +f: Bk.Def) -> {Sb.Sealed(Pf.fill(ds, ks, f)) == Pf.fill(Sb.Sealed(ds), ks, Sb.Def.sealed(f)) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +b = Th.Names.has(ks, k)
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      %Equal.sym(Defs(), Sb.Sealed(Con{Pf.put(b, d, f), Pf.fill(rest, ks, f)}), Con{Sb.Def.sealed(Pf.put(b, d, f)), Sb.Sealed(Pf.fill(rest, ks, f))}, seal_con(Pf.put(b, d, f), Pf.fill(rest, ks, f))) : {_ == Pf.fill(Sb.Sealed(Con{Bk.Def{k, T, v, o}, rest}), ks, Sb.Def.sealed(f)) : Defs()}
      %Equal.sym(Defs(), Pf.fill(Con{Sb.Sealed.def(o, k, T, v), Sb.Sealed(rest)}, ks, Sb.Def.sealed(f)), Con{Pf.put(b, Sb.Sealed.def(o, k, T, v), Sb.Def.sealed(f)), Pf.fill(Sb.Sealed(rest), ks, Sb.Def.sealed(f))}, fill_con(o, k, T, v, Sb.Sealed(rest), ks, Sb.Def.sealed(f))) :
          {Con{Sb.Def.sealed(Pf.put(b, d, f)), Sb.Sealed(Pf.fill(rest, ks, f))} == _ : Defs()}
      two_defs(b, d, f, Sb.Sealed(Pf.fill(rest, ks, f)), Pf.fill(Sb.Sealed(rest), ks, Sb.Def.sealed(f)), seal_fill(rest, ks, f))

def filled_con(o: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Pc.Ks()) ->
  {Pf.filled(Con{Sb.Sealed.def(o, k, T, v), rest}, ks) == Pf.filled.if(Th.Names.has(ks, k), Con{Sb.Sealed.def(o, k, T, v), Pf.fill(rest, ks, Sb.Sealed.def(o, k, T, v))}, Pf.filled(rest, ks)) : Defs()}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def filled_if(b: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +ks: Pc.Ks(), ih: {Sb.Sealed(Pf.filled(rest, ks)) == Pf.filled(Sb.Sealed(rest), ks) : Defs()}) ->
  {Sb.Sealed(Pf.filled.if(b, Con{Bk.Def{k, T, v, o}, Pf.fill(rest, ks, Bk.Def{k, T, v, o})}, Pf.filled(rest, ks))) == Pf.filled.if(b, Con{Sb.Sealed.def(o, k, T, v), Pf.fill(Sb.Sealed(rest), ks, Sb.Sealed.def(o, k, T, v))}, Pf.filled(Sb.Sealed(rest), ks)) : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Sealed.def(o, k, T, v), r}, Sb.Sealed(Pf.fill(rest, ks, Bk.Def{k, T, v, o})), Pf.fill(Sb.Sealed(rest), ks, Sb.Sealed.def(o, k, T, v)), seal_fill(rest, ks, Bk.Def{k, T, v, o}))
    case False{}:
      ih

def seal_filled(ds: Defs(), +ks: Pc.Ks()) -> {Sb.Sealed(Pf.filled(ds, ks)) == Pf.filled(Sb.Sealed(ds), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), Pf.filled(Con{Sb.Sealed.def(o, k, T, v), Sb.Sealed(rest)}, ks), Pf.filled.if(Th.Names.has(ks, k), Con{Sb.Sealed.def(o, k, T, v), Pf.fill(Sb.Sealed(rest), ks, Sb.Sealed.def(o, k, T, v))}, Pf.filled(Sb.Sealed(rest), ks)), filled_con(o, k, T, v, Sb.Sealed(rest), ks)) :
          {Sb.Sealed(Pf.filled(Con{Bk.Def{k, T, v, o}, rest}, ks)) == _ : Defs()}
      filled_if(Th.Names.has(ks, k), k, T, v, o, rest, ks, seal_filled(rest, ks))

def keep_con(o: Bool, b: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Pc.Ks(), eb: {Th.Names.has(ks, k) == b : Bool}, -x: Defs(), ih: {Sb.Sealed(x) == D.Defs.keep(rest, ks) : Defs()}) -> {Sb.Sealed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == D.Defs.keep(Con{Sb.Sealed.def(o, k, T, v), rest}, ks) : Defs()}:
  match o b:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb) : {Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, Sb.Sealed(x)} == D.Defs.keep.if(_, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, D.Defs.keep(rest, ks)) : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r}, Sb.Sealed(x), D.Defs.keep(rest, ks), ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb) : {Sb.Sealed(x) == D.Defs.keep.if(_, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, D.Defs.keep(rest, ks)) : Defs()}
      ih
    case False{} True{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb) : {Con{Bk.Def{k, T, v, False{}}, Sb.Sealed(x)} == D.Defs.keep.if(_, Bk.Def{k, T, v, False{}}, D.Defs.keep(rest, ks)) : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Sb.Sealed(x), D.Defs.keep(rest, ks), ih)
    case False{} False{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb) : {Sb.Sealed(x) == D.Defs.keep.if(_, Bk.Def{k, T, v, False{}}, D.Defs.keep(rest, ks)) : Defs()}
      ih

def seal_keep(ds: Defs(), +ks: Pc.Ks()) -> {Sb.Sealed(D.Defs.keep(ds, ks)) == D.Defs.keep(Sb.Sealed(ds), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_con(o, Th.Names.has(ks, k), k, T, v, Sb.Sealed(rest), ks, {==}, D.Defs.keep(rest, ks), seal_keep(rest, ks))

# a book has the bodies for the heads of its own sealed book
def own_heads(ds: Defs()) -> Hd.Heads(Sb.Sealed(ds), ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{k, T, v, True{}}, rest}:
      ({==}, ({==}, (Hd.BodyOf.head{{==}}, own_heads(rest))))
    case Con{Bk.Def{k, T, v, False{}}, rest}:
      ({==}, ({==}, (Hd.BodyOf.same{{==}}, own_heads(rest))))

# The def
# -------

def ds_both(x: St.Ctx, -ks: Pc.Ks()) -> {St.Ctx.ds(Both(x, ks)) == Sb.Sealed(Pf.filled(St.Ctx.ds(x), ks)) : Defs()}:
  match x:
    case St.Ctx{_, _, _, _, _}:
      {==}

def ds_boths(-c: St.Ctx, -ds: Defs(), -ks: Pc.Ks(), ex: {St.Ctx.ds(c) == ds : Defs()}, h: Pp.Held<c>) -> {St.Ctx.ds(Both(c, ks)) == Sb.Sealed(Pf.filled(ds, ks)) : Defs()}:
  match h:
    case Pp.Held{x, e}:
      %ex : {St.Ctx.ds(Both(c, ks)) == Sb.Sealed(Pf.filled(_, ks)) : Defs()}
      %e : {St.Ctx.ds(Both(_, ks)) == Sb.Sealed(Pf.filled(St.Ctx.ds(_), ks)) : Defs()}
      ds_both(x, ks)

def two_part(+ds: Defs(), +ks: Pc.Ks(), +T: Bk.Term, +v: Bk.Term, t: Pp.Two<Sb.Sealed(Pf.filled(ds, ks)), T, v>) -> Pp.Two<Sb.Sealed(D.Defs.keep(ds, ks)), T, v>:
  %Equal.sym(Defs(), Sb.Sealed(D.Defs.keep(ds, ks)), D.Defs.keep(Sb.Sealed(ds), ks), seal_keep(ds, ks)) : Pp.Two<_, T, v>
  Pp.two_part(Sb.Sealed(ds), ks, T, v, (%seal_filled(ds, ks) : Pp.Two<_, T, v>; t))

def two_ran(+ds: Defs(), +ks: Pc.Ks(), +self: U32, -c: St.Ctx, +ed: {St.Ctx.ds(Both(c, ks)) == Sb.Sealed(Pf.filled(ds, ks)) : Defs()}, +n: Nat, pn: St.Placed(ds, self, n), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: I.Told<Both(c, ks), self>) -> Pp.Two<Sb.Sealed(Pf.filled(ds, ks)), T, v>:
  match t:
    case I.Told{+i, ps, g}:
      +F = Pf.filled(ds, ks)
      +j = Pf.shift(ds, ks, n)
      Pp.two_of(Sb.Sealed(F), j, k, T, v, False{}, Sb.get_sealed(F, j, Bk.Def{k, T, v, False{}}, Pf.at_filled(ds, ks, n, k, T, v, False{}, hk, at)),
        (%Rc.one_index(Sb.Sealed(F), self, i, j, (%ed : St.Placed(_, self, i); ps), Tl.placed(F, self, j, Rc.place_cut(ds, n, ks, self, k, T, v, False{}, hk, at, pn))) : I.Good<Sb.Sealed(F), _>; (%ed : I.Good<_, i>; g)))

def two_asked(+ds: Defs(), +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, ed: {St.Ctx.ds(Both(c, ks)) == Sb.Sealed(Pf.filled(ds, ks)) : Defs()}, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term,
  +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +j: Nat, +ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), +g: I.Good<ds, j>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Both(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Pp.Two<Sb.Sealed(Pf.filled(ds, ks)), T, v>:
  +e : {U32.to_nat(i) == j : Nat} = Pp.self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  +pi : St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i)) = Pp.place_of(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), j, e, ps)
  two_ran(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), c, ed, U32.to_nat(i), pi, k, T, v, hk, at, f(Tl.Plain{U32.to_nat(i), k, T, v, pi, at}, Pp.asked_at(ds, ks, i, hn, k, T, v, False{}, at, hk, j, ps, g)))

def two_first(+ds: Defs(), +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, +ex: {St.Ctx.ds(c) == ds : Defs()}, ed: {St.Ctx.ds(Both(c, ks)) == Sb.Sealed(Pf.filled(ds, ks)) : Defs()},
  +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: I.Told<c, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Both(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Pp.Two<Sb.Sealed(Pf.filled(ds, ks)), T, v>:
  match t:
    case I.Told{+j, ps, g}:
      two_asked(ds, ks, i, hn, c, ed, k, T, v, hk, at, j, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps), (%ex : I.Good<_, j>; g), f)

# a def that is not opaque is typed in the part with heads
def two_found(+ds: Defs(), +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>},
  q: Lp.Ran<ds, n>) -> Pp.Two<Sb.Sealed(D.Defs.keep(ds, ks)), T, v>:
  match q:
    case Lp.Ran{+i, +en, x, +ex, nb, t}:
      +self = Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)
      +t2 : I.Run<x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> = (%ex : I.Run<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(Defs(), St.Ctx.ds(x), ds, ex)
      two_part(ds, ks, T, v,
        two_first(ds, ks, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), x, ex, ds_boths(x, ds, ks, ex, Pp.held(x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), t2)), k, T, v, hk,
          (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}; at), I.told_of(x, self, t2),
          a => b => told_both(x, ks, (%xe : Rc.Closed.in(_, ks); hw), self, (%xe : Tl.Plain<_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; a), (%xe : Rc.Asked<_, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; b), t2)))

def Got.name(m: Maybe<&2, Bk.Def>) -> Pb.Name():
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

# what is good, and typed behind the heads, is good behind the heads
def good_two(+X: Defs(), +r: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +at: {List.get(&2, Bk.Def, X, r) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: Pp.Two<Sb.Sealed(X), T, v>, l: Ar.Both<{Th.Term.is_closed(v, 0n) == True{} : Bool}, {Lv.Def.is_live(X, r, v) == True{} : Bool}>, g: I.Good<X, r>) ->
  I.Good<Sb.Sealed(X), r>:
  match t l g:
    case Pp.Two{pT, pv} Ar.Both{ec, lv} I.Good{+k1, +T1, +v1, +o1, at1, fi, _, _, _, _}:
      +hd = own_heads(X)
      +ek : {k1 == k : Pb.Name()} = Equal.cong(Maybe<&2, Bk.Def>, Pb.Name(), m => Got.name(m), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, False{}}},
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k1, T1, v1, o1}}, List.get(&2, Bk.Def, X, r), Some{Bk.Def{k, T, v, False{}}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, X, r), Some{Bk.Def{k1, T1, v1, o1}}, at1), at))
      I.Good{k, T, v, False{}, Sb.get_sealed(X, r, Bk.Def{k, T, v, False{}}, at),
        (%Sb.index_sealed(X, k) : {_ == Some{r} : Maybe<&2, Nat>}; %ek : {Lv.Book.index(X, _) == Some{r} : Maybe<&2, Nat>}; fi), pT, pv, ec,
        Equal.trans(Bool, Lv.Def.is_live(Sb.Sealed(X), r, v), Lv.Def.is_live(X, r, v), True{}, Hl.is_live(Sb.Sealed(X), X, hd, r, v), lv)}

# What the core says 1 of, when it is not opaque, is good in a closed part of the book with a head for each opaque def
def sealed_good(+bs: Defs(), +j: Nat, +ks: Pc.Ks(), +closed: Rc.Closed.in(bs, ks), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>},
  +r: Nat, +at2: {List.get(&2, Bk.Def, D.Defs.keep(bs, ks), r) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +g: I.Good<D.Defs.keep(bs, ks), r>, f: La.Found<bs, j>) -> I.Good<Sb.Sealed(D.Defs.keep(bs, ks)), r>:
  good_two(D.Defs.keep(bs, ks), r, k, T, v, at2, two_found(bs, ks, closed, j, k, T, v, hk, at, Lp.found_ran(bs, j, f)), Pp.live_of(D.Defs.keep(bs, ks), r, k, T, v, False{}, at2, g), g)
