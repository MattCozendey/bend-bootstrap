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
import ./sealed.bend as Se

# The answer of a check, with a head for each opaque def
# ======================================================
#
# As for a part (part_told.bend): the check that said 1 is the same run, but its proof speaks of another book.

# The table of the defs
# ---------------------

def placed(+ds: Sb.Defs(), -i: U32, -j: Nat, p: St.Placed(ds, i, j)) -> St.Placed(Se.Sealed(ds), i, j):
  %Sb.len_sealed(ds) : {Nat.add(U32.to_nat(i), _) == Nat.add(j, St.Whole(16777216, j)) : Nat}
  p

def def_yes(-N: Mg.Names, +no: St.NamesOk<N>, +s: Pc.Split<N>, +ds: Sb.Defs(), -w: Mg.Rows, +k: U32, -x: S.Def, +n: Mg.Name, +en: {n == Mg.Names.get(N, k) : Mg.Name}, +i: U32, +t: U32, +b: U32, +f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, +j: Nat, +T: Bk.Term, +v: Bk.Term, o: Bool,
  +hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: St.Placed(ds, i, j),
  gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, gb: {Ev.Book.get(ds, n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, gj: {Lv.Book.index(ds, n) == Some{j} : Maybe<&2, Nat>},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {St.Closed(T) == True{} : Bool}, cv: {St.Closed(v) == True{} : Bool}, nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
  op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: St.RuleOk<N, ds, n, v, U32.shr(f)>) -> St.DefOk<Sn.Shuts(N), Se.Sealed(ds), w, k, x>:
  match o:
    case True{}:
      +ek : {n == Mg.Names.get(Sn.Shuts(N), k) : Mg.Name} = Equal.trans(Mg.Name, n, Mg.Names.get(N, k), Mg.Names.get(Sn.Shuts(N), k), en, Equal.sym(Mg.Name, Mg.Names.get(Sn.Shuts(N), k), Mg.Names.get(N, k), Sn.get_shut(N, s, k, hk)))
      St.DefOk.shut{Sn.shut_is(N, s), i, t, b, f, e, j, T, Bk.Term.Ref{n}, Sn.has_shut(N, s, k, hk), nz, placed(ds, i, j, pl),
        (%ek : {List.get(&2, Bk.Def, Se.Sealed(ds), j) == Some{Bk.Def{_, T, Bk.Term.Ref{n}, True{}}} : Maybe<&2, Bk.Def>}; Sb.get_sealed(ds, j, Bk.Def{n, T, v, True{}}, gi)),
        (%ek : {Ev.Book.get(Se.Sealed(ds), _) == Some{Bk.Def{_, T, Bk.Term.Ref{n}, True{}}} : Maybe<Bk.Def>}; Sb.bget_sealed(ds, n, Bk.Def{n, T, v, True{}}, gb)),
        (%ek : {Lv.Book.index(Se.Sealed(ds), _) == Some{j} : Maybe<&2, Nat>}; %Sb.index_sealed(ds, n) : {_ == Some{j} : Maybe<&2, Nat>}; gj),
        Sn.is_shut(N, no, w, t, T, pt), ct, nt, op}
    case False{}:
      +ek : {n == Mg.Names.get(Sn.Shuts(N), k) : Mg.Name} = Equal.trans(Mg.Name, n, Mg.Names.get(N, k), Mg.Names.get(Sn.Shuts(N), k), en, Equal.sym(Mg.Name, Mg.Names.get(Sn.Shuts(N), k), Mg.Names.get(N, k), Sn.get_shut(N, s, k, hk)))
      St.DefOk.some{i, t, b, f, e, j, T, v, False{}, Sn.has_shut(N, s, k, hk), nz, placed(ds, i, j, pl),
        (%ek : {List.get(&2, Bk.Def, Se.Sealed(ds), j) == Some{Bk.Def{_, T, v, False{}}} : Maybe<&2, Bk.Def>}; Sb.get_sealed(ds, j, Bk.Def{n, T, v, False{}}, gi)),
        (%ek : {Ev.Book.get(Se.Sealed(ds), _) == Some{Bk.Def{_, T, v, False{}}} : Maybe<Bk.Def>}; Sb.bget_sealed(ds, n, Bk.Def{n, T, v, False{}}, gb)),
        (%ek : {Lv.Book.index(Se.Sealed(ds), _) == Some{j} : Maybe<&2, Nat>}; %Sb.index_sealed(ds, n) : {_ == Some{j} : Maybe<&2, Nat>}; gj),
        Sn.is_shut(N, no, w, t, T, pt), Sn.is_shut(N, no, w, b, v, pb), ct, cv, nt, nb, op, (%ek : St.RuleOk<Sn.Shuts(N), Se.Sealed(ds), _, v, U32.shr(f)>; Sb.rule_sealed(N, s, ds, n, v, U32.shr(f), ru))}

def def_named(-N: Mg.Names, +no: St.NamesOk<N>, +s: Pc.Split<N>, +ds: Sb.Defs(), -w: Mg.Rows, +k: U32, -x: S.Def, nm: Rc.Named<N, k>, +i: U32, +t: U32, +b: U32, +f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, +j: Nat, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +hk: {Mg.Names.has(N, k) == True{} : Bool}, nz: {U32.is_zero(i) == False{} : Bool}, pl: St.Placed(ds, i, j),
  gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<&2, Bk.Def>}, gb: {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, v, o}} : Maybe<Bk.Def>}, gj: {Lv.Book.index(ds, Mg.Names.get(N, k)) == Some{j} : Maybe<&2, Nat>},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {St.Closed(T) == True{} : Bool}, cv: {St.Closed(v) == True{} : Bool}, nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
  op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), v, U32.shr(f)>) -> St.DefOk<Sn.Shuts(N), Se.Sealed(ds), w, k, x>:
  match nm:
    case Rc.Named{+n, +en}:
      +ne = Equal.sym(Mg.Name, n, Mg.Names.get(N, k), en)
      def_yes(N, no, s, ds, w, k, x, n, en, i, t, b, f, e, j, T, v, o, hk, nz, pl,
        (%ne : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; gi), (%ne : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>}; gb),
        (%ne : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj), pt, pb, ct, cv, nt, nb, op, (%ne : St.RuleOk<N, ds, _, v, U32.shr(f)>; ru))

# what the table has for the number k, with heads
def def_sealed(+N: Mg.Names, +no: St.NamesOk<N>, +un: {St.Shut(N) == False{} : Bool}, +s: Pc.Split<N>, +ds: Sb.Defs(), -w: Mg.Rows, +k: U32, -x: S.Def, q: St.DefOk<N, ds, w, k, x>) -> St.DefOk<Sn.Shuts(N), Se.Sealed(ds), w, k, x>:
  match q:
    case St.DefOk.none{e}:
      St.DefOk.none{e}
    case St.DefOk.out{kc, +hk, e}:
      St.DefOk.out{Equal.trans(Bool, Mg.Names.cut(Sn.Shuts(N), k), Mg.Names.cut(N, k), True{}, Sn.cut_shut(N, s, k, hk), kc), Sn.has_shut(N, s, k, hk),
        (%Equal.sym(Mg.Name, Mg.Names.get(Sn.Shuts(N), k), Mg.Names.get(N, k), Sn.get_shut(N, s, k, hk)) : {Ev.Book.get(Se.Sealed(ds), _) == None{} : Maybe<Bk.Def>};
         Equal.trans(Maybe<Bk.Def>, Ev.Book.get(Se.Sealed(ds), Mg.Names.get(N, k)), Sb.GotB(Ev.Book.get(ds, Mg.Names.get(N, k))), None{}, Sb.bget_all(ds, Mg.Names.get(N, k)),
           Equal.cong(Maybe<Bk.Def>, Maybe<Bk.Def>, m => Sb.GotB(m), Ev.Book.get(ds, Mg.Names.get(N, k)), None{}, e)))}
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(St.DefOk<Sn.Shuts(N), Se.Sealed(ds), w, k, x>, St.Shut(N), sh, un)
    case St.DefOk.some{+i, +t, +b, +f, e, +j, +T, +v, +o, +hk, nz, pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      def_named(N, no, s, ds, w, k, x, Rc.named(ds, j, N, k, T, v, o, gi), i, t, b, f, e, j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru)

def defs_sealed(n: Nat, +N: Mg.Names, +no: St.NamesOk<N>, +un: {St.Shut(N) == False{} : Bool}, +s: Pc.Split<N>, +ds: Sb.Defs(), -w: Mg.Rows, -defs: Ar.Tree<S.Def>, q: St.DefsOk(N, ds, w, defs, n)) -> St.DefsOk(Sn.Shuts(N), Se.Sealed(ds), w, defs, n):
  match n q:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{l, r}:
      Ar.Both{def_sealed(N, no, un, s, ds, w, U.U(p), P.At(S.Def, defs, U.U(p)), l), defs_sealed(p, N, no, un, s, ds, w, defs, r)}

# The def that the core is asked for
# ----------------------------------

# the place self is that of a def that is not opaque
type Plain<-ds: Sb.Defs(), -self: U32> is Data:
  Plain{j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, ps: St.Placed(ds, self, j), at: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, False{}}} : Maybe<&2, Bk.Def>}}

# the def x of the table is that one, or has another place
type Which<-N: Mg.Names, -k: U32, -x: S.Def, -self: U32> is Data:
  Which.mine{op: {I.Def.open(x) == False{} : Bool}, hk: {Mg.Names.has(N, k) == True{} : Bool}}
  Which.other{e: {Bool.and(U32.is_eq(I.Def.i(x), self), Bool.not(U32.is_zero(self))) == False{} : Bool}}

def Got.o(m: Maybe<&2, Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

def which_mine(-N: Mg.Names, s: Pc.Split<N>, -ds: Sb.Defs(), +k: U32, -x: S.Def, -self: U32, -i: U32, -t: U32, -b: U32, -f: U32, e: {x == S.Def{i, t, b, f} : S.Def}, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -o: Bool, +j: Nat, hk: {Mg.Names.has(N, k) == True{} : Bool}, es: {i == self : U32},
  pl: St.Placed(ds, i, j), gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, a: Plain<ds, self>) -> Which<N, k, x, self>:
  match a:
    case Plain{+j2, n2, T2, v2, ps, at}:
      Which.mine{
        (%Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {I.Def.open(_) == False{} : Bool};
         Equal.trans(Bool, U32.is_eq(U32.and(f, 1), 1), o, False{}, op,
           Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Got.o(z), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{n2, T2, v2, False{}}},
             Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{n, T, v, o}}, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{n2, T2, v2, False{}}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{n, T, v, o}}, gi),
               (%Rc.one_index(ds, self, j2, j, ps, (%es : St.Placed(ds, _, j); pl)) : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>}; at))))),
        hk}

def which_if(y: Bool, -N: Mg.Names, s: Pc.Split<N>, -ds: Sb.Defs(), +k: U32, -x: S.Def, +self: U32, +i: U32, -t: U32, -b: U32, -f: U32, +e: {x == S.Def{i, t, b, f} : S.Def}, ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == y : Bool}, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -o: Bool, +j: Nat,
  hk: {Mg.Names.has(N, k) == True{} : Bool}, pl: St.Placed(ds, i, j), gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, a: Plain<ds, self>) -> Which<N, k, x, self>:
  match y:
    case False{}:
      Which.other{(%Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Bool.and(U32.is_eq(I.Def.i(_), self), Bool.not(U32.is_zero(self))) == False{} : Bool}; ey)}
    case True{}:
      which_mine(N, s, ds, k, x, self, i, t, b, f, e, n, T, v, o, j, hk, Q.eq.of(i, self, K.and.l(U32.is_eq(i, self), Bool.not(U32.is_zero(self)), ey)), pl, gi, op, a)

def which(-N: Mg.Names, uc: St.Uncut(N), s: Pc.Split<N>, -ds: Sb.Defs(), -w: Mg.Rows, +k: U32, -x: S.Def, +self: U32, q: St.DefOk<N, ds, w, k, x>, a: Plain<ds, self>) -> Which<N, k, x, self>:
  match q:
    case St.DefOk.none{e}:
      Which.other{(%Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : {Bool.and(U32.is_eq(I.Def.i(_), self), Bool.not(U32.is_zero(self))) == False{} : Bool}; I.no_place(self, U32.is_zero(self), {==}))}
    case St.DefOk.out{kc, _, _}:
      St.cut_open(Which<N, k, x, self>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(Which<N, k, x, self>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, t, b, f, e, +j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      which_if(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), N, s, ds, k, x, self, i, t, b, f, e, {==}, Mg.Names.get(N, k), T, v, o, j, hk, pl, gi, op, a)

# The state with heads
# --------------------

def Shut(c: St.Ctx) -> St.Ctx:
  match c:
    case St.Ctx{_, N, ds, w0, d}:
      St.Ctx{True{}, Sn.Shuts(N), Se.Sealed(ds), w0, d}

def base_shut(+x: St.Ctx, +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Shut(x)>:
  match x b:
    case St.Ctx{c, +N, +ds, +w0, d} Sl.Base{so, t1, t2, qs, ze}:
      +sp = Pc.split(N, no)
      Sl.Base{Sb.solid_sealed(ds, so), Sn.is_shut(N, no, w0, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1), Sn.is_shut(N, no, w0, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2),
        Sn.is_shut(N, no, w0, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs),
        (%Equal.sym(Mg.Name, Mg.Names.get(Sn.Shuts(N), 6), Mg.Names.get(N, 6), Sn.get_shut(N, sp, 6, Pd.has_6(N, no))) :
            Mg.Is<Sn.Shuts(N), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Mg.Names.get(Sn.Shuts(N), 4)}}>;
         %Equal.sym(Mg.Name, Mg.Names.get(Sn.Shuts(N), 4), Mg.Names.get(N, 4), Sn.get_shut(N, sp, 4, Rn.has_4(N, no))) :
            Mg.Is<Sn.Shuts(N), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{_}}>;
         Sn.is_shut(N, no, w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}, ze))}

# the check begins in a good state with heads, or has no step
type Restart<-c: St.Ctx, -r: S.St> is Data:
  Go{b: I.Begun<c, r>}
  Stop{e: {U32.is_zero(Pd.Left(r)) == True{} : Bool}}

def restart_if(
  stamps: Bool, -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {k == True{} : Bool}, +uc: St.Uncut(N), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  so: {Bool.and(St.Shut(Sn.Shuts(N)), open) == False{} : Bool}, +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Restart<St.Ctx{True{}, Sn.Shuts(N), Se.Sealed(ds), w0, d0}, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} St.Ok{+no, x0, +d, St.Room{le, +de2}, fr2, _, _, _, hs, ws, _, _, _, St.Based.check{+e, +fr, +em, +rk, +hb, _, +dn, +fd, +fn, +ln, +de}, St.WorldOk{_, _, _, _, _, _, sa, _}}:
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +sp = Pc.split(N, no)
      +ln2 : {Nat.is_le(List.length(&2, Mg.Name, Sn.Shuts(N)), P.Pow(dn)) == True{} : Bool} = (%Sn.len_shut(N, sp) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln)
      +de3 : St.DefsOk(Sn.Shuts(N), Se.Sealed(ds), w0, defs, P.Pow(dn)) = defs_sealed(P.Pow(dn), N, no, St.uncut_shut(N, uc), sp, ds, w0, defs, de)
      Go{I.Begun{w0, m2, {==},
        St.Ok{Sn.names_shut(N, no), Mg.Ext.same{{==}}, d, St.Room{le, de2}, fr2, rk, em, (%Equal.sym(Nat, d, d0, de2) : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, w0), U32.to_nat(left)), P.Pow(_)) == True{} : Bool}; hl),
          (%hc : Ar.All<S.Head, h => St.HeadOk<_, w0, g2, h>, heads>; I.heads_old(k, w, w0, g, g2, l, heads, hs)),
          I.weaks_old(N, ds, Sn.Shuts(N), Se.Sealed(ds), w, w0, m, m2, g, g2, l, weak, ws),
          {==}, I.stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), {==},
          St.Based.check{{==}, fr, em, rk, hb, dn, fd, fn, ln2, de3},
          St.WorldOk{hb, dn, fd, fn, ln2, de3, I.sames_old(N, ds, Sn.Shuts(N), Se.Sealed(ds), w, w0, m, m2, g, g2, l, same, sa), so}}, {==}, {==}}}
    case True{} St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff(Restart<St.Ctx{True{}, Sn.Shuts(N), Se.Sealed(ds), w0, d0}, C.St.begun(True{}, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, k, hc, e)
    case False{} _:
      Stop{{==}}

def restart(+x: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<x, w, m>, +hc: {St.Ctx.checks(x) == True{} : Bool}, +uc: St.Uncut(St.Ctx.N(x)), +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(left)), P.Pow(St.Ctx.d(x))) == True{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(Shut(x))), open) == False{} : Bool}) -> Restart<Shut(x), C.St.begin(St.st(m), open, left)>:
  match x m:
    case St.Ctx{k, +N, +ds, w0, d0} St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}}:
      restart_if(U32.is_lt(g, 4294967280), k, N, ds, w0, d0, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, uc, open, left, hl, so, {==})

def shut_checks(x: St.Ctx) -> Su.Checks(Shut(x)):
  match x:
    case St.Ctx{c, N, ds, w0, d}:
      {==}

def shut_def(+x: St.Ctx, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>) -> St.DefOk<St.Ctx.N(Shut(x)), St.Ctx.ds(Shut(x)), St.Ctx.w0(Shut(x)), k, y>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      def_sealed(N, no, St.uncut_shut(N, uc), Pc.split(N, no), ds, w0, k, y, o)

def no_open(+N: Mg.Names, -y: S.Def, op: {I.Def.open(y) == False{} : Bool}) -> {Bool.and(St.Shut(N), I.Def.open(y)) == False{} : Bool}:
  %Equal.sym(Bool, I.Def.open(y), False{}, op) : {Bool.and(St.Shut(N), _) == False{} : Bool}
  K.and.f(St.Shut(N))

def shut_meant(+x: St.Ctx, +k: U32, -y: S.Def, -self: U32, op: {I.Def.open(y) == False{} : Bool}, cu: {Mg.Names.cut(Sn.Shuts(St.Ctx.N(x)), k) == False{} : Bool}) -> I.Meant<St.Ctx.N(Shut(x)), k, y, self>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      I.Meant.open{cu, no_open(Sn.Shuts(N), y, op)}

def Mark.byte(m: C.Mark) -> U32:
  match m:
    case C.Mark{_, _, b}:
      b

def no_mark(-s: S.St, -us: Array<U32>, -self: U32, -t: U32, -b: U32, -s2: S.St, -us2: Array<U32>, -b1: U32, e: {C.Def.mark(False{}, s, us, self, t, b) == C.Mark{s2, us2, b1} : C.Mark}, h1: {I.Is1(b1) == True{} : Bool}) -> Empty:
  K.ff(Empty, (%Equal.sym(C.Mark, C.Def.mark(False{}, s, us, self, t, b), C.Mark{s2, us2, b1}, e) : {I.Is1(Mark.byte(_)) == True{} : Bool}; h1))

# a def of another place gets no 1
def told_other(-c: St.Ctx, -self: U32, +a: Bool, ea: {a == False{} : Bool}, -s: S.St, -us: Array<U32>, -t: U32, -b: U32, -s2: S.St, -us2: Array<U32>, -b1: U32, e: {C.Def.mark(a, s, us, self, t, b) == C.Mark{s2, us2, b1} : C.Mark}, h1: {I.Is1(b1) == True{} : Bool}) -> I.Told<c, self>:
  Empty.absurd(I.Told<c, self>, no_mark(s, us, self, t, b, s2, us2, b1, (%ea : {C.Def.mark(_, s, us, self, t, b) == C.Mark{s2, us2, b1} : C.Mark}; e), h1))

def told_mine(+x: St.Ctx, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32,
  -s: S.St, +y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, b: Restart<Shut(x), s>, nz: {U32.is_zero(Pd.Left(s)) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}, op: {I.Def.open(y) == False{} : Bool}, cu: {Mg.Names.cut(Sn.Shuts(St.Ctx.N(x)), k) == False{} : Bool}) -> I.Told<Shut(x), self>:
  match b:
    case Stop{z}:
      I.tt_ff(I.Told<Shut(x), self>, U32.is_zero(Pd.Left(s)), z, nz)
    case Go{b}:
      I.marked(Shut(x), C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)), I.Told<Shut(x), self>, m2, m2, {==}, us2, b1, e, al, h1,
        Pd.told_checked(Shut(x), s, b, shut_checks(x), base_shut(x, no, ba), us, fu, self, y, k, shut_def(x, no, uc, k, y, o), shut_meant(x, k, y, self, op, cu)))

def mine_open(+x: St.Ctx, -y: S.Def, op: {I.Def.open(y) == False{} : Bool}) -> {Bool.and(St.Shut(St.Ctx.N(Shut(x))), I.Def.open(y)) == False{} : Bool}:
  no_open(St.Ctx.N(Shut(x)), y, op)

def told_go(+x: St.Ctx, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +hc: Su.Checks(x), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  +y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, nz: {U32.is_zero(Pd.Left(C.St.begin(St.st(m), I.Def.open(y), steps))) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}, q: Which<St.Ctx.N(x), k, y, self>) -> I.Told<Shut(x), self>:
  match q:
    case Which.mine{+op, hk}:
      told_mine(x, no, uc, ba, us, fu, self, k, C.St.begin(St.st(m), I.Def.open(y), steps), y, o, restart(x, w, m, ok, hc, uc, I.Def.open(y), steps, hl, mine_open(x, y, op)), nz, m2, us2, b1, e, al, h1, op, Sn.is_open(St.Ctx.N(x), Pc.split(St.Ctx.N(x), no), k, hk, St.uncut_open(St.Ctx.N(x), k, uc)))
    case Which.other{ea}:
      told_other(Shut(x), self, Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), ea, C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), I.Def.t(y), I.Def.b(y), St.st(m2), Ar.arr(U32, us2), b1, e, h1)

def told_any(+x: St.Ctx, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), ba: Sl.Base<x>, +hc: Su.Checks(x), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, a: Plain<St.Ctx.ds(x), self>, +steps: U32, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  +y: S.Def, d: Tp.AnyDef<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), y>, nz: {U32.is_zero(Pd.Left(C.St.begin(St.st(m), I.Def.open(y), steps))) == False{} : Bool},
  +m2: St.M, -us2: Ar.Tree<U32>, -b1: U32, e: {C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), C.St.begin(St.st(m), I.Def.open(y), steps), Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y)) == C.Mark{St.st(m2), Ar.arr(U32, us2), b1} : C.Mark},
  al: I.Alive(m2), h1: {I.Is1(b1) == True{} : Bool}) -> I.Told<Shut(x), self>:
  match d:
    case Tp.AnyDef{+k, +o}:
      told_go(x, no, uc, ba, hc, us, fu, self, k, steps, w, m, ok, hl, y, o, nz, m2, us2, b1, e, al, h1, which(St.Ctx.N(x), uc, Pc.split(St.Ctx.N(x), no), St.Ctx.ds(x), St.Ctx.w0(x), k, y, self, o, a))

def told_run(+x: St.Ctx, +self: U32, a: Plain<St.Ctx.ds(x), self>, -w: Mg.Rows, +m: St.M, +us: Ar.Tree<U32>, +k: U32, +steps: U32, +m2: St.M, -us2: Ar.Tree<U32>, -b: U32,
  +ok: St.Ok<x, w, m>, +hc: Su.Checks(x), +ba: Sl.Base<x>, +uc: St.Uncut(St.Ctx.N(x)), +fu: P.Uses<us>, +hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(x)), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
  e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}, +al: I.Alive(m2), +h1: {I.Is1(b) == True{} : Bool}) -> I.Told<Shut(x), self>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  -s = C.St.begin(St.st(m), I.Def.open(y), steps)
  -r = C.Def.mark(Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y))
  +er : {r == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark} =
    Equal.trans(C.Mark, r, C.Def.check(C.Found{St.st(m), y}, Ar.arr(U32, us), self, steps), C.Mark{St.st(m2), Ar.arr(U32, us2), b}, I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps),
      (%I.of_eq(m, k) : {C.Def.check(_, Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}; e))
  +d = I.any_def(x, w, m, ok, hc, k)
  told_any(x, Pd.names_ok(x, w, m, ok), uc, ba, hc, us, fu, self, a, steps, w, m, ok, hl, y, d,
    I.marked(x, r, {U32.is_zero(Pd.Left(s)) == False{} : Bool}, m2, m2, {==}, us2, b, er, al, h1, Pd.alive_checked(x, s, I.begin(x, w, m, ok, hc, I.Def.open(y), steps, hl, St.shut_no(St.Ctx.N(x), I.Def.open(y), St.uncut_shut(St.Ctx.N(x), uc))), hc, ba, uc, us, fu, self, y, d)),
    m2, us2, b, er, al, h1)

# what a 1 for a def that is not opaque says in the book with heads
def told_shut(-c: St.Ctx, +self: U32, a: Plain<St.Ctx.ds(c), self>, q: I.Run<c, self>) -> I.Told<Shut(c), self>:
  match q:
    case I.Run{+x, +ex, w, +m, +us, +k, +steps, +m2, us2, b, ok, I.Fixed{hc, hn, ba, uc}, fu, hl, _, e, al, h1}:
      %ex : I.Told<Shut(_), self>
      +xe = Equal.sym(St.Ctx, x, c, ex)
      told_run(x, self, (%xe : Plain<St.Ctx.ds(_), self>; a), w, m, us, k, steps, m2, us2, b, (%xe : St.Ok<_, w, m>; ok), (%xe : Su.Checks(_); hc), (%xe : Sl.Base<_>; ba),
        (%xe : St.Uncut(St.Ctx.N(_)); uc), fu, (%xe : {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(_)), U32.to_nat(steps)), P.Pow(St.Ctx.d(_))) == True{} : Bool}; hl), e, al, h1)
