import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/numop.bend as Q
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

def defs_sealed(n: Nat, +N: Mg.Names, +no: St.NamesOk<N>, +un: {St.Shut(N) == False{} : Bool}, +s: Pc.Split<N>, +ds: Sb.Defs(), -w: Mg.Rows, -defs: Lf.Leaf<S.Def>, q: St.DefsOk(N, ds, w, defs, n)) -> St.DefsOk(Sn.Shuts(N), Se.Sealed(ds), w, defs, n):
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

