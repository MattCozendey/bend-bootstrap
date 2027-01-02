import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/split.bend as By

# The core between the commands
# =============================

# The books of a session
# ----------------------

# the place that the core gives the def at the index i
# the place that the core gives the def at the index i
def Self(count: U32, i: U32) -> U32:
  U32.sub(R.DEFS(), U32.sub(U32.sub(count, 1), i))

def mark_eq(m: St.M) -> {C.St.mark(St.st(m)) == (St.st(m), St.World.mark(St.M.w(m))) : S.St & U32}:
  match m:
    case St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      {==}

def World.logged(w: St.World) -> U32:
  match w:
    case St.World{_, _, _, _, _, _, x, _, _, _, _, _}:
      x

def used_eq(m: St.M) -> {C.St.used(St.st(m)) == C.Used{St.st(m), St.M.n(m), St.M.left(m), World.logged(St.M.w(m))} : C.Used}:
  match m:
    case St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      {==}

# the book in which a check is: the book with heads, unless the def opens opaque defs
def After(x: St.Ctx, o: Bool) -> St.Ctx:
  match o:
    case True{}:
      x
    case False{}:
      Tl.Shut(x)

def after_d(x: St.Ctx, o: Bool) -> {St.Ctx.d(After(x, o)) == St.Ctx.d(x) : Nat}:
  match x o:
    case St.Ctx{_, N, _, _, _} True{}:
      {==}
    case St.Ctx{_, N, _, _, _} False{}:
      {==}

def after_checks(x: St.Ctx, o: Bool, h: {St.Ctx.checks(x) == True{} : Bool}) -> {St.Ctx.checks(After(x, o)) == True{} : Bool}:
  match o:
    case True{}:
      h
    case False{}:
      Tl.shut_checks(x)

# what the session knows of the book, whichever book the store is in
type SessOk<-x: St.Ctx, -defs: Ar.Tree<S.Def>> is Data:
  SessOk{no: St.NamesOk<St.Ctx.N(x)>, da: Ss.DefsAt<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), defs>}

# the def that has the place self holds of the book with heads too; or it is opaque
type Sealed<-x: St.Ctx, -self: U32> is Data:
  Sealed.plain{t: I.Told<Tl.Shut(x), self>}
  Sealed.opaque{j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, ps: St.Placed(St.Ctx.ds(x), self, j), at: {List.get(&2, Bk.Def, St.Ctx.ds(x), j) == Some{Bk.Def{n, T, v, True{}}} : Maybe<&2, Bk.Def>}}

def Said(-x: St.Ctx, -self: U32) -> Data:
  Ar.Both<I.Told<x, self>, Sealed<x, self>>

# the check of the next def begins in its book, whichever book the store was in
def began(+x: St.Ctx, o0: Bool, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<After(x, o0), w, m>, +sd: SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>, +steps: U32,
  hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool}
) -> I.Begun<After(x, o), St.World.defs(St.M.w(m)), o, C.St.begin(St.st(m), o, steps)>:
  match x o0 o sd fx:
    case St.Ctx{_, +N, +ds, +w0, +d} True{} True{} SessOk{_, _} I.Fixed{+hc, _, _, +uc}:
      I.begin(x, w, m, ok, hc, o0, steps, hl, St.shut_no(N, o0, St.uncut_shut(N, uc)), I.FactsAt.off{{==}})
    case St.Ctx{_, +N, +ds, +w0, +d} False{} False{} SessOk{_, _} I.Fixed{_, _, _, _}:
      I.begin(Tl.Shut(x), w, m, ok, {==}, o0, steps, hl, K.and.f(St.Shut(Sn.Shuts(N))), I.FactsAt.on{Sw.sealed_twice(ds)})
    case St.Ctx{k, +N, +ds, +w0, +d} True{} False{} SessOk{+no, Ss.DefsAt{+dn, +fd, +fn, +ln, +de}} I.Fixed{+hc, _, _, +uc}:
      Ss.across(k, N, ds, Sn.Shuts(N), Se.Sealed(ds), w0, d, w, m, ok, hc, Ss.Link.shut{no, {==}, {==}},
        Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(N, Pc.split(N, no)) : {Nat.is_le(_, P.Pow(dn)) == o0 : Bool}; ln),
          Tl.defs_sealed(P.Pow(dn), N, no, St.uncut_shut(N, uc), Pc.split(N, no), ds, w0, St.World.defs(St.M.w(m)), de)},
        o, steps, hl, K.and.f(St.Shut(Sn.Shuts(N))), I.FactsAt.on{Sw.sealed_twice(ds)})
    case St.Ctx{k, +N, +ds, +w0, +d} False{} True{} SessOk{+no, +da} I.Fixed{+hc, _, _, +uc}:
      %Equal.sym(Bool, k, o, hc) : I.Begun<St.Ctx{_, N, ds, w0, d}, St.World.defs(St.M.w(m)), o, C.St.begin(St.st(m), o, steps)>
      Ss.across(o, Sn.Shuts(N), Se.Sealed(ds), N, ds, w0, d, w, m, ok, {==}, Ss.Link.back{no, {==}, {==}}, da, o, steps, hl, St.shut_no(N, o, St.uncut_shut(N, uc)), I.FactsAt.off{{==}})

# The check of one def
# --------------------

def Fresh(y: S.Def, +self: U32) -> Bool:
  Bool.and(U32.is_eq(I.Def.i(y), self), Bool.not(U32.is_zero(self)))

def MarkOf(+y: S.Def, s: S.St, us: Ar.Tree<U32>, +self: U32) -> C.Mark:
  C.Def.mark(Fresh(y, self), s, Ar.arr(U32, us), self, I.Def.t(y), I.Def.b(y))

# a def that is not the one of the place self gets no 1
def begun_78(-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -s: S.St, b: I.Begun<c, D, O, s>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, -t: U32, -v: U32, -Q: Data) ->
  I.Checked<c, D, O, C.Def.mark(False{}, s, Ar.arr(U32, us), self, t, v), Q>:
  match b:
    case I.Begun{w, +m, e, ok, ed, eo}:
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<c, D, O, C.Def.mark(False{}, _, Ar.arr(U32, us), self, t, v), Q>
      I.Checked{w, m, us, 78, {==}, ok, fu, I.Marks.no{{==}}, ed, eo}

def fst(-A: Data, -B: Data, h: Ar.Both<A, B>) -> A:
  match h:
    case Ar.Both{a, _}:
      a

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{_, b}:
      b

# and the check began with steps left
def SaidAt(-x: St.Ctx, -self: U32, -s: S.St) -> Data:
  Ar.Both<Said(x, self), {U32.is_zero(Pd.Left(s)) == False{} : Bool}>

def alive_st(m: St.M, -A: Data, h: Ar.Both<A, I.Alive(m)>) -> {U32.is_zero(Pd.Left(St.st(m))) == False{} : Bool}:
  %Equal.sym(U32, Pd.Left(St.st(m)), St.M.left(m), Pd.left_st(m)) : {U32.is_zero(_) == False{} : Bool}
  snd(A, I.Alive(m), h)

def plain_at(-ds: List<&2, Bk.Def>, -j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -op: Bool, -f: U32, +o: Bool, gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, op}} : Maybe<&2, Bk.Def>},
  of: {U32.is_eq(U32.and(f, 1), 1) == op : Bool}, eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}) -> {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}:
  %Equal.trans(Bool, op, U32.is_eq(U32.and(f, 1), 1), o, Equal.sym(Bool, U32.is_eq(U32.and(f, 1), 1), op, of), eo) : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, _}} : Maybe<&2, Bk.Def>}
  gi

def route_any(+x: St.Ctx, +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, +b: I.Begun<After(x, o), D, o, s>, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)),
  +hc: Su.Checks(x), +ba: Sl.Base<x>, +us: Ar.Tree<U32>, +fu: P.Uses<us>, +self: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool}, a: Tp.AnyDef<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), y>
) -> I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), SaidAt(x, self, s)>:
  match a:
    case Tp.AnyDef{+k2, dok}:
      match dok:
        case St.DefOk.none{e}:
          %Equal.sym(S.Def, y, S.Def{0, 0, 0, 0}, e) : I.Checked<After(x, o), D, o, MarkOf(_, s, us, self), SaidAt(x, self, s)>
          %Equal.sym(Bool, Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))), False{}, I.no_place(self, U32.is_zero(self), {==})) : I.Checked<After(x, o), D, o, C.Def.mark(_, s, Ar.arr(U32, us), self, 0, 0), SaidAt(x, self, s)>
          begun_78(After(x, o), D, o, s, b, us, fu, self, 0, 0, SaidAt(x, self, s))
        case St.DefOk.out{kc, _, _}:
          St.cut_open(I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), SaidAt(x, self, s)>, Mg.Names.cut(St.Ctx.N(x), k2), kc, St.uncut_open(St.Ctx.N(x), k2, uc))
        case St.DefOk.shut{sh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
          I.tt_ff(I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), SaidAt(x, self, s)>, St.Shut(St.Ctx.N(x)), sh, St.uncut_shut(St.Ctx.N(x), uc))
        case St.DefOk.some{+i, +t, +b0, +f, +e, +j, +T, +v, +op0, +hk, nz, +pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, +of, ru}:
          %Equal.sym(S.Def, y, S.Def{i, t, b0, f}, e) : I.Checked<After(x, o), D, o, MarkOf(_, s, us, self), SaidAt(x, self, s)>
          By.bool.of(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), fr => I.Checked<After(x, o), D, o, C.Def.mark(fr, s, Ar.arr(U32, us), self, t, b0), SaidAt(x, self, s)>, +ey => {\{True: \{I.Begun: w => +m => e2 => ok => ed => eo2 => +eo3 => (%Equal.sym(S.St, s, St.st(m), e2) : I.Checked<x, D, True{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), SaidAt(x, self, _)>; %ed : I.Checked<x, _, True{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; %eo2 : I.Checked<x, St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; %ey : I.Checked<x, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; I.checked_map(x, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0), Ar.Both<I.Told<x, self>, I.Alive(m)>, SaidAt(x, self, St.st(m)), +h => Ar.Both{Ar.Both{I.fst(I.Told<x, self>, I.Alive(m), h), Sealed.opaque{j, Mg.Names.get(St.Ctx.N(x), k2), T, v, I.place_here(x, i, self, j, ey, pl), plain_at(St.Ctx.ds(x), j, Mg.Names.get(St.Ctx.N(x), k2), T, v, op0, f, True{}, gi, of, eo3)}}, alive_st(m, I.Told<x, self>, h)}, I.def_checked(x, w, m, ok, hc, ba, us, fu, self, k2, S.Def{i, t, b0, f}, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}, I.Meant.open{St.uncut_open(St.Ctx.N(x), k2, uc), St.shut_no(St.Ctx.N(x), I.Def.open(S.Def{i, t, b0, f}), St.uncut_shut(St.Ctx.N(x), uc))}))); \{}}; \{False: \{I.Begun: w => +m => e2 => ok => ed => eo2 => +eo3 => (%Equal.sym(S.St, s, St.st(m), e2) : I.Checked<Tl.Shut(x), D, False{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), SaidAt(x, self, _)>; %ed : I.Checked<Tl.Shut(x), _, False{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; %eo2 : I.Checked<Tl.Shut(x), St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; %ey : I.Checked<Tl.Shut(x), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), SaidAt(x, self, St.st(m))>; I.checked_map(Tl.Shut(x), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0), Ar.Both<I.Told<Tl.Shut(x), self>, I.Alive(m)>, SaidAt(x, self, St.st(m)), +h => Ar.Both{Ar.Both{Sbk.told_unshut(x, self, Tl.Plain{j, Mg.Names.get(St.Ctx.N(x), k2), T, v, I.place_here(x, i, self, j, ey, pl), plain_at(St.Ctx.ds(x), j, Mg.Names.get(St.Ctx.N(x), k2), T, v, op0, f, False{}, gi, of, eo3)}, I.fst(I.Told<Tl.Shut(x), self>, I.Alive(m), h)), Sealed.plain{I.fst(I.Told<Tl.Shut(x), self>, I.Alive(m), h)}}, alive_st(m, I.Told<Tl.Shut(x), self>, h)}, I.def_checked(Tl.Shut(x), w, m, ok, Tl.shut_checks(x), Tl.base_shut(x, no, ba), us, fu, self, k2, S.Def{i, t, b0, f}, Tl.shut_def(x, no, uc, k2, S.Def{i, t, b0, f}, St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru}), Tl.shut_meant(x, k2, S.Def{i, t, b0, f}, self, eo3, Sn.is_open(St.Ctx.N(x), Pc.split(St.Ctx.N(x), no), k2, hk, St.uncut_open(St.Ctx.N(x), k2, uc)))))); \{}}; \{}}} : @o2: Bool -> @b2: I.Begun<After(x, o2), D, o2, s> -> @+eo3: {U32.is_eq(U32.and(f, 1), 1) == o2 : Bool} -> I.Checked<After(x, o2), D, o2, C.Def.mark(True{}, s, Ar.arr(U32, us), self, t, b0), SaidAt(x, self, s)>}(o, b, (%e : {I.Def.open(_) == o : Bool}; eo)), +ey => begun_78(After(x, o), D, o, s, b, us, fu, self, t, b0, SaidAt(x, self, s)))

# the check of the def under the name k, which begins in the store m
def route(+x: St.Ctx, o0: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<After(x, o0), w, m>, +sd: SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>,
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool}
) -> I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), SaidAt(x, self, C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps))>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  +o = I.Def.open(y)
  %Equal.sym(C.Found, C.Def.of(St.st(m), k), C.Found{St.st(m), y}, I.of_eq(m, k)) : I.Checked<After(x, o), St.World.defs(St.M.w(m)), o, C.Def.check(_, Ar.arr(U32, us), self, steps), SaidAt(x, self, C.St.begin(St.st(m), o, steps))>
  %I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps) : I.Checked<After(x, o), St.World.defs(St.M.w(m)), o, _, SaidAt(x, self, C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps))>
  {\{SessOk: +no => \{Ss.DefsAt: +dn => +fd => +w2866 => +w2867 => +de => \{I.Fixed: +hc => +hn => +ba => +uc => route_any(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), St.World.defs(St.M.w(m)), C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps), began(x, o0, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), w, m, ok, SessOk{no, Ss.DefsAt{dn, fd, w2866, w2867, de}}, I.Fixed{hc, hn, ba, uc}, steps, hl), no, uc, hc, ba, us, fu, self, P.At(S.Def, St.World.defs(St.M.w(m)), k), {==}, Tp.defs_any(St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), St.World.defs(St.M.w(m)), dn, k, fd, de)); \{}}; \{}}; \{}} : @+sd2: SessOk<x, St.World.defs(St.M.w(m))> -> @+fx2: I.Fixed<x> -> I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), MarkOf(P.At(S.Def, St.World.defs(St.M.w(m)), k), C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps), us, self), SaidAt(x, self, C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps))>}(sd, fx)

# A check that said 1
# -------------------

# the core said 1 for the place self, from a good state. It is Data, so that a proof may look at the check again
type Ran<-x: St.Ctx, -self: U32> is Data:
  Ran{
    o: Bool, -w: Mg.Rows, m: St.M, ok: St.Ok<After(x, o), w, m>, sd: SessOk<x, St.World.defs(St.M.w(m))>, fx: I.Fixed<x>,
    us: Ar.Tree<U32>, fu: P.Uses<us>, k: U32, steps: U32, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool},
    m2: St.M, us2: Ar.Tree<U32>, b: U32, e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark},
    al: I.Alive(m2), h1: {I.Is1(b) == True{} : Bool}}

# what the 1 says, of the book and of the book with heads
def ran_said(+x: St.Ctx, +self: U32, q: Ran<x, self>) -> Said(x, self):
  match q:
    case Ran{o, w, +m, ok, +sd, +fx, +us, fu, +k, +steps, hl, +m2, us2, b, e, al, h1}:
      fst(Said(x, self), {U32.is_zero(Pd.Left(C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps))) == False{} : Bool},
        I.marked(After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), SaidAt(x, self, C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps)), m2, m2, {==}, us2, b, e, al, h1,
          St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), route(x, o, w, m, ok, sd, fx, us, fu, self, k, steps, hl)))

def told_ran(+x: St.Ctx, +self: U32, q: Ran<x, self>) -> I.Told<x, self>:
  I.fst(I.Told<x, self>, Sealed<x, self>, ran_said(x, self, q))

def sealed_plain(-x: St.Ctx, -self: U32, a: Tl.Plain<St.Ctx.ds(x), self>, s: Sealed<x, self>) -> I.Told<Tl.Shut(x), self>:
  match a s:
    case _ Sealed.plain{t}:
      t
    case Tl.Plain{+j2, n2, T2, v2, ps2, at2} Sealed.opaque{+j, n, T, v, ps, at}:
      +ej = Rc.one_index(St.Ctx.ds(x), self, j, j2, ps, ps2)
      +e1 : {Some{Bk.Def{n, T, v, True{}}} == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>} =
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{n, T, v, True{}}}, List.get(&2, Bk.Def, St.Ctx.ds(x), j), Some{Bk.Def{n2, T2, v2, False{}}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, St.Ctx.ds(x), j), Some{Bk.Def{n, T, v, True{}}}, at),
          (%Equal.sym(Nat, j, j2, ej) : {List.get(&2, Bk.Def, St.Ctx.ds(x), _) == Some{Bk.Def{n2, T2, v2, False{}}} : Maybe<&2, Bk.Def>}; at2))
      K.ff(I.Told<Tl.Shut(x), self>, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Tl.Got.o(z), Some{Bk.Def{n, T, v, True{}}}, Some{Bk.Def{n2, T2, v2, False{}}}, e1)))

# a 1 for a def that is not opaque holds of the book with heads
def told_seal(+x: St.Ctx, +self: U32, a: Tl.Plain<St.Ctx.ds(x), self>, q: Ran<x, self>) -> I.Told<Tl.Shut(x), self>:
  sealed_plain(x, self, a, snd(I.Told<x, self>, Sealed<x, self>, ran_said(x, self, q)))

# The core between the commands
# ------------------------------

# the steps of a check and the rows that stay fit in the store
def limit_of(-x: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<x, w, m>, hc: Su.Checks(x), +room: U32, er: {room == U.U(P.Pow(St.Ctx.d(x))) : U32}) ->
  {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(St.Ctx.d(x))) == True{} : Bool}:
  match ok:
    case St.Ok{_, _, +d, St.Room{+le, +ed}, _, St.Rows.Held{+u, +eu, _}, _, ro, _, _, _, _, _, St.Based.check{_, _, _, _, _, _, _, _, _, _, _}, _}:
      +M0 = St.Mark(m)
      +roT : {Nat.is_le(Nat.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool} =
        (%hc : {Nat.is_le(Nat.add(St.Next(_, M0, u), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool};
         %Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(x), M0, _), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool}; ro)
      +hM = K.le.trans(M0, Nat.add(St.Nc(u), M0), P.Pow(d), Rw.le_add(St.Nc(u), M0), K.le.trans(Nat.add(St.Nc(u), M0), Nat.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), P.Pow(d), K.le.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), roT))
      %ed : {Nat.is_le(Nat.add(M0, U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(_)) == True{} : Bool}
      %Equal.sym(U32, St.World.mark(St.M.w(m)), U.U(M0), Equal.sym(U32, U.U(M0), St.World.mark(St.M.w(m)), Gr.back(St.World.mark(St.M.w(m))))) : {Nat.is_le(Nat.add(M0, U32.to_nat(C.Core.limit(room, _))), P.Pow(d)) == True{} : Bool}
      %Equal.sym(U32, room, U.U(P.Pow(d)), (%Equal.sym(Nat, d, St.Ctx.d(x), ed) : {room == U.U(P.Pow(_)) : U32}; er)) : {Nat.is_le(Nat.add(M0, U32.to_nat(C.Core.limit(_, U.U(M0)))), P.Pow(d)) == True{} : Bool}
      T.limit_fits(M0, P.Pow(d), 8388608, hM, T.pow_fits(d, le))
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff({Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(C.Core.limit(room, St.World.mark(St.M.w(m))))), P.Pow(St.Ctx.d(x))) == True{} : Bool}, St.Ctx.checks(x), hc, e)

def fixed_hc(-x: St.Ctx, fx: I.Fixed<x>) -> Su.Checks(x):
  match fx:
    case I.Fixed{hc, _, _, _}:
      hc

# what the session knows of the book: what the first store knows
def sess_of(-x: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<x, w, m>, hc: Su.Checks(x)) -> SessOk<x, St.World.defs(St.M.w(m))>:
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.check{_, _, _, _, _, _, dn, fd, fn, ln, de}, _}:
      SessOk{no, Ss.DefsAt{dn, fd, fn, ln, de}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff(SessOk<x, St.World.defs(St.M.w(m))>, St.Ctx.checks(x), hc, e)

# the core of a whole book, after any checks: the store is in the book with heads after a def that is not opaque
type Checking<-x: St.Ctx, -c: C.Core> is Data:
  Checking{
    -w: Mg.Rows, m: St.M, us: Ar.Tree<U32>, order: Ar.Tree<U32>, n: Da.NM, count: U32, bad: Bool, room: U32, known: Kn.Known, steps: U32, most: U32, reads: U32,
    e: {c == C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads} : C.Core},
    fx: I.Fixed<x>, o: Bool, ok: St.Ok<After(x, o), w, m>, eo: {St.World.open(St.M.w(m)) == o : Bool}, sd: SessOk<x, St.World.defs(St.M.w(m))>, fu: P.Uses<us>,
    ec: {count == U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))) : U32}, nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
    er: {room == U.U(P.Pow(St.Ctx.d(x))) : U32}}

type One<-x: St.Ctx, -t: C.Tell, -self: U32> is Data:
  One{b: U32, -c: C.Core, e: {t == C.Tell{b, c} : C.Tell}, ck: Checking<x, c>, q: St.If<I.Is1(b), Ran<x, self>>}

# the check of one def, in the core
def one(+x: St.Ctx, -c: C.Core, k: Checking<x, c>, +i: U32) -> One<x, C.Core.one(c, i), Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>:
  match k:
    case Checking{+w, +m, +us, +order, +n, +count, +bad, +room, +known, +steps, +most, +reads, e, +fx, +o, +ok, _, +sd, +fu, +ec, nb, +er}:
      +j = U32.sub(U32.sub(count, 1), i)
      +mk = St.World.mark(St.M.w(m))
      +kd = P.At(U32, order, j)
      +lim = C.Core.limit(room, mk)
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : One<x, C.Core.one(_, i), Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>
      %ec : One<x, C.Core.one.mark(C.St.mark(St.st(m)), Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j), Self(_, i)>
      %Equal.sym(S.St & U32, C.St.mark(St.st(m)), (St.st(m), mk), mark_eq(m)) : One<x, C.Core.one.mark(_, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j), Self(count, i)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, order), j), (Ar.arr(U32, order), P.At(U32, order, j)), P.get_is(U32, order, j)) :
        One<x, C.Core.one.at(_, St.st(m), Da.na(n), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads, j, mk), Self(count, i)>
      +hl : {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(lim)), P.Pow(St.Ctx.d(x))) == True{} : Bool} =
        (%after_d(x, o) : {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(lim)), P.Pow(_)) == True{} : Bool};
         limit_of(After(x, o), w, m, ok, after_checks(x, o, fixed_hc(x, fx)), room, (%Equal.sym(Nat, St.Ctx.d(After(x, o)), St.Ctx.d(x), after_d(x, o)) : {room == U.U(P.Pow(_)) : U32}; er)))
      {\{I.Checked: w3 => +m3 => +us3 => +b2 => e3 => ok3 => fu3 => q3 => ed2 => eo2 => (%Equal.sym(C.Mark, C.Def.check(C.Def.of(St.st(m), kd), Ar.arr(U32, us), Self(count, i), lim), C.Mark{St.st(m3), Ar.arr(U32, us3), b2}, e3) : One<x, C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, bad, room, known, True{}, steps, most, reads, lim), Self(count, i)>; %Equal.sym(C.Used, C.St.used(St.st(m3)), C.Used{St.st(m3), St.M.n(m3), St.M.left(m3), World.logged(St.M.w(m3))}, used_eq(m3)) : One<x, C.Core.tell(_, b2, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us3), room, known, True{}, steps, most, reads, lim), Self(count, i)>; One{Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m3)), False{}), 63, b2), C.Core{R.Reader{St.st(m3), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us3), room, known, True{}, U32.add(steps, U32.sub(lim, St.M.left(m3))), U32.max(most, St.M.n(m3)), U32.add(reads, World.logged(St.M.w(m3)))}, {==}, Checking{w3, m3, us3, order, n, count, bad, room, known, U32.add(steps, U32.sub(lim, St.M.left(m3))), U32.max(most, St.M.n(m3)), U32.add(reads, World.logged(St.M.w(m3))), {==}, fx, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd)), ok3, eo2, (%Equal.sym(Ar.Tree<S.Def>, St.World.defs(St.M.w(m3)), St.World.defs(St.M.w(m)), ed2) : SessOk<x, _>; sd), fu3, ec, nb, er}, {\{True: ez2 => _ => St.If.no{{==}}; \{False: ez2 => \{I.Marks.no: e22 => St.If.no{e22}; \{I.Marks.yes: \{St.May.dead: e22 => I.tt_ff(St.If<I.Is1(b2), (Ran<x, Self(count, i)>)>, U32.is_zero(St.M.left(m3)), e22, ez2); \{St.May.yes: p => St.If.yes{p}; \{}}}; \{}}}; \{}}} : @z22: Bool -> @ez2: {U32.is_zero(St.M.left(m3)) == z22 : Bool} -> @q22: I.Marks<m3, b2, (Ran<x, Self(count, i)>)> -> St.If<I.Is1(Bool.pick(U32, Bool.or(z22, False{}), 63, b2)), (Ran<x, Self(count, i)>)>}(U32.is_zero(St.M.left(m3)), {==}, q3)}); \{}} : @q4: I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd)), C.Def.check(C.Def.of(St.st(m), kd), Ar.arr(U32, us), Self(count, i), lim), Ran<x, Self(count, i)>> -> One<x, C.Core.marked(C.Def.check(C.Def.of(St.st(m), kd), Ar.arr(U32, us), Self(count, i), lim), Da.na(n), Ar.arr(U32, order), count, bad, room, known, True{}, steps, most, reads, lim), Self(count, i)>}({\{I.Checked: w2 => +m2 => +us2 => +b => +e2 => ok2 => fu2 => _ => ed => eo => I.Checked{w2, m2, us2, b, e2, ok2, fu2, By.bool.of(U32.is_zero(St.M.left(m2)), z2 => I.Marks<m2, b, Ran<x, Self(count, i)>>, +ez => By.bool.of(I.Is1(b), y => I.Marks<m2, b, Ran<x, Self(count, i)>>, ey => I.Marks.yes{St.May.dead{ez}}, ey => I.Marks.yes{St.May.dead{ez}}), ez => By.bool.of(I.Is1(b), y => I.Marks<m2, b, Ran<x, Self(count, i)>>, ey => I.Marks.yes{St.May.yes{Ran{o, w, m, ok, sd, fx, us, fu, kd, lim, hl, m2, us2, b, e2, ez, ey}}}, ey => I.Marks.no{ey})), ed, eo}; \{}} : @q2: I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd)), C.Def.check(C.Def.of(St.st(m), kd), Ar.arr(U32, us), Self(count, i), lim), SaidAt(x, Self(count, i), C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd)), lim))> -> I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), kd)), C.Def.check(C.Def.of(St.st(m), kd), Ar.arr(U32, us), Self(count, i), lim), Ran<x, Self(count, i)>>}(route(x, o, w, m, ok, sd, fx, us, fu, Self(count, i), kd, lim, hl)))
