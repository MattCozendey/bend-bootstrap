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
import ./seal_back.bend as Sbk
import ./session.bend as Ss

# The core between the commands
# =============================

# The books of a session
# ----------------------

# the book in which a check is: the book with heads, unless the def opens opaque defs
def After(x: St.Ctx, o: Bool) -> St.Ctx:
  match o:
    case True{}:
      x
    case False{}:
      Tl.Shut(x)

def after_d(x: St.Ctx, o: Bool) -> {St.Ctx.d(After(x, o)) == St.Ctx.d(x) : Nat}:
  match x o:
    case St.Ctx{k, N, ds, w0, d} True{}:
      {==}
    case St.Ctx{k, N, ds, w0, d} False{}:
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

def sess_up(-x: St.Ctx, -a: Ar.Tree<S.Def>, -b: Ar.Tree<S.Def>, e: {a == b : Ar.Tree<S.Def>}, q: SessOk<x, b>) -> SessOk<x, a>:
  %Equal.sym(Ar.Tree<S.Def>, a, b, e) : SessOk<x, _>
  q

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
    case St.Ctx{k, +N, +ds, +w0, +d} True{} True{} SessOk{_, _} I.Fixed{+hc, _, _, +uc}:
      I.begin(St.Ctx{k, N, ds, w0, d}, w, m, ok, hc, True{}, steps, hl, St.shut_no(N, True{}, St.uncut_shut(N, uc)), I.FactsAt.off{{==}})
    case St.Ctx{k, +N, +ds, +w0, +d} False{} False{} SessOk{_, _} I.Fixed{_, _, _, _}:
      I.begin(Tl.Shut(St.Ctx{k, N, ds, w0, d}), w, m, ok, {==}, False{}, steps, hl, K.and.f(St.Shut(Sn.Shuts(N))), I.FactsAt.on{Sw.sealed_twice(ds)})
    case St.Ctx{k, +N, +ds, +w0, +d} True{} False{} SessOk{+no, Ss.DefsAt{+dn, +fd, +fn, +ln, +de}} I.Fixed{+hc, _, _, +uc}:
      Ss.across(k, N, ds, Sn.Shuts(N), Se.Sealed(ds), w0, d, w, m, ok, hc, Ss.Link.shut{no, {==}, {==}},
        Ss.DefsAt{dn, fd, fn, (%Sn.len_shut(N, Pc.split(N, no)) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln),
          Tl.defs_sealed(P.Pow(dn), N, no, St.uncut_shut(N, uc), Pc.split(N, no), ds, w0, St.World.defs(St.M.w(m)), de)},
        False{}, steps, hl, K.and.f(St.Shut(Sn.Shuts(N))), I.FactsAt.on{Sw.sealed_twice(ds)})
    case St.Ctx{k, +N, +ds, +w0, +d} False{} True{} SessOk{+no, +da} I.Fixed{+hc, _, _, +uc}:
      %Equal.sym(Bool, k, True{}, hc) : I.Begun<St.Ctx{_, N, ds, w0, d}, St.World.defs(St.M.w(m)), True{}, C.St.begin(St.st(m), True{}, steps)>
      Ss.across(True{}, Sn.Shuts(N), Se.Sealed(ds), N, ds, w0, d, w, m, ok, {==}, Ss.Link.back{no, {==}, {==}}, da, True{}, steps, hl, St.shut_no(N, True{}, St.uncut_shut(N, uc)), I.FactsAt.off{{==}})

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

def said_plain(+x: St.Ctx, +self: U32, a: Tl.Plain<St.Ctx.ds(x), self>, +t: I.Told<Tl.Shut(x), self>) -> Said(x, self):
  Ar.Both{Sbk.told_unshut(x, self, a, t), Sealed.plain{t}}

def said_open(-x: St.Ctx, -self: U32, +j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, ps: St.Placed(St.Ctx.ds(x), self, j),
  at: {List.get(&2, Bk.Def, St.Ctx.ds(x), j) == Some{Bk.Def{n, T, v, True{}}} : Maybe<&2, Bk.Def>}, -m: St.M, h: Ar.Both<I.Told<x, self>, I.Alive(m)>) -> Said(x, self):
  Ar.Both{I.fst(I.Told<x, self>, I.Alive(m), h), Sealed.opaque{j, n, T, v, ps, at}}

def plain_at(-ds: List<&2, Bk.Def>, -j: Nat, -n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -op: Bool, -f: U32, +o: Bool, gi: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, op}} : Maybe<&2, Bk.Def>},
  of: {U32.is_eq(U32.and(f, 1), 1) == op : Bool}, eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}) -> {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}:
  %Equal.trans(Bool, op, U32.is_eq(U32.and(f, 1), 1), o, Equal.sym(Bool, U32.is_eq(U32.and(f, 1), 1), op, of), eo) : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{n, T, v, _}} : Maybe<&2, Bk.Def>}
  gi

# the def of the place self, checked in its book
def route_fresh(o: Bool, +x: St.Ctx, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<After(x, o), D, o, s>, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)),
  +hc: Su.Checks(x), +ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32,
  +i: U32, +t: U32, +b0: U32, +f: U32, +j: Nat, -T: Bk.Term, -v: Bk.Term, -op0: Bool, +hk: {Mg.Names.has(St.Ctx.N(x), k2) == True{} : Bool},
  +pl: St.Placed(St.Ctx.ds(x), i, j), +gi: {List.get(&2, Bk.Def, St.Ctx.ds(x), j) == Some{Bk.Def{Mg.Names.get(St.Ctx.N(x), k2), T, v, op0}} : Maybe<&2, Bk.Def>},
  +of: {U32.is_eq(U32.and(f, 1), 1) == op0 : Bool}, +eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, +ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == True{} : Bool},
  dok: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k2, S.Def{i, t, b0, f}>
) -> I.Checked<After(x, o), D, o, C.Def.mark(True{}, s, Ar.arr(U32, us), self, t, b0), Said(x, self)>:
  match o b:
    case True{} I.Begun{w, +m, e, ok, ed, eo2}:
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<x, D, True{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %ed : I.Checked<x, _, True{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %eo2 : I.Checked<x, St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %ey : I.Checked<x, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      I.checked_map(x, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0),
        Ar.Both<I.Told<x, self>, I.Alive(m)>, Said(x, self),
        h => said_open(x, self, j, Mg.Names.get(St.Ctx.N(x), k2), T, v, I.place_here(x, i, self, j, ey, pl), plain_at(St.Ctx.ds(x), j, Mg.Names.get(St.Ctx.N(x), k2), T, v, op0, f, True{}, gi, of, eo), m, h),
        I.def_checked(x, w, m, ok, hc, ba, us, fu, self, k2, S.Def{i, t, b0, f}, dok,
          I.Meant.open{St.uncut_open(St.Ctx.N(x), k2, uc), St.shut_no(St.Ctx.N(x), I.Def.open(S.Def{i, t, b0, f}), St.uncut_shut(St.Ctx.N(x), uc))}))
    case False{} I.Begun{w, +m, e, ok, ed, eo2}:
      %Equal.sym(S.St, s, St.st(m), e) : I.Checked<Tl.Shut(x), D, False{}, C.Def.mark(True{}, _, Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %ed : I.Checked<Tl.Shut(x), _, False{}, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %eo2 : I.Checked<Tl.Shut(x), St.World.defs(St.M.w(m)), _, C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      %ey : I.Checked<Tl.Shut(x), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, t, b0), Said(x, self)>
      I.checked_map(Tl.Shut(x), St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, t, b0),
        Ar.Both<I.Told<Tl.Shut(x), self>, I.Alive(m)>, Said(x, self),
        h => said_plain(x, self, Tl.Plain{j, Mg.Names.get(St.Ctx.N(x), k2), T, v, I.place_here(x, i, self, j, ey, pl), plain_at(St.Ctx.ds(x), j, Mg.Names.get(St.Ctx.N(x), k2), T, v, op0, f, False{}, gi, of, eo)},
          I.fst(I.Told<Tl.Shut(x), self>, I.Alive(m), h)),
        I.def_checked(Tl.Shut(x), w, m, ok, Tl.shut_checks(x), Tl.base_shut(x, no, ba), us, fu, self, k2, S.Def{i, t, b0, f}, Tl.shut_def(x, no, uc, k2, S.Def{i, t, b0, f}, dok),
          Tl.shut_meant(x, k2, S.Def{i, t, b0, f}, self, eo, Sn.is_open(St.Ctx.N(x), Pc.split(St.Ctx.N(x), no), k2, hk, St.uncut_open(St.Ctx.N(x), k2, uc)))))

def route_some(fr: Bool, +x: St.Ctx, +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<After(x, o), D, o, s>, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)),
  +hc: Su.Checks(x), +ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32,
  +i: U32, +t: U32, +b0: U32, +f: U32, +j: Nat, -T: Bk.Term, -v: Bk.Term, -op0: Bool, +hk: {Mg.Names.has(St.Ctx.N(x), k2) == True{} : Bool},
  +pl: St.Placed(St.Ctx.ds(x), i, j), +gi: {List.get(&2, Bk.Def, St.Ctx.ds(x), j) == Some{Bk.Def{Mg.Names.get(St.Ctx.N(x), k2), T, v, op0}} : Maybe<&2, Bk.Def>},
  +of: {U32.is_eq(U32.and(f, 1), 1) == op0 : Bool}, +eo: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}, +ey: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == fr : Bool},
  dok: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k2, S.Def{i, t, b0, f}>
) -> I.Checked<After(x, o), D, o, C.Def.mark(fr, s, Ar.arr(U32, us), self, t, b0), Said(x, self)>:
  match fr:
    case False{}:
      begun_78(After(x, o), D, o, s, b, us, fu, self, t, b0, Said(x, self))
    case True{}:
      route_fresh(o, x, D, s, b, no, uc, hc, ba, us, fu, self, k2, i, t, b0, f, j, T, v, op0, hk, pl, gi, of, eo, ey, dok)

def route_ok(+x: St.Ctx, +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<After(x, o), D, o, s>, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)),
  +hc: Su.Checks(x), +ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k2: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool},
  dok: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k2, y>
) -> I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), Said(x, self)>:
  match dok:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, y, S.Def{0, 0, 0, 0}, e) : I.Checked<After(x, o), D, o, MarkOf(_, s, us, self), Said(x, self)>
      %Equal.sym(Bool, Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))), False{}, I.no_place(self, U32.is_zero(self), {==})) : I.Checked<After(x, o), D, o, C.Def.mark(_, s, Ar.arr(U32, us), self, 0, 0), Said(x, self)>
      begun_78(After(x, o), D, o, s, b, us, fu, self, 0, 0, Said(x, self))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), Said(x, self)>, Mg.Names.cut(St.Ctx.N(x), k2), kc, St.uncut_open(St.Ctx.N(x), k2, uc))
    case St.DefOk.shut{sh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      I.tt_ff(I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), Said(x, self)>, St.Shut(St.Ctx.N(x)), sh, St.uncut_shut(St.Ctx.N(x), uc))
    case St.DefOk.some{+i, +t, +b0, +f, +e, +j, +T, +v, +op0, +hk, nz, +pl, +gi, gb, gj, pt, pb, ct, cv, nt, nb, +of, ru}:
      %Equal.sym(S.Def, y, S.Def{i, t, b0, f}, e) : I.Checked<After(x, o), D, o, MarkOf(_, s, us, self), Said(x, self)>
      route_some(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), x, o, D, s, b, no, uc, hc, ba, us, fu, self, k2, i, t, b0, f, j, T, v, op0, hk, pl, gi, of,
        (%e : {I.Def.open(_) == o : Bool}; eo), {==},
        St.DefOk.some{i, t, b0, f, {==}, j, T, v, op0, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, of, ru})

def route_any(+x: St.Ctx, +o: Bool, -D: Ar.Tree<S.Def>, -s: S.St, b: I.Begun<After(x, o), D, o, s>, +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)),
  +hc: Su.Checks(x), +ba: Sl.Base<x>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, -y: S.Def, eo: {I.Def.open(y) == o : Bool}, a: Tp.AnyDef<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), y>
) -> I.Checked<After(x, o), D, o, MarkOf(y, s, us, self), Said(x, self)>:
  match a:
    case Tp.AnyDef{+k2, dok}:
      route_ok(x, o, D, s, b, no, uc, hc, ba, us, fu, self, k2, y, eo, dok)

def route_go(+x: St.Ctx, o0: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<After(x, o0), w, m>, +sd: SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>,
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +steps: U32, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool}, +k: U32
) -> I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), MarkOf(P.At(S.Def, St.World.defs(St.M.w(m)), k), C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps), us, self), Said(x, self)>:
  match sd fx:
    case SessOk{+no, Ss.DefsAt{+dn, +fd, fn, ln, +de}} I.Fixed{+hc, +hn, +ba, +uc}:
      route_any(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), St.World.defs(St.M.w(m)), C.St.begin(St.st(m), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), steps),
        began(x, o0, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), w, m, ok, SessOk{no, Ss.DefsAt{dn, fd, fn, ln, de}}, I.Fixed{hc, hn, ba, uc}, steps, hl),
        no, uc, hc, ba, us, fu, self, P.At(S.Def, St.World.defs(St.M.w(m)), k), {==}, Tp.defs_any(St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), St.World.defs(St.M.w(m)), dn, k, fd, de))

# the check of the def under the name k, which begins in the store m
def route(+x: St.Ctx, o0: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<After(x, o0), w, m>, +sd: SessOk<x, St.World.defs(St.M.w(m))>, +fx: I.Fixed<x>,
  +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(x))) == True{} : Bool}
) -> I.Checked<After(x, I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))), St.World.defs(St.M.w(m)), I.Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Said(x, self)>:
  +y = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  +o = I.Def.open(y)
  %Equal.sym(C.Found, C.Def.of(St.st(m), k), C.Found{St.st(m), y}, I.of_eq(m, k)) : I.Checked<After(x, o), St.World.defs(St.M.w(m)), o, C.Def.check(_, Ar.arr(U32, us), self, steps), Said(x, self)>
  %I.check_eq(St.st(m), y, Ar.arr(U32, us), self, steps) : I.Checked<After(x, o), St.World.defs(St.M.w(m)), o, _, Said(x, self)>
  route_go(x, o0, w, m, ok, sd, fx, us, fu, self, steps, hl, k)

